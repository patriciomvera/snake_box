import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s32119 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3408241) (lf 286731) (lf 286731)) (node (lf 11068316686594672459788) (lf 8043591149838238384156) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 121509793849485) (lf 9150566958536455831630) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023667) (lf 7453376393276635529224) (lf 2023667) (lf 2023667))) (node (node (lf 9887797112474236461066) (lf 918820090991108124) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11437512784544570728486) (lf 7600842277067709333544) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 120960776315076) (lf 1107974028146950152) (lf 120960776315076) (lf 120960776315076)) (node (lf 69827377979451) (lf 1098955282677858316) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14429905049) (lf 1135023662652096547) (lf 14429905049) (lf 14429905049)) (node (lf 8523341879) (lf 9150404811357684154414) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 134148203487252) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 909835981346619412) (lf 3514795) (lf 3514795))) (node (node (lf 125906229469349) (lf 9372080975723843518480) (lf 125906229469349) (lf 125906229469349)) (node (lf 113812943986823) (lf 8043708259921224646714) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257831) (lf 1099005860212703265) (lf 15638257831) (lf 15638257831)) (node (lf 3473729) (lf 9224281855247157641254) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1171591) (lf 3506553) (lf 1171591) (lf 1171591)) (node (lf 11879702671) (lf 9371864809538799108124) (lf 11879702671) (lf 11879702671)) (node (lf 114912858300615) (lf 9372081013107238862932) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905641074869) (lf 6051171644292049518604) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 918828892453707908) (lf 918826688060915747) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3825655833) (lf 7600959370658021179432) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 1157536164304470028) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 738668411462385678) (lf 2072701) (lf 2072701))) (node (node (lf 3959676957) (lf 1144046259834699888) (lf 3959676957) (lf 3959676957)) (node (lf 499761) (lf 8855364992568851546158) (lf 499761) (lf 499761)) (node (lf 17114587355) (lf 141298250907684) (lf 17114587355) (lf 17114587355)) (node (lf 3293461) (lf 7453232293481722200100) (lf 3293461) (lf 3293461))) (node (node (lf 127005338443943) (lf 7600770210677578252312) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135754527527676485877828) (lf 9371864833728054919240) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108474212521) (lf 1157562559697469558) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424585) (lf 909834884116725828) (lf 3424585) (lf 3424585)))) (node (node (node (lf 110510650499207) (lf 3506559) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879702701) (lf 6862972508620426952734) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 9298276037806919712880) (lf 7583965257) (lf 7583965257)) (node (lf 1684415537855774774) (lf 1125976880844013580) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 113811198697607) (lf 900818886352863267) (lf 113811198697607) (lf 113811198697607)) (node (lf 16711622825) (lf 9371909852132142661672) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 1157515273717448718) (lf 16711884953) (lf 16711884953)) (node (lf 8523833407) (lf 7453376396575170412558) (lf 8523833407) (lf 8523833407))) (node (node (lf 120957017759884) (lf 9371648630159615164432) (lf 120957017759884) (lf 120957017759884)) (node (lf 2105521) (lf 9372062977818008420398) (lf 2105521) (lf 2105521)) (node (lf 1827033) (lf 1157560355305472038) (lf 1827033) (lf 1827033)) (node (lf 3227941) (lf 9002902910864219226148) (lf 3227941) (lf 3227941))) (node (node (lf 57727112224777) (lf 7822320290746845429784) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 9298239987019668127816) (lf 1663051) (lf 1663051)) (node (lf 8255266891) (lf 639585921125171208) (lf 8255266891) (lf 8255266891)) (node (lf 3227987) (lf 1126010965705195594) (lf 3227987) (lf 3227987)))) (node (node (node (lf 7379454313395251101828) (lf 981863889644052496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16241868980) (lf 9150422816960100646942) (lf 16241868980) (lf 16241868980)) (node (lf 22683500628) (lf 141296371138568) (lf 22683500628) (lf 22683500628)) (node (lf 113643749955258445950943288) (lf 9224119711366920847372) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 97316510998665) (lf 1080973869248479267) (lf 97316510998665) (lf 97316510998665)) (node (lf 8389107741) (lf 8855355984270085161004) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 1125988427059118094) (lf 6241869909) (lf 6241869909)) (node (lf 2105585) (lf 882795691481792532) (lf 2105585) (lf 2105585))) (node (node (lf 1319071) (lf 7379508356586416799760) (lf 1319071) (lf 1319071)) (node (lf 117111478853765) (lf 8043618185729653817398) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 1157562556342026308) (lf 1892581) (lf 1892581)) (node (lf 3506477) (lf 7305793449980110340134) (lf 3506477) (lf 3506477))) (node (node (lf 6789194545579406164104) (lf 9150296715071022415900) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679437) (lf 9150566957436944203852) (lf 1679437) (lf 1679437)) (node (lf 8523472943) (lf 8560027915313891016712) (lf 8523472943) (lf 8523472943)) (lf 3260771)))) (node (node (node (node (lf 13020217476) (lf 3539313) (lf 13020217476) (lf 13020217476)) (node (lf 11879686285) (lf 7527109337371195686940) (lf 11879686285) (lf 11879686285)) (node (lf 990906280989769868) (lf 9298239990318203011150) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727597867061) (lf 9076689871766028861448) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 95117487743109) (lf 1080949679992365084) (lf 95117487743109) (lf 95117487743109)) (node (lf 16577405111) (lf 8855220874082240544808) (lf 16577405111) (lf 16577405111)) (node (lf 1098999269854716100) (lf 725157614727577612) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 69827243630683) (lf 9224479999337111142412) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 117659959230598) (lf 1117010363385823267) (lf 117659959230598) (lf 117659959230598)) (node (lf 12819325111) (lf 7600959373956556062766) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 137449758998548) (lf 6376087639) (lf 6376087639)) (node (lf 3293449) (lf 1098989367538040852) (lf 3293449) (lf 3293449))) (node (node (lf 810742502202318980) (lf 7379400274593406222360) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127007486173319) (lf 8043744288718243676218) (lf 127007486173319) (lf 127007486173319)) (node (lf 1108013067185733798) (lf 1157562558757945448) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3178821) (lf 1098969576329019430) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1630343) (lf 3195259) (lf 1630343) (lf 1630343)) (node (lf 855780697969049742) (lf 9298140883638609985564) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439694991) (lf 9150666042126304673878) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298276040563618513108) (lf 7453124193896525578252) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 25839664226315) (lf 918828887084204067) (lf 25839664226315) (lf 25839664226315)) (node (lf 8120639541) (lf 9371846801737359360040) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 1098955282677243916) (lf 8120901705) (lf 8120901705)) (node (lf 68727329366109) (lf 7231871352502177021966) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959676939) (lf 5829855753602429288464) (lf 3959676939) (lf 3959676939)) (node (lf 1564857) (lf 8855392014166615818286) (lf 1564857) (lf 1564857)) (node (lf 14967038111) (lf 1157562554194542628) (lf 14967038111) (lf 14967038111)) (node (lf 3473689) (lf 9076545771971115532324) (lf 3473689) (lf 3473689))) (node (node (lf 1035927981531660455) (lf 6862945483724127797272) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 119310502125765) (lf 8855392028460266979400) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835670185) (lf 6124949611188743929864) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162443) (lf 1044942872938086468) (lf 3162443) (lf 3162443)))) (node (node (node (lf 84122371432581) (lf 139651063988259) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879686313) (lf 7379508364282998194206) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 141296371245064) (lf 14027448525) (lf 14027448525)) (node (lf 136905775308983) (lf 7453223273088327909388) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 927837190414786694) (lf 981884780365135907) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1548475) (lf 9371927866530652176424) (lf 1548475) (lf 1548475)) (node (lf 8255135819) (lf 882794047180668942) (lf 8255135819) (lf 8255135819)) (node (lf 1153061709118619838) (lf 8560199055398266290190) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1302559) (lf 7379409277394614468624) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 7822320306140008218676) (lf 1630403) (lf 1630403)) (node (lf 1810649) (lf 1157533969039278148) (lf 1810649) (lf 1810649)) (node (lf 3211559) (lf 909817291930681380) (lf 3211559) (lf 3211559))) (node (node (lf 89464347826477860678565896) (lf 9372026936926361485336) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 50032947060747) (lf 9372081006510169096264) (lf 50032947060747) (lf 50032947060747)) (node (lf 68727060930605) (lf 738665108095533064) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391829) (lf 1126035154961088620) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1006739467) (lf 702645107102547992) (lf 1006739467) (lf 1006739467)) (node (lf 11363464596172608667668) (lf 8043699237328807100446) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 5973385285) (lf 1157516372826439688) (lf 5973385285) (lf 5973385285)) (node (lf 136905775554793) (lf 882782500026875916) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7674638256168252833928) (lf 981896874993221667) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16980091067) (lf 7896134299634698403884) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 91270269943828) (lf 6241820749) (lf 6241820749)) (node (lf 3219847) (lf 1107975676205760532) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 8043618164838932889616) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 9150512902146787754038) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 1157559257941311558) (lf 1892547) (lf 1892547)) (node (lf 3506479) (lf 9002893904764476096550) (lf 3506479) (lf 3506479))) (node (node (lf 8560118009301034123400) (lf 7379454319987958022172) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 42336231399437) (lf 9372026965513663807564) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 7231871349203642138632) (lf 1974385) (lf 1974385)) (lf 3211625)))) (node (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 9150422815860589019164) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 9372081009808703979598) (lf 5436465227) (lf 5436465227)) (node (lf 1675405039931916340) (lf 9002920909869565952008) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 112711552868493) (lf 878304192522305566) (lf 112711552868493) (lf 112711552868493)) (node (lf 16577454263) (lf 7379508369780556333096) (lf 16577454263) (lf 16577454263)) (node (lf 14564384967) (lf 1157515273583230988) (lf 14564384967) (lf 14564384967)) (node (lf 13946297033705294348346) (lf 1098956382188765198) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 48929945329673) (lf 1080983770423492698) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819292319) (lf 8043699246124900122670) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 747687706754334756) (lf 6376054863) (lf 6376054863)) (node (lf 3326221) (lf 1099005860212703252) (lf 3326221) (lf 3326221))) (node (node (lf 1026919682631049348) (lf 9371648634557661675544) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8486466154191170060422) (lf 9150566947541339553850) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129453998121) (lf 141303753916524) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293509) (lf 9224471006431507546150) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40133852274697) (lf 3309947) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719377) (lf 9372080982320913285148) (lf 3288719377) (lf 3288719377)) (node (lf 999913480378695822) (lf 9372062999808240975958) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 9298262528114529304756) (lf 747674506507747340) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 43433863553039) (lf 1135001672419213347) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639157) (lf 7896134297435675148328) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 1157560353560641548) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792886373586534460) (lf 747675610717143054) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1270064576834289674) (lf 5829873768000938803216) (lf 1270064576834289674) (lf 1270064576834289674)) (node (lf 1548473) (lf 9150548926545760272430) (lf 1548473) (lf 1548473)) (node (lf 778329) (lf 1157533967026012198) (lf 778329) (lf 778329)) (node (lf 3293467) (lf 8560172045895129923620) (lf 3293467) (lf 3293467))) (node (node (lf 1384489) (lf 7527046284777389129752) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 8855401035659521736776) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150634525732254580904) (lf 630578721870413832) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293515) (lf 8560199086184591867974) (lf 3293515) (lf 3293515)))) (node (node (node (lf 110511187370117) (lf 711647908310794256) (lf 110511187370117) (lf 110511187370117)) (node (lf 16174686353) (lf 9371765731446508404766) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 17247862817) (lf 14027432137) (lf 14027432137)) (node (lf 9372063017957968363734) (lf 9224110704167666089996) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 9346855575561) (lf 1144021519950659638) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094124077) (lf 9298275998224501112872) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139083) (lf 909805195020738574) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105473) (lf 9224281842053018107918) (lf 2105473) (lf 2105473))) (node (node (lf 10551960982613844549646) (lf 8043492064049366286352) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1459212463857270853) (lf 8855392017465150701620) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1777873) (lf 1157552660737228868) (lf 1777873) (lf 1777873)) (node (lf 3375401) (lf 1044925280752042020) (lf 3375401) (lf 3375401))) (node (node (lf 128104447402149) (lf 6641539521041959993372) (lf 128104447402149) (lf 128104447402149)) (node (lf 12175328513094859710474) (lf 9298086866831360507980) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 13429788193594314407980) (lf 909801896485748744) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3440993))) (node (node (node (lf 5033287691) (lf 927848735823216664) (lf 5033287691) (lf 5033287691)) (node (lf 16443187381) (lf 8855419026968287068190) (lf 16443187381) (lf 16443187381)) (node (lf 7852433477) (lf 1157533965012746248) (lf 7852433477) (lf 7852433477)) (node (lf 136905641238713) (lf 9224263826554996965388) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 46732801187861) (lf 1144026463994478627) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091053) (lf 8855419034664868462636) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 141300398063636) (lf 6241755165) (lf 6241755165)) (node (lf 3285391) (lf 909818389160312852) (lf 3285391) (lf 3285391))) (node (node (lf 10773132750418941878306) (lf 9298077826646756917264) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 8412670172895966150788) (lf 9150566945342316298294) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 1157552661139882058) (lf 15638241477) (lf 15638241477)) (node (lf 3408183) (lf 891803992932794406) (lf 3408183) (lf 3408183))) (node (node (lf 12483674284) (lf 6862963500321660567580) (lf 12483674284) (lf 12483674284)) (node (lf 59928551661581) (lf 8855392031758801862734) (lf 59928551661581) (lf 59928551661581)) (node (lf 111225898279994892218925104) (lf 9002758780282980319240) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3244397)))) (node (node (node (node (lf 9597689991) (lf 3408249) (lf 9597689991) (lf 9597689991)) (node (lf 3154436111) (lf 7822320292945868685340) (lf 3154436111) (lf 3154436111)) (node (lf 6375989323) (lf 9150666041026793046100) (lf 6375989323) (lf 6375989323)) (node (lf 139104933028069) (lf 1098953083654602760) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 774704907479523460) (lf 981871586225446942) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16577388711) (lf 7379535391378320605224) (lf 16577388711) (lf 16577388711)) (node (lf 16577650887) (lf 882794047046451212) (lf 16577650887) (lf 16577650887)) (node (lf 1144052860663513274) (lf 7231862345302922264590) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 12416393353) (lf 1144034165206794330) (lf 12416393353) (lf 12416393353)) (node (lf 17114325151) (lf 9371864819434403758126) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 891802896977936420) (lf 6375989279) (lf 6375989279)) (node (lf 3490065) (lf 137447141638164) (lf 3490065) (lf 3490065))) (node (node (lf 1324087979945549858) (lf 6641539518842936737816) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 40136939708425) (lf 9372080998813587701818) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621357445551554600) (lf 1157560360539963508) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3227975) (lf 9002902928456405270596) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1188989886728896521) (lf 3506557) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 7583703085) (lf 7822176178857304195102) (lf 7583703085) (lf 7583703085)) (node (lf 5436465169) (lf 9372026973210245202010) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511223) (lf 1044912086343385100) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 113809185431687) (lf 1080959575597105187) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416622761) (lf 9150539916047970631720) (lf 12416622761) (lf 12416622761)) (node (lf 16711885013) (lf 141296773791758) (lf 16711885013) (lf 16711885013)) (node (lf 1153060609204125884) (lf 7305793436785970806798) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6241361941) (lf 6862891436130552741904) (lf 6241361941) (lf 6241361941)) (node (lf 1515697) (lf 9150666020136072118318) (lf 1515697) (lf 1515697)) (node (lf 1056857) (lf 141298385125414) (lf 1056857) (lf 1056857)) (node (lf 3408159) (lf 9224254832549881741348) (lf 3408159) (lf 3408159))) (node (node (lf 57727649128487) (lf 7379508360984463310872) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769540) (lf 8855419050058031251528) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8255283307) (lf 6124958618387998687240) (lf 8255283307) (lf 8255283307)) (node (lf 3490125) (lf 1044946171472969802) (lf 3490125) (lf 3490125)))) (node (node (node (lf 110512261177481) (lf 783705503086960656) (lf 110512261177481) (lf 110512261177481)) (node (lf 16308986039) (lf 7822257243650597011486) (lf 16308986039) (lf 16308986039)) (node (lf 14027399313) (lf 1157502079175065608) (lf 14027399313) (lf 14027399313)) (node (lf 9372063017957162926262) (lf 8560036924712169029644) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 82209907429036952849072140) (lf 981891933633462330) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094074909) (lf 8043618180232095678508) (lf 4094074909) (lf 4094074909)) (node (lf 137453853442267) (lf 88520216379406) (lf 137453853442267) (lf 137453853442267)) (node (lf 1056881) (lf 1107963581578444814) (lf 1056881) (lf 1056881))) (node (node (lf 270367) (lf 8043537100045640073232) (lf 270367) (lf 270367)) (node (lf 117111747322053) (lf 9371927873127721943092) (lf 117111747322053) (lf 117111747322053)) (node (lf 1712289) (lf 1098986072023400516) (lf 1712289) (lf 1712289)) (node (lf 3506473) (lf 1098968476817391652) (lf 3506473) (lf 3506473))) (node (node (lf 128104984289445) (lf 7822131141761518780444) (lf 128104984289445) (lf 128104984289445)) (node (lf 981897982156300482) (lf 9371900864724097204300) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7584178255) (lf 6125057697579801018376) (lf 7584178255) (lf 7584178255)) (lf 3539297))) (node (node (node (lf 42333143965709) (lf 878288799225069596) (lf 42333143965709) (lf 42333143965709)) (node (lf 1098981675520925860) (lf 9372026940224896368670) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 102762974726248130400518164) (lf 1157536164036034568) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445854496202495295672) (lf 9224281840953506480140) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12282224793) (lf 1080977167783411747) (lf 12282224793) (lf 12282224793)) (node (lf 4228341791) (lf 9372080991117006307372) (lf 4228341791) (lf 4228341791)) (node (lf 16980353243) (lf 141300800765972) (lf 16980353243) (lf 16980353243)) (node (lf 3350935) (lf 1107976775717404692) (lf 3350935) (lf 3350935))) (node (node (lf 99517413531813) (lf 8043744265628499492880) (lf 99517413531813) (lf 99517413531813)) (node (lf 179226167279687) (lf 8043681238323460374586) (lf 179226167279687) (lf 179226167279687)) (node (lf 15369543845) (lf 1157560357721391178) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 8560199068592405823526) (lf 3350935) (lf 3350935))) (node (node (lf 1417261) (lf 6862972507520915324956) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 9150548944137946316878) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577896691) (lf 7453367386077380771848) (lf 16577896691) (lf 16577896691)) (lf 3260783))))) (node (node (node (node (node (lf 17314365450) (lf 3441009) (lf 17314365450) (lf 17314365450)) (node (lf 11068532865974057410572) (lf 6863008536317934354460) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 990906280989769924) (lf 9298140911126400680014) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2056435) (lf 8560181037701221892104) (lf 2056435) (lf 2056435))) (node (node (lf 9887797121270329483274) (lf 954848888546943004) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1396180759832092710) (lf 7822203205952626606120) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 134155184308437) (lf 1157560353292206088) (lf 134155184308437) (lf 134155184308437)) (node (lf 68727732002907) (lf 1107962482066817036) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 100066162573446) (lf 1144030862041055267) (lf 100066162573446) (lf 100066162573446)) (node (lf 4228243487) (lf 8043618181331607306286) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 134151224066068) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 1044943972181000212) (lf 3547567) (lf 3547567))) (node (node (lf 125905424130181) (lf 5829873772398985314328) (lf 125905424130181) (lf 125905424130181)) (node (lf 127008023060679) (lf 9298086856935755857978) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 1157559260223012968) (lf 16577781959) (lf 16577781959)) (node (lf 3506497) (lf 1044926380263669798) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208351879) (lf 3539321) (lf 11208351879) (lf 11208351879)) (node (lf 12819226791) (lf 8043735265026314502172) (lf 12819226791) (lf 12819226791)) (node (lf 114912858300559) (lf 9150566962934502342742) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664461525) (lf 6124958620587021942796) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7527046286980976582788) (lf 954855485616750627) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8120639543) (lf 7822320299542938452008) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 1157552656979132428) (lf 5973385289) (lf 5973385289)) (node (lf 68727732084845) (lf 9002749776382260445198) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107160605) (lf 1144050653250650147) (lf 6107160605) (lf 6107160605)) (node (lf 466993) (lf 9150512897748741242926) (lf 466993) (lf 466993)) (node (lf 14967070879) (lf 1157559255659610148) (lf 14967070879) (lf 14967070879)) (node (lf 3326229) (lf 8560036937906308562980) (lf 3326229) (lf 3326229))) (node (node (lf 127005875314855) (lf 8043492068447412797464) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485877768) (lf 8855365006862502707272) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803273) (lf 5239505895649074839560) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457353) (lf 9002920942854914785348) (lf 3457353) (lf 3457353)))) (node (node (node (lf 92919001325703) (lf 3539327) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879702697) (lf 7822203200455068467230) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 9372063014101892137072) (lf 5436416017) (lf 5436416017)) (node (lf 136905775538391) (lf 6125057699778824273932) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 113811198828687) (lf 954862082686615587) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622809) (lf 8855419032465845207080) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 747686058359308302) (lf 1794139) (lf 1794139)) (node (lf 8523800671) (lf 8560181040999756775438) (lf 8523800671) (lf 8523800671))) (node (node (lf 120958896832669) (lf 6198817656675055681552) (lf 120958896832669) (lf 120958896832669)) (node (lf 2105505) (lf 9372080992216517935150) (lf 2105505) (lf 2105505)) (node (lf 1827025) (lf 1125991177113255974) (lf 1827025) (lf 1827025)) (node (lf 3309861) (lf 9076689887159191650340) (lf 3309861) (lf 3309861))) (node (node (lf 89462576903014139050622984) (lf 9150503878454858579992) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 50033081294923) (lf 9372026963314640552008) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930667) (lf 9002650693891923230728) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277139) (lf 1099005860212736104) (lf 3277139) (lf 3277139)))) (node (node (node (lf 7379454317793297612932) (lf 1080943082922598416) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16241868982) (lf 9297996769550045495326) (lf 16241868982) (lf 16241868982)) (node (lf 22683533396) (lf 738665108095639560) (lf 22683533396) (lf 22683533396)) (node (lf 113643749955258445950812216) (lf 7305793435686459179020) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6493974569610265067656) (lf 1117002666804314147) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12685107381) (lf 9150503889449974857772) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 1157562552718147598) (lf 6241869901) (lf 6241869901)) (node (lf 3162371) (lf 891802890870751252) (lf 3162371) (lf 3162371))) (node (node (lf 1319069) (lf 7379517363785671557136) (lf 1319069) (lf 1319069)) (node (lf 125908377247941) (lf 9371846809433940754486) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 1157536168196784198) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 7453367402570055188518) (lf 3359023) (lf 3359023))) (node (node (lf 8560118009301034123428) (lf 9297870667660967264284) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535388921925) (lf 9298140910026889052236) (lf 44535388921925) (lf 44535388921925)) (node (lf 1648386740367212590) (lf 738665112927502344) (lf 1648386740367212590) (lf 1648386740367212590)) (lf 3309923)))) (node (node (node (node (lf 9463472261) (lf 3178869) (lf 9463472261) (lf 9463472261)) (node (lf 12684992677) (lf 7822257242551085383708) (lf 12684992677) (lf 12684992677)) (node (lf 990904631520952460) (lf 9372026966613175435342) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66528305913909) (lf 9224263824355973709832) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 112709673787525) (lf 1134992876326117404) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416639143) (lf 9150368779262130241576) (lf 12416639143) (lf 12416639143)) (node (lf 1761367) (lf 88520081440780) (lf 1761367) (lf 1761367)) (node (lf 69827243630651) (lf 738668406630416398) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 117659959279750) (lf 1135024762163740707) (lf 117659959279750) (lf 117659959279750)) (node (lf 12819325103) (lf 8855337970971087274030) (lf 12819325103) (lf 12819325103)) (node (lf 6376087631) (lf 141304022384660) (lf 6376087631) (lf 6376087631)) (node (lf 3326217) (lf 1107996566926999572) (lf 3326217) (lf 3326217))) (node (node (lf 1026919682631073957) (lf 7600761203478323494936) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8486466157489772093634) (lf 9298122885732774887482) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1908841) (lf 134148204101665) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 1107976775717978150) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 1450033) (lf 9371927859933582409756) (lf 1450033) (lf 1450033)) (node (lf 999913480378728646) (lf 9298239994716249522262) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 9298276040563618513076) (lf 8559928838321111941132) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 43431850270731) (lf 954857684640038947) (lf 43431850270731) (lf 43431850270731)) (node (lf 3825541145) (lf 8855355982071061905448) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 1098966829160628236) (lf 5973286937) (lf 5973286937)) (node (lf 68727329366077) (lf 7305658328797149446158) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107389983) (lf 6862873421732043227152) (lf 6107389983) (lf 6107389983)) (node (lf 1564849) (lf 9298113871936450363438) (lf 1564849) (lf 1564849)) (node (lf 17114587343) (lf 882796797234806822) (lf 17114587343) (lf 17114587343)) (node (lf 3490073) (lf 9224119724561060380708) (lf 3490073) (lf 3490073))) (node (node (lf 1035923583082487942) (lf 7379454317788934766616) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128106595147973) (lf 9150539933640156676168) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063176) (lf 7231754255613330292744) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195211) (lf 9003056050843736145988) (lf 3195211) (lf 3195211)))) (node (node (node (lf 92918464454789) (lf 684626310546522128) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879686289) (lf 8043591150937750011934) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 10805583892) (lf 14027448521) (lf 14027448521)) (node (lf 140204310323415) (lf 8560027917512914272268) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 927837191354318991) (lf 1080963973643681827) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1564859) (lf 9150666016837537234984) (lf 1564859) (lf 1564859)) (node (lf 745547) (lf 1157532865903755278) (lf 745547) (lf 745547)) (node (lf 9445881521099733975230) (lf 909805197302775822) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4228112399) (lf 7600770206279531741200) (lf 4228112399) (lf 4228112399)) (node (lf 1663171) (lf 9298059832039456702516) (lf 1663171) (lf 1663171)) (node (lf 1810641) (lf 909834881834975265) (lf 1810641) (lf 1810641)) (node (lf 3260711) (lf 9002920925262728740900) (lf 3260711) (lf 3260711))) (node (node (lf 97318121824421) (lf 9372080980121890029592) (lf 97318121824421) (lf 97318121824421)) (node (lf 58829040082955) (lf 7822347340931912024140) (lf 58829040082955) (lf 58829040082955)) (node (lf 62129722466349) (lf 747672307484491784) (lf 62129722466349) (lf 62129722466349)) (lf 3318163))) (node (node (node (lf 106507) (lf 878287699444989976) (lf 106507) (lf 106507)) (node (lf 11363716799950966136868) (lf 9298077834343338311710) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7852466261) (lf 882794046778015752) (lf 7852466261) (lf 7852466261)) (node (lf 136905775456473) (lf 9076680866765797359628) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 29139004497941) (lf 1080976068271767587) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058221) (lf 8043735273822407524396) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 141298384551956) (lf 8389369941) (lf 8389369941)) (node (lf 3227907) (lf 1125990074983677972) (lf 3227907) (lf 3227907))) (node (node (lf 319523) (lf 7527172381168909221904) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 9371873831031705026614) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 1157560357452955718) (lf 1990851) (lf 1990851)) (node (lf 3391797) (lf 9076680881059448520742) (lf 3391797) (lf 3391797))) (node (node (lf 8560118009301034107016) (lf 7822176177757792567324) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928551710733) (lf 9298276018015710412876) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194665) (lf 7453232278088559411208) (lf 7584194665) (lf 7584194665)) (lf 3309929)))) (node (node (node (node (lf 13221601413) (lf 3277175) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 9297996768450533867548) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 8855419056655101018196) (lf 5436465223) (lf 5436465223)) (node (lf 1675407238955171892) (lf 9076707886164538376200) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 95118293049477) (lf 927828389891694622) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499303) (lf 9371756729744811786280) (lf 1499303) (lf 1499303)) (node (lf 135804653068487) (lf 747674506507853836) (lf 135804653068487) (lf 135804653068487)) (node (lf 13946306040904549089338) (lf 1107963581577723918) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 10330573028833030774804) (lf 1117012562409111587) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 17114325175) (lf 8855355985369596788782) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 1157516374705487908) (lf 8523604055) (lf 8523604055)) (node (lf 3211535) (lf 1108013059601661972) (lf 3211535) (lf 3211535))) (node (node (lf 1368103) (lf 6198817661073102192664) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 9298140900131284402234) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500509225) (lf 137449758998636) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342661) (lf 9224480013630762303526) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703087) (lf 6420223629252828135454) (lf 7583703087) (lf 7583703087)) (node (lf 5436465229) (lf 9372081014206750490710) (lf 5436465229) (lf 5436465229)) (node (lf 9298276040562678857908) (lf 882782497342128140) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 43433863667727) (lf 918829986595848227) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639145) (lf 8855364989270316662824) (lf 12416639145) (lf 12416639145)) (node (lf 16711885015) (lf 1125988426924900364) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606975676) (lf 9002758783581515202574) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1286173) (lf 6198808649475800924176) (lf 1286173) (lf 1286173)) (node (lf 1548465) (lf 9371909855430677545006) (lf 1548465) (lf 1548465)) (node (lf 761945) (lf 1157536166049300518) (lf 761945) (lf 761945)) (node (lf 3391773) (lf 882795694166409252) (lf 3391773) (lf 3391773))) (node (node (lf 31338833174565) (lf 7379481339386699038744) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035269) (lf 9150548940839411433544) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579047833768) (lf 9076428662987640897544) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3342667) (lf 9224281872839343685702) (lf 3342667) (lf 3342667)))) (node (node (node (lf 110512261111941) (lf 878288798419763216) (lf 110512261111941) (lf 110512261111941)) (node (lf 12550856885) (lf 7379535385880762466334) (lf 12550856885) (lf 12550856885)) (node (lf 16174948557) (lf 141303619682337) (lf 16174948557) (lf 16174948557)) (node (lf 9372063017957968363702) (lf 7231871351402665394188) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 26939175854093) (lf 954865381221548067) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094124061) (lf 9372062974519473537064) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356811) (lf 1157536164438687758) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056895) (lf 1044913186124136462) (lf 1056895) (lf 1056895))) (node (node (lf 14966579343) (lf 6420223621556246741008) (lf 14966579343) (lf 14966579343)) (node (lf 178125984563269) (lf 9298113875234985246772) (lf 178125984563269) (lf 178125984563269)) (node (lf 2105561) (lf 107759387836449) (lf 2105561) (lf 2105561)) (node (lf 3408169) (lf 9003056033251550101540) (lf 3408169) (lf 3408169))) (node (node (lf 128105521160359) (lf 6715326497336932417564) (lf 128105521160359) (lf 128105521160359)) (node (lf 12175328519691929477130) (lf 9371873843126332932172) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 13429734148749316948012) (lf 1044909887320129544) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3473761))) (node (node (node (lf 614411) (lf 954846689523687448) (lf 614411) (lf 614411)) (node (lf 12685058213) (lf 9150566932148176764958) (lf 12685058213) (lf 12685058213)) (node (lf 5704818709) (lf 909801896485855240) (lf 5704818709) (lf 5704818709)) (node (lf 9445854497302812360888) (lf 909804097791148044) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1243039678521868309) (lf 1144026468625399884) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16980091037) (lf 9298140892434703007788) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 108862456250388) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 1044926379994693652) (lf 3293443) (lf 3293443))) (node (node (lf 1315075283132653602) (lf 9371864802941729341456) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1630279) (lf 9372026953419035902006) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 111057922768929) (lf 15638241445) (lf 15638241445)) (node (lf 3424567) (lf 9002902911963730853926) (lf 3424567) (lf 3424567))) (node (node (lf 1425580) (lf 7379472334386467536924) (lf 1425580) (lf 1425580)) (node (lf 100344237589254090412032012) (lf 9150539936938691559502) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140753663492272) (lf 9076545756577952743432) (lf 140753663492272) (lf 140753663492272)) (lf 3309933)))) (node (node (node (node (lf 1122439) (lf 3424633) (lf 1122439) (lf 1122439)) (node (lf 4228243471) (lf 8043681221830785957916) (lf 4228243471) (lf 4228243471)) (node (lf 5302214671) (lf 9298239993616737894484) (lf 5302214671) (lf 5302214671)) (node (lf 139104933028053) (lf 1107960283043561480) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 918820095555379332) (lf 981891931754414110) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1515577) (lf 8043618178033072422952) (lf 1515577) (lf 1515577)) (node (lf 1108007568621101254) (lf 1157532865769537548) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1144052860663316666) (lf 7305649321597894688782) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 14563877001) (lf 1117024657037197347) (lf 14563877001) (lf 14563877001)) (node (lf 516157) (lf 7822347324439237607470) (lf 516157) (lf 516157)) (node (lf 8523603999) (lf 1157536165915082788) (lf 8523603999) (lf 8523603999)) (node (lf 3522833) (lf 1126034055449444372) (lf 3522833) (lf 3522833))) (node (node (lf 1324087980348203042) (lf 6862900447727854010392) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 57729796874311) (lf 8855355999663247949896) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621361843598065704) (lf 1126034055449444385) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3260743) (lf 9076689904751377694788) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1188989886728962057) (lf 3539325) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3288670225) (lf 8043537107742221467678) (lf 3288670225) (lf 3288670225)) (node (lf 5436448841) (lf 9298276025712291807322) (lf 5436448841) (lf 5436448841)) (node (lf 66528440148023) (lf 76973061865484) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 96217938927759) (lf 1116988373152940067) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416622745) (lf 9371900844932887904296) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 738668406630522894) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 7453367389375915655182) (lf 2089087) (lf 2089087))) (node (node (lf 4093878285) (lf 7379400270195359711248) (lf 4093878285) (lf 4093878285)) (node (lf 1515681) (lf 9298239972726016966702) (lf 1515681) (lf 1515681)) (node (lf 729121) (lf 1098969579348983846) (lf 729121) (lf 729121)) (node (lf 3490079) (lf 7453376408669798318116) (lf 3490079) (lf 3490079))) (node (node (lf 57727112241161) (lf 9371765728147973521432) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 9150566955237920948296) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742795) (lf 7231763262812585050120) (lf 7315742795) (lf 7315742795)) (node (lf 3293521) (lf 9003056054142271029322) (lf 3293521) (lf 3293521)))) (node (node (node (lf 110512261243017) (lf 900799095143424016) (lf 110512261243017) (lf 110512261243017)) (node (lf 12483739828) (lf 7896044219945569435678) (lf 12483739828) (lf 12483739828)) (node (lf 16174948497) (lf 725157614459142152) (lf 16174948497) (lf 16174948497)) (node (lf 9372058511608756486326) (lf 747674511205515276) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 82209907429036952849072136) (lf 1144016568389681187) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107765) (lf 7527172396562072010796) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967399051466) (lf 1157559254183215118) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 2105599) (lf 1125977980356362254) (lf 2105599) (lf 2105599))) (node (node (lf 270365) (lf 7379472327789397770256) (lf 270365) (lf 270365)) (node (lf 125907840344261) (lf 9298239976024551850036) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445732885817342951584) (lf 1157559257807093828) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522857) (lf 1107975676206350372) (lf 3522857) (lf 3522857))) (node (node (lf 101716168319113) (lf 7895918118056491204636) (lf 101716168319113) (lf 101716168319113)) (node (lf 113263389532354) (lf 8855401037858544992332) (lf 113263389532354) (lf 113263389532354)) (node (lf 8523751503) (lf 7231862342004387381256) (lf 8523751503) (lf 8523751503)) (lf 3162467))) (node (node (node (lf 42334217707533) (lf 783712100156727324) (lf 42334217707533) (lf 42334217707533)) (node (lf 1499191) (lf 7527046293573482151976) (lf 1499191) (lf 1499191)) (node (lf 134704738771141) (lf 1157552656710696968) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056315) (lf 1044912086612508684) (lf 2056315) (lf 2056315))) (node (node (lf 14429708441) (lf 1144027563506122787) (lf 14429708441) (lf 14429708441)) (node (lf 8523341883) (lf 7379508373079091216430) (lf 8523341883) (lf 8523341883)) (node (lf 14832853149) (lf 141302814277652) (lf 14832853149) (lf 14832853149)) (node (lf 3416479) (lf 1125991174495322132) (lf 3416479) (lf 3416479))) (node (node (lf 95119098552453) (lf 9372026932528314974224) (lf 95119098552453) (lf 95119098552453)) (node (lf 179226167328839) (lf 8855337977568157040698) (lf 179226167328839) (lf 179226167328839)) (node (lf 1099005867796758692) (lf 1126010968322555978) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3375425) (lf 909818391442309158) (lf 3375425) (lf 3375425))) (node (node (lf 33538124849165) (lf 7379481341585722294300) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082829) (lf 9298122896727891165262) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846332147) (lf 9002893888271801679880) (lf 16846332147) (lf 16846332147)) (lf 3285391))))) (node (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307602444) (lf 9371765730346996776988) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8117504253868195217548) (lf 9371927887421373104206) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007157) (lf 891787500258377736) (lf 2007157) (lf 2007157))) (node (node (lf 9887797121271134789642) (lf 981870486713819164) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12416639143) (lf 7895990182247599030312) (lf 12416639143) (lf 12416639143)) (node (lf 134154915848388) (lf 1125988426656464904) (lf 134154915848388) (lf 134154915848388)) (node (lf 68727732002875) (lf 1125976880844734476) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 117658348617862) (lf 981902372551442467) (lf 117658348617862) (lf 117658348617862)) (node (lf 8523341871) (lf 9297996778346138517550) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 141303619682324) (lf 14832738461) (lf 14832738461)) (node (lf 3178761) (lf 1098987168514752532) (lf 3178761) (lf 3178761))) (node (node (lf 99517413499013) (lf 6198808653873847435288) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023109831) (lf 9371873833230728282170) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 1157560359734657128) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 9003056034351061729318) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355835527) (lf 3162491) (lf 13355835527) (lf 13355835527)) (node (lf 11745419407) (lf 8855419025868775440412) (lf 11745419407) (lf 11745419407)) (node (lf 122609439695047) (lf 9298140915524447191126) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104664461493) (lf 7231763265011608305676) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1171471) (lf 981877083783626787) (lf 1171471) (lf 1171471)) (node (lf 3825639465) (lf 7896107275837910876200) (lf 3825639465) (lf 3825639465)) (node (lf 8120901717) (lf 76973061971980) (lf 8120901717) (lf 8120901717)) (node (lf 68727732019293) (lf 9076536752677232869390) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6107144203) (lf 1144052856904466556) (lf 6107144203) (lf 6107144203)) (node (lf 96718788214909369626001440) (lf 9298086850338686091310) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038159) (lf 1157560355171254308) (lf 14967038159) (lf 14967038159)) (node (lf 3408153) (lf 747687705345048612) (lf 3408153) (lf 3408153))) (node (node (lf 127005875364007) (lf 9150296712871999160344) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527527676485861384) (lf 9150512912042392404040) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803241) (lf 630578715964833800) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490121) (lf 9076707919149887209540) (lf 3490121) (lf 3490121)))) (node (node (node (lf 110511187370119) (lf 107212852977692) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879702673) (lf 8043564129339985739806) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 9372081028500401651824) (lf 7583965201) (lf 7583965201)) (node (lf 140204444672215) (lf 7231862344203410636812) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 783713206245908614) (lf 981883680853491747) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1531963) (lf 9150566937645734903848) (lf 1531963) (lf 1531963)) (node (lf 67626206978123) (lf 747675612126429198) (lf 67626206978123) (lf 67626206978123)) (node (lf 8523800639) (lf 891790798793261070) (lf 8523800639) (lf 8523800639))) (node (node (lf 990895282853224588) (lf 6641539514444890226704) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9445588753034933305504) (lf 9371765743541136310324) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105567) (lf 1157562554328760358) (lf 2105567) (lf 2105567)) (node (lf 3326245) (lf 9224263839749136498724) (lf 3326245) (lf 3326245))) (node (node (lf 89464347826477860678582308) (lf 9371864807339775852568) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 58829174317131) (lf 9298276015816687157320) (lf 58829174317131) (lf 58829174317131)) (node (lf 59930564993069) (lf 9076437670186895654920) (lf 59930564993069) (lf 59930564993069)) (node (lf 3293523) (lf 1126027458379612264) (lf 3293523) (lf 3293523)))) (node (node (node (lf 7379454317793767399558) (lf 1134986279256350736) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1482805) (lf 9371783745845017919518) (lf 1482805) (lf 1482805)) (node (lf 22683533398) (lf 738678858701897736) (lf 22683533398) (lf 22683533398)) (node (lf 113643749955258445145505848) (lf 7453367388276404027404) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7674638256168252850316) (lf 1135017065582231587) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107373) (lf 9298077842039919706156) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 90170758299668) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 909817289648668692) (lf 3187075) (lf 3187075))) (node (node (lf 1319065) (lf 9371765723749927010320) (lf 1319065) (lf 1319065)) (node (lf 117111747289221) (lf 9371864823832450269238) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 1157552660871446598) (lf 1876163) (lf 1876163)) (node (lf 3440943) (lf 8560172046994641551398) (lf 3440943) (lf 3440943))) (node (node (lf 8560081976655523119240) (lf 9371657643955939688476) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928820162635) (lf 9150666036628746534988) (lf 59928820162635) (lf 59928820162635)) (node (lf 1648379043382935598) (lf 9076536749378697986056) (lf 1648379043382935598) (lf 1648379043382935598)) (lf 3342691)))) (node (node (node (node (lf 11074084997) (lf 3309941) (lf 11074084997) (lf 11074084997)) (node (lf 11611185293) (lf 8043618171436002656284) (lf 11611185293) (lf 11611185293)) (node (lf 990906280989720716) (lf 9298276019115222040654) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68727329169461) (lf 8560199052099731406856) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95118293082253) (lf 1144000075715076124) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819292327) (lf 9297942731852075089960) (lf 12819292327) (lf 12819292327)) (node (lf 6376054855) (lf 141296639574028) (lf 6376054855) (lf 6376054855)) (node (lf 69827243499579) (lf 747675606019375118) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1253401) (lf 1144031961552699427) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 9150485876150976970798) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 747687700647411745) (lf 8523604059) (lf 8523604059)) (node (lf 3178765) (lf 1126010965704917012) (lf 3178765) (lf 3178765))) (node (node (lf 1026915284316102788) (lf 8043483061248158040088) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7896134315035445444742) (lf 9371909862027747311674) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642313) (lf 141303619682412) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227973) (lf 1125991174495895590) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 3244411) (lf 1122313) (lf 1122313)) (node (lf 3288719405) (lf 9372026939125384740892) (lf 3288719405) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 9372026971011221946454) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298276040563618382004) (lf 9076437672385918910476) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 25840603766799) (lf 981879282806915107) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639529) (lf 9298077839840896450600) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 1157559254048997388) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658288700) (lf 7453232281387094294542) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1270064574955225098) (lf 7379382255796850196496) (lf 1270064574955225098) (lf 1270064574955225098)) (node (lf 1564833) (lf 9371900848231422787630) (lf 1564833) (lf 1564833)) (node (lf 14966972575) (lf 1157532867514368038) (lf 14966972575) (lf 14966972575)) (node (lf 3522841) (lf 7305793448880598712356) (lf 3522841) (lf 3522841))) (node (node (lf 1035927981128999046) (lf 7822176175558769311768) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 110514274869385) (lf 9298113886230101524552) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579048063144) (lf 7305541231908302716936) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244363) (lf 1098986069003436100) (lf 3244363) (lf 3244363)))) (node (node (node (lf 110510650499205) (lf 878285499884830736) (lf 110510650499205) (lf 110510650499205)) (node (lf 16174686381) (lf 6863008537417445982238) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 141300800765985) (lf 16174948559) (lf 16174948559)) (node (lf 140204310323383) (lf 738667311950757900) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 927837191354310790) (lf 1116992771199516707) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 2056379) (lf 9298239969427482083368) (lf 2056379) (lf 2056379)) (node (lf 1007707) (lf 891801246435426318) (lf 1007707) (lf 1007707)) (node (lf 1153061709118423230) (lf 9002920913168100835342) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 6375596047) (lf 7822131135164449013776) (lf 6375596047) (lf 6375596047)) (node (lf 1613893) (lf 8855355988668131672116) (lf 1613893) (lf 1613893)) (node (lf 2105565) (lf 909834885526011972) (lf 2105565) (lf 2105565)) (node (lf 3309863) (lf 9076707901557701165092) (lf 3309863) (lf 3309863))) (node (node (lf 101716168335525) (lf 6346391615862070296604) (lf 101716168335525) (lf 101716168335525)) (node (lf 58829979607051) (lf 8855365009061525962828) (lf 58829979607051) (lf 58829979607051)) (node (lf 68726792233005) (lf 882780298318872584) (lf 68726792233005) (lf 68726792233005)) (lf 3375457))) (node (node (node (lf 5033271307) (lf 878296495538143256) (lf 5033271307) (lf 5033271307)) (node (lf 93091568025198314593222676) (lf 8043735266125826129950) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6241820741) (lf 1157532865501102088) (lf 6241820741) (lf 6241820741)) (node (lf 136905775456441) (lf 7453376395475658784780) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46731190542357) (lf 1117004865827602467) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058205) (lf 8855392013067104190508) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 107756703195156) (lf 6241820701) (lf 6241820701)) (node (lf 3252619) (lf 882796790993436692) (lf 3252619) (lf 3252619))) (node (node (lf 1351717) (lf 7822320286348798918672) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 9371900852629469298742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 133056343867586) (lf 1126008769299300422) (lf 133056343867586) (lf 133056343867586)) (node (lf 3424565) (lf 9224254833649393369126) (lf 3424565) (lf 3424565))) (node (node (lf 12550791341) (lf 8043537106642709839900) (lf 12550791341) (lf 12550791341)) (node (lf 59928820162629) (lf 9372062994310682837068) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194641) (lf 8560036922513145774088) (lf 7584194641) (lf 7584194641)) (lf 3342697)))) (node (node (node (node (lf 13221798021) (lf 3309943) (lf 13221798021) (lf 13221798021)) (node (lf 846773498580074636) (lf 9371783744745506291740) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5302214727) (lf 9298140914424935563348) (lf 5302214727) (lf 5302214727)) (node (lf 136905641320629) (lf 9224281838754483224584) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 112711552835717) (lf 954849988058570782) (lf 112711552835717) (lf 112711552835717)) (node (lf 16577388711) (lf 8043600163634562908200) (lf 16577388711) (lf 16577388711)) (node (lf 14967038151) (lf 747686058225090572) (lf 14967038151) (lf 14967038151)) (node (lf 140204578660539) (lf 1125977980355641358) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10330573028833030774792) (lf 1135026961187029027) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819226783) (lf 9150503890549486485550) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 882795697723179044) (lf 6376054815) (lf 6376054815)) (node (lf 3440913) (lf 1126027458379579412) (lf 3440913) (lf 3440913))) (node (node (lf 10846928735012546469922) (lf 6346391613663047041048) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1646665) (lf 9371927876426256826426) (lf 1646665) (lf 1646665)) (node (lf 1621361844068098120) (lf 141304022384748) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3162439) (lf 7453376426261984362564) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703017) (lf 6862945487022662680606) (lf 3288703017) (lf 3288703017)) (node (lf 5436465225) (lf 9150666044325327929434) (lf 5436465225) (lf 5436465225)) (node (lf 2023543) (lf 891789696731086860) (lf 2023543) (lf 2023543))) (node (node (lf 9961593105863934074890) (lf 927837185984806947) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12416639129) (lf 9150512894450206359592) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 1157562552583929868) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345000124) (lf 9076545759876487626766) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1946329101) (lf 6420169578360718196752) (lf 1946329101) (lf 1946329101)) (node (lf 1548449) (lf 8855419035764380090414) (lf 1548449) (lf 1548449)) (node (lf 761937) (lf 1044926383820439590) (lf 761937) (lf 761937)) (node (lf 3440925) (lf 9002893903664964468772) (lf 3440925) (lf 3440925))) (node (node (lf 22542605918217) (lf 7600842268271616311320) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 9298122893429356281928) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052578913616040) (lf 9224002615577585745928) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391821) (lf 9003056051943247773766) (lf 3391821) (lf 3391821)))) (node (node (node (lf 92919001391241) (lf 756683904920084496) (lf 92919001391241) (lf 92919001391241)) (node (lf 16308953269) (lf 7527109338470707314718) (lf 16308953269) (lf 16308953269)) (node (lf 14027432081) (lf 630578716837249032) (lf 14027432081) (lf 14027432081)) (node (lf 9372063017957968232630) (lf 7305658327697637818380) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 26939175854089) (lf 963872580610506787) (lf 26939175854089) (lf 26939175854089)) (node (lf 8389107771) (lf 9372080988917983051816) (lf 8389107771) (lf 8389107771)) (node (lf 1126021967399051466) (lf 1044923633766301710) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1056893) (lf 9003056021156922195982) (lf 1056893) (lf 1056893))) (node (node (lf 999903581619609742) (lf 6862945479326081286160) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 178126521434181) (lf 9371900851529957670964) (lf 178126521434181) (lf 178126521434181)) (node (lf 1777825) (lf 141300398391364) (lf 1777825) (lf 1777825)) (node (lf 3424553) (lf 9076843009546522525732) (lf 3424553) (lf 3424553))) (node (node (lf 128104447402121) (lf 6862900449926877265948) (lf 128104447402121) (lf 128104447402121)) (node (lf 12175328519692063694858) (lf 8043735291414593568844) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 13429788191944845393964) (lf 1107960283042840584) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3490145))) (node (node (node (lf 1155085) (lf 981868287690563608) (lf 1155085) (lf 1155085)) (node (lf 16443220149) (lf 9298140884738121613342) (lf 16443220149) (lf 16443220149)) (node (lf 7852433429) (lf 909815644542287880) (lf 7852433429) (lf 7852433429)) (node (lf 9445854497302812229816) (lf 9002920912068589207564) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1243039680132481045) (lf 981897974504865827) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4228341815) (lf 9150666019036560490540) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 141300532297748) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 91266713174036) (lf 3318163) (lf 3318163))) (node (node (lf 1315079681179164706) (lf 8043708236831480463376) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 47834058006599) (lf 9372062982216054931510) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547845) (lf 141300801044554) (lf 16443547845) (lf 16443547845)) (node (lf 3473719) (lf 9076689888258703278118) (lf 3473719) (lf 3473719))) (node (node (lf 1523884) (lf 8043555121041219354652) (lf 1523884) (lf 1523884)) (node (lf 100344827939109294114947084) (lf 8043744299713359953998) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140753663295664) (lf 9224119709167897591816) (lf 140753663295664) (lf 140753663295664)) (lf 3211631)))) (node (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 11142112670088899641358) (lf 9371846795140289593372) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6375989319) (lf 9372026969911710318676) (lf 6375989319) (lf 6375989319)) (node (lf 139104933028021) (lf 1125974681821478920) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 918828891648401540) (lf 1080950779503992862) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3825655861) (lf 8855274917277769089064) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 891801246301208588) (lf 5973401685) (lf 5973401685)) (node (lf 1135045111048782010) (lf 7453223274187839537166) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 972878685320454280) (lf 1135039055815114787) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 516153) (lf 7896134300734210031662) (lf 516153) (lf 516153)) (node (lf 14967070935) (lf 1157552658589745188) (lf 14967070935) (lf 14967070935)) (node (lf 3178773) (lf 7231871364596804927524) (lf 3178773) (lf 3178773))) (node (node (lf 100617059377319) (lf 7379409281792660979736) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259986953) (lf 9150503904843137646664) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608430249) (lf 1157562559563251828) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293511) (lf 9224263857341322543172) (lf 3293511) (lf 3293511)))) (node (node (node (lf 84122371432583) (lf 3359103) (lf 84122371432583) (lf 84122371432583)) (node (lf 7583703081) (lf 6862963501421172195358) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 9372063002007264231514) (lf 7583965261) (lf 7583965261)) (node (lf 69826975031351) (lf 1098955282677137420) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 113811198713999) (lf 1135002771930857507) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622837) (lf 8855401018067335692328) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 738678859104550926) (lf 16711885001) (lf 16711885001)) (node (lf 8523833463) (lf 9002893891570336563214) (lf 8523833463) (lf 8523833463))) (node (node (lf 85837127663781805736230924) (lf 7600761199080276983824) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105529) (lf 9372026949020989390894) (lf 2105529) (lf 2105529)) (node (lf 106390194915959185433296928) (lf 1157559255793827878) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3178789) (lf 8560181053094384680996) (lf 3178789) (lf 3178789))) (node (node (lf 26940786647049) (lf 7379535382582227583000) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769480) (lf 9371927884122838220872) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1007723) (lf 7305550239107557474312) (lf 1007723) (lf 1007723)) (node (lf 3162451) (lf 9224416983027188301898) (lf 3162451) (lf 3162451)))) (node (node (node (lf 6198790635083801870468) (lf 927820693310300176) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 133053390700724) (lf 8043618172535514284062) (lf 133053390700724) (lf 133053390700724)) (node (lf 6107619413) (lf 1157503178686709768) (lf 6107619413) (lf 6107619413)) (node (lf 2039929) (lf 9002758782482003574796) (lf 2039929) (lf 2039929))) (node (node (lf 82209907429036952849055752) (lf 918844280247222307) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094009373) (lf 7600977387255553949740) (lf 4094009373) (lf 4094009373)) (node (lf 137453719216330) (lf 1107974028549603342) (lf 137453719216330) (lf 137453719216330)) (node (lf 2105597) (lf 9224470993237368012814) (lf 2105597) (lf 2105597))) (node (node (lf 270361) (lf 7527046280379342618640) (lf 270361) (lf 270361)) (node (lf 112713432342661) (lf 9372026952319524274228) (lf 112713432342661) (lf 112713432342661)) (node (lf 876579) (lf 1157560357318737988) (lf 876579) (lf 876579)) (node (lf 3391789) (lf 1125990074984267812) (lf 3391789) (lf 3391789))) (node (node (lf 128105521160357) (lf 8043492070646436053020) (lf 128105521160357) (lf 128105521160357)) (node (lf 119860459299010) (lf 9298122895628379537484) (lf 119860459299010) (lf 119860459299010)) (node (lf 8523751471) (lf 7305649318299359805448) (lf 8523751471) (lf 8523751471)) (lf 3195235))) (node (node (node (lf 42334217805837) (lf 878304192388087836) (lf 42334217805837) (lf 42334217805837)) (node (lf 1396149973103861798) (lf 8855211866882985787432) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 134705007206597) (lf 141296371859464) (lf 134705007206597) (lf 134705007206597)) (node (lf 69827377979499) (lf 9003056020057410568204) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 12282175623) (lf 1080980466318344227) (lf 12282175623) (lf 12282175623)) (node (lf 4228309039) (lf 7600869301964008489006) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 10805411860) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 891820483057057812) (lf 3449251) (lf 3449251))) (node (node (lf 125905692598437) (lf 9298275985030361579536) (lf 125905692598437) (lf 125905692598437)) (node (lf 118211393167559) (lf 8043699252721969889338) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577798375) (lf 1157562556744679498) (lf 16577798375) (lf 16577798375)) (node (lf 3408193) (lf 9002920926362240368678) (lf 3408193) (lf 3408193))) (node (node (lf 59927477723173) (lf 7600842270470639566876) (lf 59927477723173) (lf 59927477723173)) (node (lf 121509793849541) (lf 9371909873022863589454) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007283) (lf 9076680864566774104072) (lf 2007283) (lf 2007283)) (lf 3309935))))) (node (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 11879686309) (lf 7379535384781250838556) (lf 11879686309) (lf 11879686309)) (node (lf 936861435992506508) (lf 9150666037728258162766) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 68727597867093) (lf 9002902895471056437256) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86321394720901) (lf 981891931620196380) (lf 86321394720901) (lf 86321394720901)) (node (lf 1515703) (lf 8043564134837543878696) (lf 1515703) (lf 1515703)) (node (lf 134155184283844) (lf 1157562552315494408) (lf 134155184283844) (lf 134155184283844)) (node (lf 68727731871803) (lf 9076897039547911536652) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 117659959279768) (lf 981902379597906006) (lf 117659959279768) (lf 117659959279768)) (node (lf 8523341855) (lf 9371783754641110941742) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 141303753916436) (lf 16980353181) (lf 16980353181)) (node (lf 3211529) (lf 1044946171204288532) (lf 3211529) (lf 3211529))) (node (node (lf 125906229502117) (lf 6862891440528599253016) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393151111) (lf 8043735281518988918842) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 1126027460996972648) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 9224416963235979001894) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 12819226767) (lf 9150566931048665137180) (lf 12819226767) (lf 12819226767)) (node (lf 113813078204559) (lf 9371927891819419615318) (lf 113813078204559) (lf 113813078204559)) (node (lf 134705544077493) (lf 7305550241306580729868) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 17043571204107) (lf 1144006672784883747) (lf 17043571204107) (lf 17043571204107)) (node (lf 3825639449) (lf 8043681228427855724584) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 141296640294924) (lf 5973385241) (lf 5973385241)) (node (lf 68727732019261) (lf 9224110705267177717774) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6107389981) (lf 5756068777307456864272) (lf 6107389981) (lf 6107389981)) (node (lf 1564861) (lf 9371873826633658515502) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 1125990077601628196) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 9002758795676143108132) (lf 3424537) (lf 3424537))) (node (node (lf 819750800968704134) (lf 9297870665461944008728) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 114912455614661) (lf 9371873840927309676616) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789159081) (lf 6051162634893771505672) (lf 132506789159081) (lf 132506789159081)) (node (lf 3539273) (lf 9224281871739832057924) (lf 3539273) (lf 3539273)))) (node (node (node (lf 110512261111943) (lf 119859854393379) (lf 110512261111943) (lf 110512261111943)) (node (lf 16174686383) (lf 6862999530218191224862) (lf 16174686383) (lf 16174686383)) (node (lf 101553901283135817486237712) (lf 9372081032898448162936) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140204444672183) (lf 7305649320498383061004) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 927828394321764486) (lf 1135006070465789987) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1414197357364871227) (lf 9298140890235679752232) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 778331) (lf 1157516373229092878) (lf 778331) (lf 778331)) (node (lf 115457138711704186634616894) (lf 9224263827654508593166) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 990895282853224588) (lf 6862900443329807499280) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1614019) (lf 8043618184630142189620) (lf 1614019) (lf 1614019)) (node (lf 1826977) (lf 891820489163980868) (lf 1826977) (lf 1826977)) (node (lf 3162407) (lf 8560199067492894195748) (lf 3162407) (lf 3162407))) (node (node (lf 89464347826477860678582280) (lf 9371900836136794882072) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 58829979623499) (lf 9372062992111659581512) (lf 58829979623499) (lf 58829979623499)) (node (lf 68727060930637) (lf 9224011622776840503304) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342675) (lf 9076897090125446414440) (lf 3342675) (lf 3342675)))) (node (node (node (lf 7379454317793767399556) (lf 1143993478645309456) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 64324987297813) (lf 8043681222930297585694) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 747686057956655112) (lf 1744981) (lf 1744981)) (node (lf 113643749955257345633878072) (lf 8560172032700990390284) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7674638256168252850312) (lf 954875276826345507) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107357) (lf 9371864818334892130348) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 141298250317844) (lf 6241869853) (lf 6241869853)) (node (lf 3195139) (lf 1044925280483049492) (lf 3195139) (lf 3195139))) (node (node (lf 1319057) (lf 7379535378184181071888) (lf 1319057) (lf 1319057)) (node (lf 125907840311429) (lf 7896134305132256542774) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990887) (lf 141300532609094) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 882796793678037030) (lf 3457327) (lf 3457327))) (node (node (lf 8560118005452542083208) (lf 6862945485923151052828) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928551710789) (lf 9298239989218691383372) (lf 59928551710789) (lf 59928551710789)) (node (lf 1648386739964330030) (lf 9224110701968642834440) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 3178857)))) (node (node (node (node (lf 13221568645) (lf 3211639) (lf 13221568645) (lf 13221568645)) (node (lf 12684992653) (lf 8855274910680699322396) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 9372062995410194464846) (lf 1695823) (lf 1695823)) (node (lf 1675407239156768852) (lf 909801898767892488) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 112710479126669) (lf 783713199668355102) (lf 112710479126669) (lf 112710479126669)) (node (lf 1564855) (lf 9371729708147047514152) (lf 1564855) (lf 1564855)) (node (lf 7986667591) (lf 738678858970333196) (lf 7986667591) (lf 7986667591)) (node (lf 67627146502203) (lf 909805195020632078) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 31337759285257) (lf 1080983764853276707) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819292335) (lf 7600977388355065577518) (lf 12819292335) (lf 12819292335)) (node (lf 6376087583) (lf 747687708901818404) (lf 6376087583) (lf 6376087583)) (node (lf 3244301) (lf 127550597431316) (lf 3244301) (lf 3244301))) (node (node (lf 1026919682362613892) (lf 8855139800492854706200) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486430125394151096454) (lf 8855419042361449857082) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642281) (lf 135250735710316) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260741) (lf 9076897053841562697766) (lf 3260741) (lf 3260741)))) (node (node (node (lf 22541666230281) (lf 3277179) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719401) (lf 9372062967922403770396) (lf 3288719401) (lf 3288719401)) (node (lf 999913480378728590) (lf 9298276023513268551766) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 9150688575524852891828) (lf 9224011624975863758860) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 43432789811215) (lf 1080958476085461027) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639513) (lf 9371864816135868874792) (lf 8120639513) (lf 8120639513)) (node (lf 14564384981) (lf 1107974028415385612) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672121417788) (lf 8560036925811680657422) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1270064576834273290) (lf 8043465042451602014224) (lf 1270064576834273290) (lf 1270064576834273290)) (node (lf 2105535) (lf 8855401021365870575662) (lf 2105535) (lf 2105535)) (node (lf 17114587295) (lf 891803996489564198) (lf 17114587295) (lf 17114587295)) (node (lf 3244315) (lf 7453367401470543560740) (lf 3244315) (lf 3244315))) (node (node (lf 1035927981531652230) (lf 8043537104443686584344) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107668906183) (lf 8043744296414825070664) (lf 128107668906183) (lf 128107668906183)) (node (lf 8855486620552901755048) (lf 7453115184498247565320) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260747) (lf 1126007667170312260) (lf 3260747) (lf 3260747)))) (node (node (node (lf 92919001325701) (lf 702640709056036880) (lf 92919001325701) (lf 92919001325701)) (node (lf 16174686377) (lf 8043600158137004769310) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 141302814277665) (lf 14027448465) (lf 14027448465)) (node (lf 135805189939383) (lf 9076536751577721241612) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1187857) (lf 1144014369366392867) (lf 1187857) (lf 1187857)) (node (lf 4094124085) (lf 9372026945722454507560) (lf 4094124085) (lf 4094124085)) (node (lf 8255135819) (lf 1157533965415399438) (lf 8255135819) (lf 8255135819)) (node (lf 1153061708849987774) (lf 9076707889463073259534) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 6375858207) (lf 7895918111459421437968) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 9371864822732938641460) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810593) (lf 1157536168062566468) (lf 1810593) (lf 1810593)) (node (lf 3326247) (lf 9224281854147646013476) (lf 3326247) (lf 3326247))) (node (node (lf 92919941079177) (lf 6420178592157042720796) (lf 92919941079177) (lf 92919941079177)) (node (lf 12175328519692063703115) (lf 9150512914241415659596) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 13429788193594314408012) (lf 891787497707831304) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3408225))) (node (node (node (lf 122891) (lf 918841536568459288) (lf 122891) (lf 122891)) (node (lf 12416622757) (lf 8043744273325080887326) (lf 12416622757) (lf 12416622757)) (node (lf 7852499029) (lf 891801246032773128) (lf 7852499029) (lf 7852499029)) (node (lf 136905641238745) (lf 891789699281633292) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 46732801155093) (lf 1135019264605519907) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992669) (lf 9371900847131911159852) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 107762944606228) (lf 8389369933) (lf 8389369933)) (node (lf 3260675) (lf 891803990382395412) (lf 3260675) (lf 3260675))) (node (node (lf 29140078370853) (lf 9150503874056812068880) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 8855419040162426601526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 1157562556476244038) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 7453376409769309945894) (lf 3359031) (lf 3359031))) (node (node (lf 12483674284) (lf 9371702679952213475356) (lf 12483674284) (lf 12483674284)) (node (lf 59929625468997) (lf 9372081008709192351820) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584194609) (lf 747672312182259720) (lf 7584194609) (lf 7584194609)) (lf 3178861)))) (node (node (node (node (lf 882795696314450053) (lf 3375481) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1433647) (lf 7527172387765978988572) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 9371927890719907987540) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664576213) (lf 1044909887589253128) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 112711552966797) (lf 954870333990141982) (lf 112711552966797) (lf 112711552966797)) (node (lf 2023607) (lf 9371765736944066543656) (lf 2023607) (lf 2023607)) (node (lf 16577716439) (lf 747674512614801420) (lf 16577716439) (lf 16577716439)) (node (lf 1144052860663513306) (lf 6125057700878335901710) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 84628054252200188107194376) (lf 1144034160575987747) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325167) (lf 9298077843139431333934) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 1157532867380150308) (lf 8523604047) (lf 8523604047)) (node (lf 3457297) (lf 134148204101652) (lf 3457297) (lf 3457297))) (node (node (lf 1324083581899038754) (lf 6420178589958019465240) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 57729259987013) (lf 9150666026733141884986) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621361844068098088) (lf 1108019659557224564) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3211591) (lf 891820485607211076) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188972293469110281) (lf 3473789) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 3288702993) (lf 7379454321087469649950) (lf 3288702993) (lf 3288702993)) (node (lf 7583965263) (lf 9298239996915272777818) (lf 7583965263) (lf 7583965263)) (node (lf 69827109511255) (lf 909804095509004300) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 96216999387271) (lf 981880382318559267) (lf 96216999387271) (lf 96216999387271)) (node (lf 16711622839) (lf 8855392010868080934952) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 88520215658510) (lf 14564368585) (lf 14564368585)) (node (lf 1153060609606779068) (lf 9224119712466432475150) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 4093878293) (lf 6641530507245635469328) (lf 4093878293) (lf 4093878293)) (node (lf 2105533) (lf 9371927869829187059758) (lf 2105533) (lf 2105533)) (node (lf 729169) (lf 1157552658723962918) (lf 729169) (lf 729169)) (node (lf 3359007) (lf 9076680879959936892964) (lf 3359007) (lf 3359007))) (node (node (lf 57727112241189) (lf 7822203197156533583896) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 9371909869724328706120) (lf 128106595131529) (lf 128106595131529)) (node (lf 893035) (lf 6051171642093026263048) (lf 893035) (lf 893035)) (node (lf 3457357) (lf 1126008766681940038) (lf 3457357) (lf 3457357)))) (node (node (node (lf 110511187435657) (lf 774698303698001936) (lf 110511187435657) (lf 110511187435657)) (node (lf 16308986037) (lf 7600896314765679738910) (lf 16308986037) (lf 16308986037)) (node (lf 16174948553) (lf 725156514947497992) (lf 16174948553) (lf 16174948553)) (node (lf 9150697582724241866934) (lf 7453232280287582666764) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 82208726765350394861289480) (lf 981886979388424227) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094074925) (lf 9371765739143089799212) (lf 4094074925) (lf 4094074925)) (node (lf 122060556427466) (lf 1157552657113350158) (lf 122060556427466) (lf 122060556427466)) (node (lf 1056889) (lf 1098956382189486094) (lf 1056889) (lf 1056889))) (node (node (lf 1318945) (lf 7822176171160722800656) (lf 1318945) (lf 1318945)) (node (lf 178126521466949) (lf 9150566944242804670516) (lf 178126521466949) (lf 178126521466949)) (node (lf 2105553) (lf 1098986069003108385) (lf 2105553) (lf 2105553)) (node (lf 3457321) (lf 9224416962136467374116) (lf 3457321) (lf 3457321))) (node (node (lf 97318121808009) (lf 7379409283991684235292) (lf 97318121808009) (lf 97318121808009)) (node (lf 120410416455883) (lf 8855392030659290234956) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523751531) (lf 1125974681820758024) (lf 8523751531) (lf 8523751531)) (lf 3514795))) (node (node (node (lf 24740957921293) (lf 981891931351760920) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443154597) (lf 9371927861033094037534) (lf 16443154597) (lf 16443154597)) (node (lf 64327135043605) (lf 909801900177178632) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445854497302006923448) (lf 9076707888363561631756) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1243039680132513813) (lf 981897981551394894) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4228341807) (lf 9372026947921477763116) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 111061479538708) (lf 14832853197) (lf 14832853197)) (node (lf 3326211) (lf 1098969576328445972) (lf 3326211) (lf 3326211))) (node (node (lf 1315079681447600162) (lf 9371900831738748370960) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 179225630408775) (lf 9372080996614564446262) (lf 179225630408775) (lf 179225630408775)) (node (lf 16443547813) (lf 1157559258209747018) (lf 16443547813) (lf 16443547813)) (node (lf 3359035) (lf 9224263840848648126502) (lf 3359035) (lf 3359035))) (node (node (lf 1523886) (lf 9371720694350722990108) (lf 1523886) (lf 1523886)) (node (lf 100344827939109294114897932) (lf 8855401038958056620110) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1153054011328954544) (lf 7305793433487435923464) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3244399)))) (node (node (node (node (lf 13355786375) (lf 3473785) (lf 13355786375) (lf 13355786375)) (node (lf 11879702695) (lf 8043699236229295472668) (lf 11879702695) (lf 11879702695)) (node (lf 5302181903) (lf 9372062998708729348180) (lf 5302181903) (lf 5302181903)) (node (lf 136905641205941) (lf 9224479997138087886856) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 918828892453732493) (lf 1144001175226703902) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825655849) (lf 9150422822457658785832) (lf 3825655849) (lf 3825655849)) (node (lf 8120901719) (lf 1157533965281181708) (lf 8120901719) (lf 8120901719)) (node (lf 1144052310303523002) (lf 8560027918612425900046) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 2080612363) (lf 1144046255204073507) (lf 2080612363) (lf 2080612363)) (node (lf 516145) (lf 8043708253324154880046) (lf 516145) (lf 516145)) (node (lf 14967070927) (lf 90167201529889) (lf 14967070927) (lf 14967070927)) (node (lf 3277077) (lf 7305658340891777351716) (lf 3277077) (lf 3277077))) (node (node (lf 96218610196615) (lf 7526983234382605828120) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259970569) (lf 9298077857433082495048) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 1126035157578367094) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342663) (lf 8560199085085080240196) (lf 3342663) (lf 3342663)))) (node (node (node (lf 92918464454791) (lf 3383707) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583703057) (lf 8043555122140730982430) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 9372081016405773746266) (lf 5436448785) (lf 5436448785)) (node (lf 1684415537923153974) (lf 1107962482066096140) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 96217938911367) (lf 1144009971319816227) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416524441) (lf 9150548923247225389096) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 738668412871671822) (lf 14564270233) (lf 14564270233)) (node (lf 8523833439) (lf 9224254820455253835790) (lf 8523833439) (lf 8523833439))) (node (node (lf 103364831715468) (lf 8043483056850111528976) (lf 103364831715468) (lf 103364831715468)) (node (lf 1450145) (lf 9298276001523035996206) (lf 1450145) (lf 1450145)) (node (lf 1827037) (lf 1107976778603741222) (lf 1827037) (lf 1827037)) (node (lf 3195173) (lf 891802893421166628) (lf 3195173) (lf 3195173))) (node (node (lf 57727649128485) (lf 8043618169236979400728) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443753096) (lf 9150666034429723279432) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 876619) (lf 8559928836122088685576) (lf 876619) (lf 876619)) (node (lf 3195219) (lf 1098989367538319434) (lf 3195219) (lf 3195219)))) (node (node (node (lf 7379382255801213173892) (lf 954842291477176336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16241836212) (lf 8855274911780210950174) (lf 16241836212) (lf 16241836212)) (node (lf 185823505596500) (lf 88519813005320) (lf 185823505596500) (lf 185823505596500)) (node (lf 66528440393833) (lf 9076545758776975998988) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 79724190736521) (lf 981894683016511560) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107757) (lf 8043699245025388494892) (lf 8389107757) (lf 8389107757)) (node (lf 137453853434058) (lf 1157560353694859278) (lf 137453853434058) (lf 137453853434058)) (node (lf 2105593) (lf 747687700647411732) (lf 2105593) (lf 2105593))) (node (node (lf 270353) (lf 7822203192758487072784) (lf 270353) (lf 270353)) (node (lf 125908377215173) (lf 9372080995515052818484) (lf 125908377215173) (lf 125908377215173)) (node (lf 23757406242) (lf 1126007669787672644) (lf 23757406242) (lf 23757406242)) (node (lf 3457325) (lf 9224480012531250675748) (lf 3457325) (lf 3457325))) (node (node (lf 128104447385737) (lf 8855148809891132719132) (lf 128104447385737) (lf 128104447385737)) (node (lf 119860593516738) (lf 8855419052257054507084) (lf 119860593516738) (lf 119860593516738)) (node (lf 7583948847) (lf 7453223270889304653832) (lf 7583948847) (lf 7583948847)) (lf 3228003))) (node (node (node (lf 9887652997286160605194) (lf 900805692213190684) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11437512784544570728486) (lf 7379481348182792060968) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1098999269854716100) (lf 1157559253780561928) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 69827377979483) (lf 9224416948942327840780) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14429659271) (lf 1117009263874179107) (lf 14429659271) (lf 14429659271)) (node (lf 4228309023) (lf 7896026214343152943150) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 17247862804) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 909834881834975252) (lf 3482023) (lf 3482023))) (node (node (lf 99517145063557) (lf 9372062961325334003728) (lf 99517145063557) (lf 99517145063557)) (node (lf 127007486189767) (lf 9298077849736501100602) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257863) (lf 141302814310504) (lf 15638257863) (lf 15638257863)) (node (lf 3440961) (lf 9076707902657212792870) (lf 3440961) (lf 3440961))) (node (node (lf 59926403915789) (lf 7379508363183486566428) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 8855419053356566134862) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846348531) (lf 9224254817156718952456) (lf 16846348531) (lf 16846348531)) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p32119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dd42a98343067a0abc88390f0886f1b6c36f8b7516da129436e8b770c0e1b845b984370b8e2d942e48ad70da20d0419b866710361bf438a910518f643bc63f89650ade08fc319862921fa159c10a81790b59441636d86df16ea2db425286dd16ee181c3688667103e1bfc3ab881b0dfa1c543708b73086e171c5b285c915ae155c2a68341066e440c87e840d042a0d6c1db816d1b0607243198179152d43f603a809112ca057c87e44378db61b7c5ba86e116e61b745bb86d118fa35fc1d883b7220610dc40186fd1036441c8828b6d0c0e129433351058db61b7c5ba8c7d220e35fc1d883b71aaa359c1ca8467220a127c1bc835522133fe43ca5107855a0abc54b805b1375441663e8d7f07620edc36d86e116e6440c21b88030dfa206c36f8b750da2154c2a6866716d7181424444378db61b845b986d10aae15342a285f1087a10dc2228b6516d6259420680df0861440e11e823f152e01644b251018aa60d0c19e811ca1ff1b6c3708b730dba2ddc1ac8b650b8e31f41db8d7ea1fb111406e50fb86b2120287cc23f088a17c284dd09b140943de17084f30cce1ac440c90f5906a20ca879d0ef12ca00bc878c11d137543be2ab83430682024407450ed8e8643ae3e58790a1cf439c5a250e98dba1b6c5bb86df16ea2db430390d2a1cf05e413c472d8e061cb2872c4731a09438e0298008a1c3341c32f8cfaa1bf2dac28c8a50a1bb0d4c86dc55f0f12436641387daa1af154c1a1833d0036047286ac54d06860cdc0a350d3995a1b6c2a683370686051450281351a09434620a8d6ea00f15dc5f0c5fd200d1f0e37086df17c2171c61a46ef80061f0c3fd86eea19f155c2a9801300160efa866c7470e0b209c38250cba04a066a82cc74f20b20de2864c26702ed431e124817903c1431624f86d705460bf431d83250cca42843bf439386920e4a85bc451216d430e2a28430a1830cbc2a28154a17f14f4363883d0f9942f617690bb82c6050a85cc16305ce0c241a24997816202bc4cb50b786b20eea854c3470896147c85a90a90ab60f5c25b83709937326464d83448bef1b842fb50b589ea13dc1b84ce799ce33941a249b587ae10b24d0c9a1015a26d2859c77d064942c62f585e4a153112c854855aa15f07840f58581035d42b61a3836ea15705e40f550a9875210b232cc3490702002232ac6550ace1962853c60104c142962b58008a1471c0c3ec50a18dfa206a84fc8350eb942760b185052137025c0a247d5906a1f22380c7010faa14f23dcc4ef0b9a08141fb87610fae1ee241ec83f107942662658f4ea12f20d43b5509583d200ac1de47c18f821cbe408872ea127345c68a8344a12315241df508f8ae20dba846c5a90cf1422e4d386091349324612482eb02f2323e6488c8f0689349e6938d2906891cd609e826d0e6a1db640e876ca11317fc2b650878b0215b2842c2eb04920d12841c579080533ae6748ceb0689412e8258748a1031eb43e0507f8e621f2c418507d86960f7a3bbc83f0eed41ee16681f687170d241c550798daa13cc192813d0efa41de41a8732a0eb20d440050738f8241c6408882ca0df083404c506d8aee15b2835c6010ad91fbe41387eea0d31b943f785cea0cf40940cb50658fba157a831c6e10dba1b6c5a18b3d0b8e2c625ccc54d0a8a136254fc5570a9a006c004800f153b002c206468f899a4142345c341066e005400982148d071b7436d86830d0a1a2c3478c3e8d131b8436f8a9f1532163454e46838dba1b6c3448b950d062e62344c6890cfa2e4a82bd05706ed1e763e5879ca0c309ec085505f8032031a82ed00f0e8d30a637086df18511be637c874ea0b71d3c1bd90598df21e7a389c82b0e25415e3ce87cb0e9941563778002a0a7003c0044c298b22164c6145051891e413e1bd8465209b1e5c825c82b0f7d1eb640887aca09301ac823c357208b1e2437286e38dc6000a821c5b70abd1d1637c87448fc306dc378c6df0dba157c3ed87e10dca1bc439e87c302ea118c13284670c594106301856ca07f1b7436d8563204140f636e86db0c06408281dc6dd0db6159c81050398696004c1ff8370a06f3fe43de4fef80d63fba7f8c0031fe205da38ec8270e3904be0358135025d408e0b59022a06b006c00447c58f961f12817d02f0abd40ce30690318abe118c817c7e1205b1fec3e1502b845207da814c3ab0b55409e0ca90258abe1d2441587dca04708640cd5021859a1a6280ec5bf2039407e0db8198a03b16dc6ba501b8026002280cc0ef1a09405e2b086e10dbe155c2a9857f077616d280ac5530a9a00542445013826a03da808c7e10abd403e413873c8e1b209c386500d9faa1eb2805c63d1681402631d8c0ea00f1b7c36e82770c5540167fd83d4a0071f2c3d850019a3606dc6b84fff804a00227fecd23036e360a376c3d30f5a1bb4375c6eb00053fee7ee87ac9ff3209c3c44fe59fca1d227fbc55f0fc61bce37a86f300053fd601080089fe7000c7f8c73d104e1b8a7f7c13501093fb600c80089fd705ac2af4fe986f63f9e3cb8fe58dd21b9e37380029fc7157c1bd8fe18fba3f7e41587969fbb1bb47edc7df0abd2bf636f86dd15fa2c8c3048b249fb330142ee8bfe9faf172c2e68c369fab20443ef4fd390561d227e8c073082a0f527e7c16b03353f362c286529f97155c2a9837d0771) (ReplayFast.packedGroup 6 0x3a409989728dcb15cc37086df0b0207442d6459d8dbe1b6c5f686dd17de18242ce90071b19167680386db0dc22fa436e8bef0b861b7c5f682a905b6182413290e90ae605b447886d104d61dac37d88190cce12942548bd9174240542af818f0b3a1f7437487970e921f6c37287890dbe1b6c5f686dd17de182462982db21d215cc47886e117d2155c1a183410b5a16ac0d881df03a20e540748d3d12e6065c0cc823f06a643146ad8379075635a2874c6db0dba2fbc6bf900721cf360c35190dfa07a3622869c7db0abd40362af900d07a142f64b9909b805e2dca628c6df0db62fb436e8bef067a0cdc302860917a709e45a74b778e6620d43924b75963202c45e94b73823a27125b6c02301cd2d9619e833704f12d8e1a08337001206145a2c00b042904ce09981f90b9201dc0518ca695af1b8436f85ad00b616aa528c6e10dbe360c69181df0b6b16d42b085b2940b31c4636839718f51e8e33383a5103e18ce40387a28c5b18cc2b1862c937700440044965802a003c0f548d186820cf40f181e9064300347f6409782da09e2021c0970086154c2a68482812f1b6c3708b730dbe2dd41908b630b1a110436e8b770da2153430280970ade16ac2b3862b11a22b5c11c85c905be17c440086fb10661ac427990bd1409234604b856f0dbe1b7437083210b56159c31585810b6a181436d88d106820cf419b90c702f200b410a800b12ca2a5c4dd496580ea1b6c3708b730dbe2dd41908b630b1a12a422086d1055e199c40d86fd14a2057438a8a05011a259411f80dc94a301d436d86e116e61b7c5ba832116c6163425486dd16ee1b4487b8a510b8e25940488b64952f435c00440978db61b845b986dd16ee1b7c5ba832116c616346bf85c716ca172456b8605095223442a98343067a2a5c03a8091012e25945028a51055e26ec54f811c952f1b6c3708b730dbe2dd41908b630b1a33ec2a68343066e328c0a381351409010e36d86e116e61b7c5ba832116c6163436e8b7711a22db43038043069e004c34590d315ae2dac2e48d7e869f0dbc84785751b05010e36e86db16ee1b7c5ba8b6d0c0e1b845b9832116c616342ab854d067a0cdc1a78b65081a01d40218b6b1b1a172456b8091012e259450290e9055a0aa48738a96808715342ab86db0dba2ddc3708b7306422d8c1a78b65081a01d436f8b750b1a23441a0833d1afe172456b8091012a025c4b28a0521d20ab415782a9152e26ec5a2817903d6010c0044b6b8dc21b7c36e856f0c52159c2d5434f8b8e0d3c6aa43218db61b7c5ba86e116e61b745bb8b6b16ca171c1908b6d0c0e36341fb88379aaa10de2398cfe87ef1b7c36e857521f50c862ab8437005a154c62883bd0b16426c1a686db0dc22dcc5b58b65087a1b745bb85c709de1b7c5ba86d1067a0cdc877807507ee1ed43db86fb0dfe200441b85f1064208e411e86b115ae2a5c302860921cd314684d8361069a1b6c3708b730dba2ddc5b58b650b8e314421e84ef086e00b436f8b750da20d0419e83ab005235fc2c78a9703d607a42c381af21de01d41fb90f10f6a1bec3e7853d21be43ce106809ca1bf1b6c2ab83430682039c05e80bb21bd43be36d8b6b16ca10dc016855706860d04074910d12c9426e2a9854d09012dae21b802d0dc21b7c2ab85530a9a2dac84d8359077e405c2d6856f0911426e36d86e116e62dac54b8437005a1b745bb855306860cf484d85c921e62b5a84dc6dd0db62ddc36f8b7516da181c3708b7316d62a5c2c78d7f1b1a15bc87e4b6b886e00b436d85570aa615341a1833d066e2dac84d858b077e0d645b68cff023a26ec07681431409426e5b5909b1b1a35fc2d090ef21fb1b7c36e90fb8bfa18a2877c5530a9a43ea84dc6db0dbe2dd436e8b770aa61534302860716da0d642444b6b886e00b436d86e116e61b745bb85570aa615342e490fd15ae43bc4b2909b081a0efc03a80970b1628148748b6d21e22dac52850f1886e00b436d86df16ea154c1a1833d095a43c2528c6dd0db62ddc27986e116e6111411f815f0dbe2dd4368834314a143a636e86db16ee13cc3708b73088a08fc0af86df16ea1b441a18607094a2946333881b0dfa1c543e880d90a7a053405290c114a1426e36d86e116e61b745bb85c915ae43f421b802d0dbe2dd436885530a9a0d0c19e8337069a0d645b68607094a13ac874858b0cce206437d87c908f204744dd80ed213543a636e86db16ee0d645b686df16ea181c1ad86e116e610dc01685c915ae0d0419e81eb02f218cc2f58d82886f1b6c36f8b750dc22dcc36e8b770aae154c1a0833d086e162c2c78a9721d231f41df81eb0b92171c2bc8ad716ca05e41ac8b450c66182463f50e98db61b845b986df16ea10dc2c78a972206441c02d8059137625940ae84ad088a43a45b2910b221b1b6c3708b730dba2ddc2e38ca700f2444a874c6db0dc22dcc36f8b75086e163c54b805912ca016c4dd91072206155c2a6910d081a0d641ad911121d22b5c03b9113a1aa2812874c6db0dc22dcc36f8b750b1e2a5c36e8341066e085487481790c65444636e86db16ee1b7c5ba8b6d0c0e1b845b98341066e329c65685c90c662b5c887c1790429443636d86e116e6111436f8b75095a0574885c075220b037438a86fd21ff1c9c08a44378aa6153487e843721fe120287ec6db0dbe)) (q (ReplayFast.packedGroup 6 0x199a374c6e9140a35241ce8d5095531b8436d8aa90b1a2c62554c6e10db62aa45e14fe186820cf48554bed8b1e41d25f4c7370f992f66393881d0fa12e8637f87168e6f20fc39b4b75822e2ddc09e480f9056203a5a7c6df0db62d3a5b6c5770c552d3e24c86508dd328141cf86e891e7359c2478d9082671b8436e86db026623cc6224b198b262b3a573c577031d2abe6ae83e71af12aa62c78aa8944300cc63d49c58dba1b6c36f8c470dc231142ab8553077e2f242c6803118f525ce29e866721421f42479c5cb15f102de05b80b911e32d0c2ef8c1082671b8436d81328dd30e646b2421b8dc21b7c2da86db188627245678bc30b2600d463d41338b8e173457b40fd81fa2d3c302880300ea04cc2c5821b0dbe1b6c5f686e117d21b442ab854506820cf45d090d7138a0574256866710361bf438a86e916da25cc11f844501ba036401680a503c200ac0cf843116e91ba65d08133169e15bc37086dd06821b7c19785ad0ace160431586e904a6008481546e9866e2d3c36f81330ade1b7437085ad0ace1b6c5f48aaf047a2fb42c5860501fa1b445d090d7138a12b4333881b0dfa1dfc0ae8bef11e21724573854d0686010c13181ed1632050c17e8a2105c20c9207ec6db0dd223cc07e8008969f086c36d86dd17de1ba447986df17da154c2a6833d066e09e454b8483169e27145ec8c518c1240625b6c55706860d0419e803f16da078207ec6df0db62fb415782a3138a03f40214c49876e0db25e9c35721da05d2478c8f117431ba436d88f3001123c600d802718fa086c69086db06820cf40f08d39036a2aba401c6db21aa28843708be90dba2fbc19b83410436085457385c90e07329c09a8cfe8dd304cc10d86db0dba2fbc3708be90dbe15341a18341066e1ba4381821515ce17246538c7d028e288403b8973009601342da47038dd204cc2c5821b0dbe1b6c5f686dd17de1b845f486d10aa60d0c19e80750016314463e8c49023a17244e28ae7095a0abc044866712e6208c11f844501ba1bd6381871a8dd304cc2c5821b0dbe1b6c5f686dd17de1b845f486d10aa60d0c19e8337005a1ba408e89c5095a0abc37a89730112021c5738a210b9233fc87b80eb0c0a2f4a37ac6df0db62fb41a1833d005a154c374811d138a0abc256801300ea04cc1a0821b1fc22abc0f085810b1623c436e8bef0dc22fa411f844500622e842d086f515ce024c5108803169e1d7430480eb1a09200e19b821b0db623cc19e82790f2317f42b646f58da2172410285f11aaa200c1a986fd0f22206c37a86670e8618240ba46e9805a0d0410d86db0dba2fbc3708be90aae15341a18337042a03a457386e912e53f8601686db0aae154c1a18341067a3f8407490bc9fc31b7c36d8bed055a06c401681330b16086c36e8bef0dc22fa4368855306860cf419b8013023a405c4e285ad095a00bc2b7897304f202240438b4f15ce288430485c921ed04ce10d86df0db62fb43708be906820cdc09982151fc22abc2c790c5219e002c0448ba118f600cc4b950c58db623cc004821b0dbe1b6c5f686e117d23f84557858f1a3a009c69b81b5003631ea83ac02f18f53f8610d8133066e0d0410a86db11e60cf40f581e3003a1cd600580088267086c36d86df17da1b745f786e117d20d0419e8ae70b9235fc2c6858f17422abc0f5805900a625cc0998a21013a435210dc6db0dbe2fb436e8bef0dc22fa410d80110e6a2abc2c78fe115ce06342e485731afd3f86106821a8f133f842af4735843601d40b686db0dbe2fb436e8bef0dc22fa43688735174212a4220858d040a2b9c0bc8b4f0c120b6c154866710321dae37d876b04d51d7636f86dd0aa615343a9c4810c59081611c85c905be08142f890750eb91cd636d873500b21e244b947358db61b7c5f686dd17de154c2a687350c0a1d4a5b9c02101cd1cd610d801100ea05b436f86db17da1b745f7855306860cf48318a21014213cc1708179169e0aa439a80eb16e51cd60ad8734a0c70d0c2a6833702851e26067821b002243ca10dc16d0dbe1b6c5f686dd17de1b845f485530a9a0d0c19e8337043616342c78ba1155e16744b9878902be418c0bc8b4f05b6051c51090c5023a271407585eb19fd4316154802d00b6271425680eb022e09b484b8724a12b155c2a98341067a011c84a509b805607a2831c6db0dbe2fb43708be9043616345d0858f155e16744b986dd17de15341a1833715ce1ba62e48ca700ee1ba23c4c6db0dbe2fb43708be9043616345d0858f155e16744b986dd17de15341a183370c122d3c0bc817f15ce04cc374459d8aae0d0c1a0805901d1086e36d854d06860cdc10d859d0dd3051c510421b8dd21b6c36f8bed0dba2fbc2a9854d04361d4e303848317b1086e87486e10dbe1b6c5f68aaf055a16d4372816d04351ba687486e50db605b436f8bed0dc215341a183370c0a051c510859d155e16d4156821b8db61b745f783370a9a0d0c0a38a2105c213cc0ad8553067a1ba44b9821b005a426a10dc6e10db62fa4222823d0dba2fbc3688341065e07243a987550df61bf441987150efe1ac406d8325014a086c11490628dd31b8436d8be9047a1b7c5f686d10aae0d0c1a080e9005a015c0e489c50eae12b437f881f0ccd167636d859d169e43a436e8bef0dc22fa42ab8343068205e40bf81df15ce) (ReplayFast.packedGroup 6 0x3542401c5f90ade1df62be856c8e07035436e86db0aae154c1a0833d03d60ef456a86fb94422f2210dc21b01f916761a4800f075a0db2277c15d055e12b408990c50ccd0dbe2bf83be86cb1b8436f857f0b5907ee2fc856c82670d2436f86dd06820cf480385fd03f615842c3857f0c52078c004843f0aae15341b7813310060d94206436f8a9a0cdc1a1814501aa1b7c36d87030efa35fa0fdc54d066e0d0c0a2860501aa1b7c36e86db0da224844bd80fd087a04cc3818ca71a4228bc51889f706de07ec277823912821ac441986fb100217c42c7858d13de167450e497b8aae153420685750ad92486490856c8e671ccc5158a1502562792399c73314ca048c5ca492186820cdc2bb82148f930d2421383de8f730d64206477d945e163c4f74739875a0182399c127024229da21fc341066e08521b7c07900f627da06bc0d50dbe1b6c5e3897f14422b4a06ac6e10db615341a1833701ae03540a38a2c843704cc65340ff86820cdc88740fb859a136206ac21b01aa1bec06b86e10db624842ab854d081a03ec54f80ff087e30741ac8bc281f71b6c37080d7066e0d0407d821515ee155c10d8921068601dc4bd8a9f01d1086e07d80d70dc21b6c1a0833701fa085457b813300fa329a07dc0fb0db61b844908a9f01aa1bec07d821b0aa615341b7860509050dbe06a86fb01fa20cc36e86db0dc2311417084f312421b442a685450d5a1ac433d836f07d604d467c84d907b90dbe06b90071959086e07e800d10661b7436d86e1188a0b8427986df18861b4460e8607094a1ac410d87c90e6613cc0ad8b1907e211e210dc6e10db62484076821a855315e41b7421b952e272207dc6e10db6035437d80ff183a1ccc15480fb0db61b841a1833d0aa604744e480eb16ba155c1a080d701d225ec5e1821b087e05e403b8af685531b6c370855706820d0c06b80e912f61b7462284f302b6153458c8079100610341ac8bc30db61b842ab83410686035c074897b0aa60cf408e8c610062272207fc6db0dc2155c1a0834301ae03a44bd87c90e661b7462284f302b61b7c621854d0c0e12941548b1908f201e41a680fe85531b8436d855306860cf407682a8887f1b6c370855706820d0c06b80e912f6154c19e8c5900620aa608e89c881f71b6c370855706820d0c06b80e912f6035437d87b50dba3114279854d0a8a03ec1a6835901fa01e421f83f3207a0f0465a84db187103fe206880281f7154c2a690070911035636e86db0dc23114170815b01ae1b7c62186d10aae154c2a6834306821c9440c80d516ba03ec4e484ad055e0454089802d01da03a460e897b005e00c45678bc3055205b40bc8af700ee1ce41df80ff09111ce611b834d06b203f421f87b885531b441a0833d066e09e40f580ff8c0a162c33340fb8db61b7c3708c4301f60ab407f8ace81f71b6c37080d516ba03ec61686db0dc21b4440c86df1886127c2a98343067a0cdc08e90ef001a43fc13c86050ccd03fe1a1833d0aa6047486b86db0dc2248439c40fb8db61b843be86dd188a0b840ad86df18861b4407d810101fe29e402182a305fe0c9436d86e101ae1b7c621855306860cf408e82a9220625ec02a91070b6a442e67d81351945440e37086db124208ec5678739809e0022154c6e10db6015c02d897b04762b3a06ac77d0e721c9436e86db0dc23114170815b01ae1b7c62186d10aae0d0c1a082a921e627248818531093e30b407d810114f2010c17f832502a20294072897b01aa1b8436d831f01a6054407d8a7881ab1b6c37086df1886440c2548bc3093e30b4298872521e62724154877d0e721b7462282e102b6035c36880fb020229e402182ff064a054411d80d5159e016c62c510780aa015c55451038db61b7c3708c4305521b7462286090da22064333872521e627242a98343067a047487790ff80a2013c55450efa1ae43ba879c2a902b612b40758112a1e3057427980eb163143868708d0498a31b7c36d8585052a18043294757900e1d5a5bac15d16e91bfe40e872681af035c36d86e112420024009801121e2272436e8c450dbe310c2a9854d067a0cdc37f85fd200e1b7c36e85530a9a0d0419e800b002631440f5856f20eb12043144c518026002c87886e10dbe155c2a9821b219e0eec2bf856f0b59302e83a8d68967b1dfc19247179a7a348c0da8c7e8dff122413c8c1d18a22d7237ec5710b55035e06b80210aae0d0c1a0801b01cd035e00d86db0dc225ec87889c90052035c5e180310042317463886e10db6155c2a28431083e302a06bc0210052154c2ab83bb21e6430c06b86db0dc225ec36f8c4321e22724256815d00ea1b7462286d1181610e459e80b10462333c06c841d082a1c5c66986ff07fe1f4c07e84ef0a7910e61a0832f033f067c11440d78db61b844bd800521e227240ae8075159e00bc11d801b043643fc37e871501ba035c21c80a51816196487950ff805e1b6c36f86e118860abc256815d21fd43f60ae811701ba43ee393881d0e2930e62678c38a1e71b6c370855706820d0c073897b0aa6151421c8443087e302c5e180fd085a0ffc1dd50f1a1ae43a4877c6e10db62484004476f907e1dba874c55306860cf4005811ca18b208485ec7d70e5542ae1cb848f1ab941d663f83991ab528862c88a20a033359420a8d7096330b8409e4a058552))) (q (q (ReplayFast.packedGroup 6 0x308207fcd8d1a42099c67f40b78862304202ac489184101062a2832f0082007400f85570682011e218822900a9010601480d50dba1b6c36f8c4700822f242c685570a8a02dc66b8d65008e35c42168417182102de2ab834100821b8436f8545065e16d4218819f00ab1b7436d8c1106460352023c6db0dba155c1a0834301ce260406a86df188e01045e4858d000a249466b8c7b0e061ba4068857906da0ffc651404180821b6c36e8047182101463eb8718808f1b7436d80d506820cbc2ef8b43004e08a201fc6dd0db61b7c62380d50da2181402a858b008e435c4e5815d055e12b4333881b103a1c540288075016e00fc4c0823f088a0374018802f17922b540208c1108720c8a020c5570a8a0e04218403f8dc21b7c1a185570682039c020803f0b6902de02880750dba1b6c36f8c470c0a011c86b89cb055e01542c586d1095a199c40d881d0e2a057406a80a501b202dc4c040d9847e111406c40518dba1b6c36f8c470c0a011c86b89cb055e01542c586d1095a199c40d881d0e2a057406a83430aa6153419e8337028e28c40288981047e111407f83f3014a009401180d901b601dc03c8031005e2be45f78bc915aa431c85b862c87e7035436d86dd008e155c2a28341065e00a40138431045223c2191c5df168504560ae811481ff006c02340518686155c1a080e900320392023c05501fe01441db80470dba1b6c36f85530a9a0c8c4e58ad70ace41d2191c6dd0db61b7c62384ad055e03fc016815d0c0a01542c589c880a31b7402886db124a0c8c54b89ca8647015407f86df0dba2dac36d8bc9005a181462380d50da2154c2a682af0f460d34240405181fe00b402a858b0c0a1b7436d86df188e249406a86e10da20d0c2a68337001e002c3ae81471462056c0288bc90b6a1104254804f0096272c4c082af047e199c40d881d0e2a037403b8b6315f1014636e86db066e15341a1800b028e28c40ad800d005a01542c586050dbe311c06a86d10682014402689cb13020abc256823f088a199c40d881d0e2a037403b821515f103fe02386dd0dbe154c2a680ff0bfa41d20a1c6db0dba272c1a185530a9a0cdc0a18a15146103fe36e86db0dbe311c1a1833d0aa604744e584ad055e181402a858b0da2199c41087d70e56057408a8323103620743e88819106a1ed42ab854d06820cdc1a684ef06b22fbc1f9814701d228c44c090f3005e01e45af8ad501fe086a1f9c0d5087a1b7436d86d1068615342a2833700ea050c51884f107e513be36e86db0da2181402a858b06860cf42a9811d13961b7c62384ef0a9a0cdc4908c2086471b7c19e8055008e1b841a085b50b5616045f081e080ab0d0c2a6833702861b7436d86df188e03541a185570682015486b89cb064625ec3d08bc901d242544c0866197da2b52191c6dd0db61b7c623805521ae272c1578a310c0a0354368802d003e19845e4858d0f460d3419146618aae154c33083b88f431b6c36e805521ae272c0028a310686155c2a983410f4225ec5e483bd13ca0094073809a92f71b6c36e90d713961e841a686df188e0abc30280d50da20d0c2ab83410f4600c45b989808f431b7436d83430aae154c1a083bf138a2f244c086e9004a039a02ac6db0dba1b7c62380d50aae154c02a897b077e1e824bdc0550db61b7451886df188e03542ab85530a9a00b44bd82af095a27dc2c6858f17922b541dc80590266260403a823f088a43f450ac0ed090230824fbc055064527be1f8840d17dd25ee02a86dd0db61b7c62380d5139625ec02d8ad50b1e0c8a4bdc6db0dba015436f8c4701aa1e865e4858d06471b7436d85530a9a12044198c2080ab1b6c36e897b16be28c40ad86050dbe311c06a86d1069a27bc5e484410b1a12a467d89f7005a1e8c1d28323055a0abc3d08ad51396207402a8715130204d406e49f781aa1b7436d86df188e16341a185570aa615342a28341067a047463d89cb006a00c456a898103d63f84074817f01420ffc6b884d7099630fa4f7c34d0db61b744bd8b5f1462056c30286df188e035436883430aae154c2a68545067a198408e83bd139604cc15784ad00ea004c4f28bef014210f42788fe115aa163c3338819103620d440e87b50fa20fce1f9853d0782131c26b8c3e93cb011c36f86dd0db615342a2835907fe308431480ed0bf6342c67c84d5099230fa330c6dd0db61b7c623866112ff0ab41578ad500b6272a330c3ad005a181436e86db0dbe311c06a86d10cc2272c25689e50b1e2b5402c8981047e11144f7866313ee2fbc1ac8c2101da25fc67a49f782b601e488249ef81aa111411f86dd0db61b7c62384ad02b6206c410881d0fae1c5439580dd022e01e40768bef06b230824f2c6dd0db61b7c6238661139612b4016815b0c0a2726368866710421f5c39581148cc30eb4016815b008e181436e86db0dbe311c06a86d100ae016c4c08ad5047e11142c78d6512fe361433085f9103618a440e83590e2a2fbc03c80dc92ff1b7436d85530a8a18d4247849b18651e8e220858d09521e8a4bdc0470dbe1b7413285fd0c55011e2b785750dba1b6c36f8c4701aa155c2a9854d09023084419858d0b1e2f2456a83b9077e016c02c802d13962604023823f01aa111436e86db0dbe311c15784a50686153419b813300ea43f4490c0ed028628c2419ccfb08e6) (ReplayFast.packedGroup 6 0x2a5a023c05706c200fc36e86db0686154c2a6833709120754023404186c200fc36e86db0dbe311c1a185570aa615341a0833703aa03a44c0815f2202272c15784ad0082207439381130912011e0a38046828708540f740418db61b742ab834106860754074898106c203540af8041014a1c540a180d883ab1b7436d836506c2002c00881d480af1b7436d803f0aa60d842a6848900ae30821b0c3f3007e1b7436d86df188e0d0c2ab85530a9a0d0419e8337001e004c00a814701d209e408e8a3113022d7c4e580eb1a0a3184305803118420d845e443f38dba1b6c1b2c925001200840204323a0b2066205bc40906d5016e11281f6808f30840768a3080831b7436d86df188e03541a0833d008e010402d80b70436335c2c6858f17922b541d681ea84371b8436f857f033f0eac37e40b7807e016c66d8041033d016e0208047016e016c1d883ab03ab00fc36e86db0686154c2a6833d066e09e408e819f09122d7c4e5821b1a09016e05b8041008e00fc36e86db0dbe311c06a85530a9a0d0419e833704f20c8c5af858f15aa07ac0f183ad00b6075424489cb043703bc61040b780821b7436d86df188e03545e4858d016e086c191c03f1b06347436e86db067a0cdc374421b81aa1b7436d8bc908821b7c62384a9008e0dcc2c683a30f4a1f5c4108041007e1b84368833d066e15fc2d5857104f2067c5028b5e816f1b7436d8bc90686155c1a0802d01ce260406880b6828701d436e86db0aae153486a840d146201e45f74055855a0722020c16d008e00fc36e86db0dbe311c49280d50686155c2a9854d068201044c080e7001a01545e4858d14a2086c24182a880ab00fc36e86db0dbe311c06a83ad0762016410d8ad50b1e360a020c047007e1b7436d86df188e03541a185530a9a0cdc02a8143028e28c402083ad0762122410d8c211b06341465680f10b1e01dc5af8ad502f22be2020c6dd0db60cdc2a6834300aa00340a181471462035406780410dbe311c5e480610b1a077c8854143805a0354222823f02be011c1b986dd0db61b7c623807501ba1c6c3c387a702862f242c684a90745050e023803f0dba1b6c36f8c4701aa154c2a683ad0762122461080570436360c2c78ad500b6050a10dc6dd0db600fc2a9854d0912308423a80579a0a11c46784055808e00fc36e86db0686154c2a6833d023a272c02a8075002202dc5e4805718c234140178ad504360eac2448cf108e2308210dc03f0dba1b6c36f8c4706820cf48708c5103d1015e36e86db00ea02dc5e48343067a154c08e89cb019e011c01f86df188e03542a69063146203b461084890756015c33040b78db61b741a1833d0aa604744e5803f0dbe311c06a8031087a31fc1f98c6080ab1b6c36e8343067a154c08e89cb02da011c01f80d50a9a0cdc0a380b7146203b40758c2116be12242bc805500ee01e457c8bef02f20d6456a83650df501561a686dd0db61b7c62380d5067a0cbc62c843d005e2f2456a83591922086a023c03f0dba1b6c1a185570aa615341a0833d066e011c073898100aa04740a389cb146202dc0768483184102de6468c6101a232e2051c3ff0135015636e86db20c628c403a855706820d0c02380e713021b7c62380d50aa60cf408e89cb01460c8c1a6843d179202dc0178ad500ae015205bc04718ba02dc638443d895a111411f815f0b1a00c406e83a508731c6c3c387a686471b6c36e8343067a154c08e89cb007e155c2a683bb09122f24610803101da3182051c03f0dba1b6c2ab8553002600441dd819f18162f2202accb9016e33d2023c6dd0db61b7c62380d5005a01542c6858f17922b54277805b00b2272c4c0815d055e12b422280472209015e01f86dd0db60cf419b8a3101da03ac6108b5f06b209e40bc80a2808f1b6c36e80d50dbe311c02a858f15aa015c0e7804680af01d406a86db0dba1b7c62380550b1a2f242c78ad500b6272c2c58341067a078c02b81d5807e1b7436d86df188e31448704057807e1b7436d83430a9a0cf419b814704f228c40758b5e80ab1b7436d86df188e0c8c4bf832309de10e41db843d0db61b7402a898102be00b402b87d70e32036c06e853510121e1c3ad8805100e207c36f8c470da2075456a805b03be272c256819f0ccd14d603a80d50dba1b6c36885570a9a17c405b89ef1a9107560e38193008d015e36d86dd064610e4277802d0dbe311c3ac80470326075456a82ad038d01561918439076e13bc016803f0dba1b6c36f8c470686155c1a080e500b2015c03a8ad513960ab40ae84ad00aa1c0c61087a115f2023451880ed0a6a045c16c872b16be1f5c5b2875902da07223d0c6db0dba2fbc01f80d50b9636346aa83f319fd1c0e01f85378aa6153424440558dba1b6c36f8c47095a01d401f85530a9a02440478af914620b7402a853581da13b45ba443d805a00fc36e86db0dbe311c06a83430aae154c2a683410a6e14d4222843d13022fbc072805900ae0244047807515aa272c57c8a31055a0b745ba80ed00a91ba667d827904ce2d7a277c0d50dba1b6c11e823f15aa01644c04323864610e666b8d65016f1b7436d85570a8a107c05b43f3807e1b7436d85530a9a0d3423b805486471b7c37085b503aa011e2ab854506820cbc023419f807e1b7436d86df188e154c2a6833d066e09e42448b5f0c16)) (q (ReplayFast.packedGroup 6 0x15a436f86dd0b7a133421f8cdf1b0a3504468816b172e1f846cc87a1058a1a045ba8ac70b1e30ea3f0c16b0ace401c3f047a18c9e364221fc6bd028a133421f86db0aae15142178cd30f42301221fc6bd0b7a15fc2b486db004a23440048b97159234dc5b78b5904a607d40c28d1d036a31ec005843e96b31b6c48b803f0ace158436f86dd0c562d648198d8296df1af42de856704c6010c1628b7b14ed2a5637086df16e22dbc2c78a94972f1b7c36d80d5187a163c5644b958dc21b7c31e8639184630d456283830b222eea5c5c65f1b392e162a6854509a92dee36f86db0d7a18ec61e47e18fc234925bac6e10dba035461b8681171d2bfe2658d7c828b159c36e86db2042051257bc5b720212b5e2618464828b051456b479995421e62560c607156d249600a818c8c9f16f435190430d2241c43ef4145828a15f42b4854d0a8a13643278d6f1aca13344688925157e28c62f58d668c9f15142a684d9028a15f42b486df0db623445188d450c9e122c5ba464f82d615f46c489250ad22b04327802100122bdc6be907d07ba103c7f4806b196a025457f81f29583279436f86db0caa29e413d85dd0bb62dca518c57d124a15a4468856716f6122c327825f004200245188aff158240644f285db17152bfe2b480210686154c19e907d07ba030c54f811d02052b062ab854508562b0469b8aff1ae12b062de86e1158234e45c1c4cd0bd62ffa518c56903e606145c1907d07ba025420786df170a2e345188a51145d2e1669b8b8519452e364f285dd1717133455f4b8582d601ac7f44b838aae15141a08337085603245bfc08904292dee36f86db16eb0a5c32a4b73a0b63f3a033c6e10db6019a5b5c6dd0db62fec5fe867f17e92d9e36e86db176e2ebc33f8bb49663415c7e749818dba1b6c4c08687171a19fc5c54aa995520dea550c8110fed16262658bf4828b16242a286db0686153419b84d9154235bc6b586bd099a00845988145193e28ac09a8cf4954316242a2854d09b2154c24d8b1d15422ad636d8ab496c7209c39e8172954316f40108d4102d62cc45504af98dc21b6c57c8d78963b15142a684d91a8a36840b5848f16be2c7483e4b5f96be43446be4b5f9b4235f4265905096bb1af43494b438b8e03f259bc5bd1fd52cc62b4800906820cf480d800b0022078480b4af7a1a22bda58ec40f06f61e5c586cd9510561f748214b0b872a06c42da4b098b8201cc26783d495ff05ac57bc0731fd12b5e2ab854506820cbc6718cc7199e2b5c2be82290862335c0fb8aff09862bdc16285bd0afa335c0b586e10dbe1b6c32a827b0abe1f743ef882b10221e5c3a4882d0336066434987a50bba0ddc580c593180d2bfe2b486e10db60f7c6698af9882a133c7ec8b1e95ef122c0fb82c50b7a05ac37086df0986157c3ee87df105620443cb8749105a0dec1bc86930f4a176c59c8593032d260636e86db13022e2256bcce319be333c663816b0ad21b6c2ab854506820cbc114843103ee16f435e82c515ae0f7c669841515bb133c6024ad789862b563498fdd10592b3e2de8ac182d63f8a55fc6e10dbe2ee461a8593158528be37086df145d2af60b590ca956b1af424784cd184d2aa63cc85bd0d7a20443fb85e6954332c40358ff6951f05ac50a4a8d8ad2130c26483df19a52a266078b230bba301a4e2c6e10db6271458e4a8796ce18e45fc4a1d93ca28742ee8a798dc229e2532c5690012159c2b086df0dba154c2a68341067a0cdc12f81a702fe2992542c29302151a264f286e10dbe25ec3408689172e164c5bd497b8dc21b7c36e897a94f32af46148bb093cb1b7c36d80d5155227942c88bc694ef1a4c839846494cb42bc00784810c5209e250ec6e10dbe2872528c58f0b222c32518c6dd0db62a3c546867f150d28be59c8a890b262c2a516c6df0db60354618858f158128765988a850b1e2cba50ad02f08c92816812819893ef003481a49ef95662ad42c68aa093cb1b7c36d8aa915a5272e35e85e68dfb1b7c36d86fc93931b8436f8b231642163458449c597fa17745fb46fd8dfa271431c863715fd271636d86df0dfa010c31d8b328feb20ac3fa49b58b1a2afa4c0cc250d02309a3f2c7e50abd25fe8038d1a92f731045668593178124962b485570aa60ee41de89218032414a343c68d0d0e00fa478c809180a1a04601481b882a359a40cc5690ac2004c1b648098dba1b6c5c08b850cfe2e0a402c6dd01fa2dfc33f8b7c8f4f32d41f58d948f4b17842ef80d48f4705ac83347a18db60d041978ce3082a133c66785870b0608a466f86bd0eb703542ef8b368e572f8c5ef85c915bd1c9e07e86e10dba2f342ed8add0b922f42033cb09174e17745d1406580ce0014032462382b603b415581168c2f185c311856c8e370bbc0a3471984960392381c5210d9d1bf6580900b16611bee22d825101cd0bce17986b68dd311244da4661801605022f8c45109ee156a22cc45901c914d636e82bd0c3a19d20a3c163028d13be085810700360aec08e444185c21aba21ec00f0ae231221f9c53f0a8610221b2c4b10a4a112c2ad4361804203120eac159086602cc02bc53d17d20542023c15f00f213c409e4041855e12b429e8bd9022500fe19b833d0a9a154c1a186db0dba249401f83610082011c4e5848903aa015c6108147146203c45af8279001a) (ReplayFast.packedGroup 6 0x20bc33d86888dfb1a0c2b186df0db6019c41786fc90131e9486546fd83261a0c2b2854d0cf6151426d84cd0dfa2a3480c84151af2334c35e88d1172d1bf62a985450936155c215867b0dba1b6c54a8c0518062a9c33e86e10dbe1b6c6028c0117fe163c2ee87a28d0f202434386fc8d071a0c478c0670dbe1b6c4da48df8d46360a37ec6dd0db623c2344cd6b1aca35bc51886bd01a91a0e2ab85530d060d1c1dc903d0a9a15141a584d50db61a246b58d6f0d7a133448c46898a9a15141a584d50aae10ac2a9849b16be133446f88f706ea241a341c0670ada1b7c36d854d0a8a40f42fe84d9143a1bf40fa8193065e0d0437e903d03ee08a410b85450a9a13642a9849b11e60f7c20780c101861a0c563906116e51a0e0c986fd207a07dc1978341045215142a684d911e60f7c06180c1081e085c2a9849b0d0626045538a870216234413d87a30d12164459848f38a8a153426c855309362d7c266898116ea2a9c2f588f28dfb019c2b686df0db615342a2903d0bfa136437e8a1d9ad635946b78d690d7a197c2668c3c8dfb15142a6903d09b2019c2b682590aa6126c2ab8a1d0dfa0f7c0f984310182030c08546fd943a40f4033856d04ae09642fe82c5032605ac1a0832f16be1bf42668217045223440c585bd0abe1f743ef882b10221d2441681970d2240047fe86a311e6206c5674a1d8a8a153481e84d900ce15b412c81930aae07b450e882b0f2e1bf41ef840f21860ddc1bd88d1072a2a9c5638b8d145d28762a2854d207a13642a9849b0326155c3ee86fd07be430c4688b371b122b1c5438a1c8dfb15142a684d90aa6126c2ab842b16be2be437e87a514a12ba600d90e2956b0d741dd4a9f86f60ddc855839d158a320a543c34b0aae154c1dc83bd0d1640d2540cfe706ed29fe1a0833d0b662a7c0f049ef82d21cf24dac601105f0a5c32945b380ce1b8436f85570aa616cc2d68571153e0eea409c5570aa60d6c1dc40438dbe1b6c40990090085204e31b863d16d11d3e1a185570682039c00580e48ad3007482943898dc227bc1c485930b1e2e8a1c4c6e10dbe301c2c88ba48707155c2a6837f841a10320d2c7fb102505de0b48176828b1fec417406780ce06942bf85871369019e0338145014a06942c3832f068208a42c1857f0a9a151481d84d920fa0dfc10c8a81083635c46be8d790d7a13345cb437f9a6e35046998d4509921af45cb4067828a02940d28587065e0d0411481f30afe0d0c2ab833d06fe0e2403381e303d208340bd80e5150d019e0a280a5034a161c19783410452019c24585830afe0e0c0b58219145e361437e827b033640ec3a78d890ef216f43f243839a6e35044f286bd20f63512033c145014a06942c3832f068208a42bf8569067a07cc03381e303d205ec54b406780ce103c0a280a5034a161c1978341045215fc2b48a7f07061e9420d8a2f1ae20f7c81d8b9894ff019c0a280a5034a161c197834104521b8436d87a514fd019e0d28587068215fc2b4833d00ce078c0f4800d152f007c0044a8780be15a454b4067828a02940d28587065e0d0411485830afe1b6c54389c50706019c69b8d8504322c9c4e4c6bd21bd019e03386e10dbe27244f24a87828a02942c3832f068208a42c1857f0db60dfc1c287e11a6e361410c8b330d7a40ec6c449c993de2ba44e44a79950e2ff20d2ca790ace2ad40fb81a504c52ad681d85530a8a29e42c2849b0aae051405284310b021b842a684d920fa2a345288afd03da2ad45538ac7170623ca55aca95156a365257ec5530a8a126c36e86db138a2c9c5928b1f0cfe2b1a528c5450a9a13642a9849b0dc21b6c10b89c514a22b1a517c6df145d2ba62ee8b0093df1b8436f89ee958f35bc2478da093ef27dc6a04ac5801e40d255ac6e10dba2fdc5fd85c915d12a9e6b2848f1b092a2e33f8d9c94ff2cbc2ed8b3294f30514052832f068229e411485450aae10c42be854d2076136483e8a8d136a29fc540c5450a9a136437086df16422c8c58f8a81099a163c6c44a7f8a8a153426c8557014a10c437086db043234c46a2841f14a313347ec4a2f945e2944545858d14fd29e653c8d6b028a02942ab854d0a8a0d04197903b1b4210c411484d920fa2be2552cac50b1a2a9a54ac54d0a8a13645b549f7891e34c24dac56906820cf40f189f703d11f8636f89b50fc12a3620d841f1ac529e60a280a506820cbc11481f720f62a3412985450a9a13642ab8145014a10c483e85670dba158436f862b14f234c46b18d690432106c57e4a798a8a153426c855309362ad458e49b58dbe29e461489b4951b15142a6907b09b2154c24d81450dfa08646988ab51a8929966b2868f1b1105162b386dd0db640840a247e194f22ecc2c78aa48f430254206473d82ee1bc62af90d90e7910fe0b48bd2828b15342a284d9028a16142c385530a8a126c36d8557087e338c667843119be2a3435e848f184d10fe0a2822500460a4c53241458ace1b7436d9021173205142c1857f0dbe1b6c21f907d06fe109c6718cd719be1af426680d5187a16345de443f828a160c2bf85690ace1b7c1a0833d066e0cbc21f8ce31a8a36246d08d7d004a23440b585bf099600245cb8b95152a1e8412981f5030a349c0db8ac50de22e2a3d0c5670ac21b7c36e862b1b3a197c5ab9033187510fe0a285830afe)))) (q (q (q (ReplayFast.packedGroup 6 0x5ca56ac00f0fbd2b1e2bf8ac6959f1cec1924ac787560e4255ac3e108ce0dc2558c4b30ce92a9e1a385710ad92a7e1ca846721592a5606f8060951b197c3084a879232157a542d04d08c129fe2388356906b15e441a4a79882e3fa2532c3e708e60d5a528c1c102e528c6245840f072528b6265838f0722103c2458a1d87aa42043fd49f78f8a1d0a415c40f071d1c3e239882a81070344375870f0105272e238846083ab0c0c0ea49a18af20dc24cbc579002a0dc24c0c3e706ad24663e2846091ef40bc3fd4835802a0642415c461206e0d5a413c5fb20d920761d6801f00bd20461f383529017180c131480784ca05da3fdc4cb08c91fc632084650d76130c34f40b7868e02da020c15d00811fa636a90f68fcf056c83c42058daa08121a7c347069d1f8e4cb89a08c47129c3114739801e1ce2220c6d508811f5e0ad8b188f970ae484247798dbe4232333c6d70ccd199636b8664827b056c09e46c78da61b1a331c6d70cc505ce0b4817282eb05a40ba417182d205c206ec15f01b9045e0ae81168227057408946ad8daa1ab2358c6d50d611abe36a86ae8e771f5c39d40038ef2000a391c7790e451c463bc87108e171de438544478f96111a398c7cb0e611c863e587208e131f2c38447b7900e1eda3b3c8070ecd1d7e403875e8ee720743b947b5906a1ed238fc7fb0e3d1f6640887f08e1f204438747d390561fa2383c82b0e0d1f46413880a8f9f209c3f3455f8fc6157a29ec7d90a791f363e9853c8f771f4429e47838f9e14f23c0c7cd0a79111e3dd8446864b1e0c19246f78f020c92001c6f700051c6e1a3901a81b7057c06d419982d606620cac16b0329065e0b5819682a305640a8466182c61982049c0930e351ba628f86e88e071b6c38142f38dba0bca38cc1670e3111660b384588147004c05142a9802a0aa206cc15f01b1234636c90f8907f05a4864482f80ce2d3a416c34721691fde15c90c68fc3004483747df868e423a074c16701d1038e0b380e281cf059c073436d868e0db2072c16701c905060b18140827f058c09f43db86960f6a2fac6e10be917ce37085f286d70d1c1b54371868e0dc21b4c34706d10e461a48390871b0d241c6438f86920e3a08ec16502390f661a583d887bb0d2c1ee46b98dba1ae233cc6df0cf11b3e36d86ce8cef1b7c33b46758dbe19d2339c6df0ce505560b081548d9b1b6c36646cb8db61b2a364c6db0d911ade36e86b68d6b1b7435a46b38dba1aca37dc1670df510f61a3843c8fbb0bbc84e47db838e1dfe192877f0eab20743aa4785864a14f485187848f63157c5b187da8ef71dec1924787864a1e1c3c2476381be02723adc16b203d1a2624789808d0f157c7ea87f68b6716f44e543df907e1d8a1a1c6bd1af9010e81e88f10aae15342a2804306860d2c47b83de8687010c1a18d6f1ad61af436d85570a9a15142158d6309aa27dc2648ccf180a08943ad40438aae15342a28043069616cc1efc43107bd16ce3448043868634c40b58d6f1ad61af42a98545093616f436d85570a9a10ac6b184d50992309c48c8c0516f61e9402181b1204d010e02180670dc21b7c2d685b30ae203f46b383e71a910d0e47883428b13122c50a434386861a1c2a28557086215342c4874986960f7a343c06711a21a1c344c34b0086019c37086df0a9a151426c83dd004216cc00486890b5615cc53f46898aae154c5748ab48d0f019c46885898b1215342a284d50aae10ac2a9849b105e1f842de816b0abe1f7441587490d121a1c26687a5082a3f3c5bd8d788d131f7c408882d0fc61f2c3d885bd058a133434986bd1fa235e20cdc2c503f207d2021c043033634c481e8c510d1127de6b786db0a9a15146b184d5151a2b724e2c6e10dba05a468990071a7a34e435189b58bd62472021c8f100852606264904e8f13107c828404383361e2481e8d450aae151447b843119c6107c2a9854509361b8436f8da11b122b1c0218bf9138a2fdc2c7819d156116262ab8545085635f486885450a9a135c2a9849b1afa2b1c2c4404380861b7c36d8a78920f009c54248f780ce23461498808905f15342a2867b09aa154c24d89f71a6610545b5478986861e22409c095001120261128023035d0d0e2a985450936019c1a18027052606bc085822521811f862a685450cf6135436d8b6b082a35e426686bd184d1e262a985450936066c1a0833d1a6e35044fb86bd0f1228b432f81e3200e34f23cbc34b0ad91e2633d86df0dba1b6c2a68545185e30c433f84d918451bf611280230ada1a0e12c81ae83371bf40cd903d1add066e3c4806702d61a0c37e903d0dbe158c36d865304f619442458b0d03351e2637e903d0aa6151424d8ac70f122d7a1efc4d907bd1e2637e8683207a36242b281930aae15342a284d920fa0f74218881311a21f8237ec6df0d06158c03386db0dfa20ba0cdc16b0f2e1d241bd87a503351bf636f86830ac6019c36d86fd0ca61944245827b02d616f43c4880906f51e262de816b0f1123ce2de86bd15a91bf62a9854509361bf433d86830aca064c2ab854d09b241f41ee840f08620f8440988f711e60084468800913ca0d9c35e90ab1aba2a7c884835291e70dec5b3879f0df223ca47bca651b0923ce0c9816b06820cf461487e1032e078c10b817d03e51bf636f86830ac6019c36d86fd105f) (ReplayFast.packedGroup 6 0x1b7c36e88df0aea15dc6a88d1d02d2434c8078ff902ee0d5c53fc26508ce18b24dac9b51b3215dc692816918e126d62db86a30baa1fcc87589b50ae229fc6ae49b58dc21b746c289b518e1237e06a803f0bd6237a638c5b721a62fbc3f78d850baa15bc3518d9887071b6c36e85631fc61a5c2f383dd18e215e47f283831fba3682638cfe30db61b742b1869718e234a27eecfe3008641f42138341065e3f740f94c7182d23f8c1ee83e120fa103c36d86dd0ac61a5c2f385b721a63f6c7fc8aa118e207e40ff81f3196a085c1ff90b11ac236241ab856f08e23672638c1690b6e2fbc6c485710ade35846388d9c9fcb1b8436f85530a9a15e42bb85731ac211fc6ce8d8908e217ac32f8c189fc715342a2903d09b120be1ca90dd1ac1179e7f085630db615342a2867b0b7a1364266804320fa20bc2078d910d7a245c4799065058a1fd40fb82170bcd3f8681e8d949fbb31441144a778d7a29da7ecd00f02ed3f567fc83569fa308540fa4d6987fe0f6a470c40d07b9237637086dd11ca23842e388dc96af119c61f48f78fa6419245dc6e10dba2e6c2e48b9e8f5f010c3d5c39500ce1eac2078029071d1eae1ca88bb207a23dc5ab80671ad21eac7e987af0722007c0158c8716c635123d7c8bb207a0e545ab8d690f5e40b46be848b0ff535a66ca8d7d0b7635a247bcd951afa16ec033827b00520e442458fd11a8a05ac47b4b579afa36541f08b8516ae1e9a7e8c06717ee2c041c74d6b841a00440c64cf580ce33d26b4c07307a12bfe1f0859d170920ae41588bb207a2bfa683c2190f452c062ab8545044a10ba415c8bb00ce20ac6ca8b01008633d61a4856c960317ec2ff8d8d0cbe3642415c58d072a162c37086dd0b6e20ac4bd891d21a61fbc2e783e11a0e2c0253ec06706820cf467a482b8b6e164c2c683950b1620ac1f085cd14fa2c0645d8b8500860d245804b859afa0f9c6b04b0180ce2e141f3856d0bf617fc5808d5a970b019c2b685fb0bfe35dc580c65f155d20ae2c688bb072a2c0481e86e110561bb45c2890e9057019c00080710abe338c8018043004a20ac1e74cf5871e007c84d4b019176244681e8d7c91770e5437085570a9a151433d88bb01aa33d42dc8d690cfe2444580840309aa2f7a580cd6b1a921b844879011205a2c026b7c025071d35ae2ab854d215a0da40098408922335a445d80d50cfe19ec37086df12222e1461a49119ad233d42e683e11176035433f867b072a162c03386e10a9a15142c98a7d09b624442b686010d7a2aba53ec6e106da1a2c6838a7c9ad322ec6b2c6e10dba153433d854509aa133461b4cf591761b8436e8d7519ea35246b1c4c9186d352633d8b8499eb35d42e088bb01aa19ec03386e10dbe1b6c2a685450cfe1af46c884d5121e404481686010ca2333e2458464917733d41ca858d0bd6010c2e080670aae1514544842f004a0e442458c3102d622ec1128d3891771b7c36d88bb0bba248a544c067199e2a2259cc067081e333c59c4d31969e1752683c96506d933d62f58d7492cb0d0419e896499e3007c39c4cdf82d21ec2669c1b7032d333e630838e9997099c0ba4cc78de220fc67d4b299652356c5d5c47108ea33c25d4c6e10dbe2eac551858f175132e62a6854509ad2dce2078b72996309ec64fc26504bd324600f873498ff2a141bd4c7b881e0e4c2458ad795ae41f2638c1690abe43ac53f4c698f3a0dda630c341065e00940158228923324642eb4c5988e22a1a624c5bd1fed311e10c819696f701bc379445f8f8a43ac238845f16f60d5222fc47108bd311600f83909887181c61fd0db06a930ee0c28260987343d43c14a8996721b8436f86db151130ce37c8fce9863132450a4b3b8bb62cea617c16b1fb52cb62388d82965311c48724b1b8dc21b6c5968b290bb62c6a041c069010530b668586bd1a0d30a66c486bd1b09175e2eb855e984f00ac0f04c2589321952611c17318431cfc60ecfd3033130467f281989683097c7e98bae96731e9437086df0db62ce42ed8b40945f28bc3d28388981f0e5c86e4c0b981631ec0db8c68981706d40e08d36980b0d0419e81eb0016037c831809a98070adc33b4c018a020b9c0a34bfd89ea136a5fdc01506d92fe612385f497ef00ac0d74bf5862a05525f7c5eb17d32d3c2e94be19992332c2ad4bd98f8a11925e9c6ad21ea42ca5e4c57903f2064413283e10b9a26842338612978f14b40aa4b699b56398c0dd839d16d206625e1c2eb04820d125dec3e70e1d2ede2388612976b11c477b4bb387d60f9c72949819ff226025d8c24d0be92e962c08ba4975f09ec0cc4ba7891e0de25d2c1d103552e8e1cf881097331eb41e94b95857207a25c6c27704bd2e2e2618462970711845bdc39509160e4256ac3b715a92dd600580e48e071a7434c83130e052dc615b867496df0d4c876817296d70e5c1a94b6986f218ec2cd4b6789160de25b1c1bb03312d7e2b883ab06d92d661608674874b0e9431987cc96af004c1b64b4f8fde434a59bcff906a52cce1ca838e83a716040e94b31a08a0d4a0e9c1d3051606b2597c4530be92c9e22685f49647119c5434b2184ca18b258fd08108c52c762f58598963311d42304b0d8bf615bc2b64a1d89962872580c46708c51c46388879295fb003c1d690ac95f30e9c1c74ae98afe0eac1c74add836a)) (q (ReplayFast.packedGroup 6 0x1f642e846c58c0a1b7436f86e1188200fc3688c1b0c5a129413287010a7a208433186c513de07f43c34a89870615c41d68d71038231e240dc3830712346c2078043086e1b8436f881b0ae215d46b88d770bd628541af83ad18f228be0e08ac115952856033838f18c228ba40dc4370706155c2a68403103627962ed8b4290370e0c1c48d1b1a9e05a421b901d0dc21b7c40d89c59aee15ec2da839521ba173448cc1690fca434c3a28ff902ee18341aa481b87060e2468d8d4f0aae15342018169081e10dc80e86e10dbe15bc6b8881b0b9a2aac5f2859321b9206e1c18d4f0712346c021901d070615bc6b8816900ce1b7c36e87e521a627bc3a28ff904ca29443168c7908ce007c5998354886f10dc02146878d0e16ca21bcfe10712348440d8d91086e0e0c6ba86db0aa615342a2867b0d7a00fc26484d5172e35fc2b8856f08fe36343038c1691fb2c040d5481b82d20e0c6ba901d0ac6019c36f86db0ca2122c81f8c311b2918fe2388354886f0e246908169070635d480e856300ce1b7c36e86db086e15c46bf9011205a18fc40d8d910ca2122c23284c309921a5c6ca481ba07a206a31fc6df0db62b4c4f281c1075a31f221bc3891a4205a41c1901d00ce1b7c36d85570aa623f42b78d7f086e364480881a5207a365435e863f15a6279413d81b7077e34e400f81ac8b2300ac0d644378ade0e0c80e856300ce1b7c36d865109162c8c6bf8d55086e1b8436f86db1832307c55c85db0b222fcc7e58ba891fb0e246908d5502d21b8436f857b1b1a16d41ca8383203a434c7fc88fd06a90e262bc8577138a35546c6838911fb11dc67f43898af215dc2a9854d09120e2240dc6bd1b290e262bc8577138a15cc6bf83891036355436f86db183e23fc55c85d70b22228e8758354903736346aa856300ce1b7c36d85530a9a163c32f8d910ca2122c23f84711146246455d4389938a15dc6c683830af215cc6bf8d55203a158c03386e10dbe1b6c2a9854d0712197c6c88651091611fc23888fd150d0e264e285791aaa0e0c6ba901d0aae153484185771b1a15cc6bf85cf07d2329c00883890dc21b7c2a2891b21a61f3c2ca8395073e2a2463e842f003e2a521c4cd7f1aea155c2a9854508560ee440d8388938b0e0c2b985770af227146b885eb142a2a3e6bb8d4f0dc21b742a9854d08fe11c460d4a15870615e46a7901d0aae153484185771aee15cc6b885eb0b9e0fc465086e10dbe173454783830aee35dc2bc86e10c12181c29b8b51030e2bb22e7c6e10dbe173c5f28aab11d6181c2c98a14938b155c1c1854d210615cc2bc89c5165735441f380fd165627264e48d849657158c03386db0dbe194424585570706153484180fd0af215cc6a885770dc2154c23f8b2d17ae239c48c49c58af20e0c37086dd0a9a15142f589c507ce2c9481f8d6109aa358a592c3e70af215dc6ad83830d462bd681f8b84951f083457a49c58bd603542ab83830a9a420c2b985770af240742b180670dc21b7c36d86d10b9e2f9455588eb055a164c5cd89c518a62a3c5eb84a509d62c946cc86630ca220847e58bcd0a2e10443804b25855a1af43628bef05be08d45e94a8f9ab6119c50ad0db06a127162a9854d08fe179e37086df17ca181c5eb45cf8dc21b7c36e8be7155a163c5f5458986820cf400f8c2688bf118c3de902d1ff240442e283568707117c0fc83830bce16dc37086dd0b1217ac4e2891d1fb61f6483885cf07c207d41ee82c509861a424e2c3830bce16242f580d50d7a117c0fc85b700ce1a8c2e688df1b3215d42bb8d5d1a4a05a47ed90d300862a847fc835303e60e5410b8c61071e103c85848df8bd6035433f85b70dbe019c36d85630ca2122c6288a1502d627123f9c56300ce1b6c36f8651091631445478d3c8b130e0c22f85e70ac6019c36f86db0b1215c42b788df0b921a8c2e680d51ab61af46cc865109161fca46fc383007e1af42a685890ade154c2b8847f0ae6117c2f385b70dc21b7446f8d991aba349423881691836434c2e58fd491bf010c2f385b70ac6019c36d86df0ca609ec2c485730ade117c0fc88df1a4605a462887e517b2175461948df870619ec2a6854518a2237c3a448f1807e1b8436e8b3b1649237e22f81f90baa15342b785530ae211fc36e8341065e109c1148bab1655175610b81f28b130e0c2f385890c0a237c35e88f11b09162622f81f90706179c2db8d830aee34740b481f50b120b147ed9071099a1a422c4c5b70ac6019c36f86db0b92035435e867f1b0a1624328445f8706179c2ea8b0b1fba0e0c2f385d5007e1a8c585856300ce1b6c36f845f0ca2122c2b8856f1ab61fce3878d048bab2d3c1c186df00ce1b6c2b1845f0ca2122c2f385b718a23f8c3f985d30baa17ac35187538ea62f6669b856f1a791d4e0b587528fe72f643f94fe3899a0e0a5a7c3830cf615342a283e1136b13641ee475397b2175a22fc3830bce26d41f083dd136a2c2c35e85b700ce1b8436e85530a9a130c3a98d990d462d3c2b885731aba11fc692847102d2306c2eb85dd0086117c6308b2a969f16dc37086dd1b0a17ac2e8891d169d1d4e36f86dd0aa615342ba85771a4a27bc1328752961703542e3803e936b16dc37086df136a1af401f86a31fba15c42b785731ab6348c0b490d3201e3fe40b98b0b06a53f7606a85eb0b6e) (ReplayFast.packedGroup 6 0x1b442ab854500c20d3c5e88b17155a2fac477842f06fa030c156865117ba29ac31b849f0a2605641838d250cca205c411883d0f0e1b1c0fe8c70869f0e0c2ab854d06b6100a030c343007e0d7c2ee81bf00860e0c37086df0dba155c2a685450b6a0d3c6068beb15a22cfc5e2842f08060d9c63080bd00c228844be434f8dc21b7c2da834306be10dc2f5838907061b742ab854d07422e7c201836706c615d41a78bad16ca182c5a543a1886e0d7c2f583891a3a05a46278343007e17742f681bf00860dcc1c1901d0da212a41d086331fb640f43d68d89079e1afc26287cc87431b742ab854d0a8a0e841d1834d08062f4458b8aad085e02f4019897086bf0d0c0df804306e610dc1c483830ac6019c37086df0dba1b6c2ab854d1882302456682ad06be18d4328837d0b6a2f044bd84a91ae2199440f863307de2f9c201857507d90fbe21d83e707410d7e2ab83830dba1b841a181bf181200fc0218437071215341af857508062f9c55786bd15e90d7e37086dd07da2f9c1af86dd0dbe1b84620803f070615ec55785b50c6e0df4615435f8dba1b8456686df188200fc2b884eb06be0eb41be8c1b18560fbc31b8d250382320a275c571007e158c36e86db12f630a4275869687db0e0c37086dd0aae1534201835b06c615c44bd83ef18350d0e0df8043086e0e241c1856300ce1b8436f85570a9a14dc201834307da15ec2da83b10a2e03542f3862717ca2aac5e6837d07022f6c31b8d25190606d447e8d408c4f0e0c80e83e7155e345c35e81690b262e122f3c0670dc21b7c36d85530a9a19441be847f180e2f345f883e70c0e356a28bc3950aae0e0c2a684030ac6019c36f86dd0db6154c2e380fd0bba145c328837d08fe2c3c3938bcf179607b430386990e2e367228bc5c90b8e155c1c1854d080603f480e8627207a36746b089191a510fb62ab83830a9a14dc20184370ade0fb42f585c701fa272421b83ed0bd615bc2e385570706153429b840301fa18142b180670dbe1b7436d86511972122c34b8d890cfe31443a943ed8a2e1b6c36e85630d2e130c1a185570706153429b8403037e10dc1c4901d07da0f9c68b81690b271b6c36e85630d2e130c2f343ed8dc223ac1f6451781aa15bc1a185570706153429b8403037e010c21b8389203a1b8436f85931852145c313c383203a1af433f8d25155e05a41f6459381aa15bc2ab83830a9a100c370854509aa164c6a88d8907ce19fc5ef45938a9a0e0c2a284d50ac6019c36d86df0ca203542ab8403203a1b84313867f0a2f35845c28be51556145c2c983528c4f1b843138bfe868710dc1c18343207e35f43518d770ade237c6b8462786fa2afa1a1c437070635e4313856f1ae217ac06a903f0685189e1c183891a3614dc6a78169086e407437086df138914de21b83830aea14dc6bb86a3207e35f229bc53701aa15d40df83890c4e348c0b487170e7b367436d86dd0ac61a5c2618383203a179e2f38fda8e2f0e0c80e86bd0cfe1fcc6cc4627871210dc02181bf0ae215d429b90e70706407437085570a8a1a8c81e8d2902d23f6c55090b10c4e007c0158025181610bc5594627842e019c37086df0aa615340d58d45036e2b2c3038483156d179e3d683d580e60f5229bc5750ae206fc21b8389070640742b186dd0db617ac2e38d1d1ae2360c0b486a31b121a5c26183ed9ff60f3a0dfc043086e019c20781bf08360fb42b885370bce17ac4f28cd706b635ba2f3c53707da15d40df87a5081e010c21b838900ce189c012838f06b60d7c1d6873d09d6158c37086dd0db61a5c2f383c30f862cd411287170c0e304a2f3c0d50dc2179c5458bde8e7b1b8455583c309d62b0a313c53707da15d42b881bf0836103c02183890dc21b7c6608cd719b628541af83ad145e317229bc3ed037e1e94207804300ce1b8436e803f11e2176c630838f06b62f9c1e18c3709d70e0c65c43ef8dba1b7c3708c411b06182c5b28b5a87db0e0c37086dd0aae153420183ef01fa0fb42ed8be687df0fbc2ab854d037e106c2078043086e15942a9854506820cf419b832f07ce0fac5f08d511936009450a90cf00110fb621b85570706153420189e507120fbc0df841b0f4a103c021901d00ce1b841a0833d066e0cbc5558b1311d631841c7839509d60fb486e909287db155c1c1854d08061b842a98545036e145c1a983ed17c1145e47590da89d7155c1c1854d08061b8447590dd1aa10fbe2ab83830a9a100c0df8043086e0e2437086df0b1615bc2da83b1072a145c4f2855707061534201841b082210643d2840f203a1b841a0833d066e0cbc1f7909307ce23ac86e43ef8aae0e0c2a68403203a1b8429b83ef15562adc1f3862687df1b842ab85530a9a15142758bd716360f9c1f744eb8dc21b7c36884eb0c4e0f9c5f285e7055a129462989728d8b42843dd462782d2356c2f3860d0b9a1cf228bc41b0f4a103c37086dd0aae154c2a68545007e23c42ed8acd17ce0f9c68b83ef97c231b40da83ed844a34b20dfc7a5081e010c21b83890706019c37086dd189a346c40d803f11e2176c28b8c61159a0e3c1ca8a891a9e06fc6b8856f1aee0fb460d847719f10fb61c183891a36353c0b4901d16ad06fe37086dd0aae0e0c2a6840317ce0fb41f786df18820ab480e858b037e15ec36284670c4e0d545ad878d02de))) (q (q (ReplayFast.packedGroup 6 0x16dc37086df0dba155c2a9854d069a100c1c48d7706be0efc5df88dd18862f021afc3891aee0d7c68d85570a9a0d342018d75069e35c42f585b7019e014c0e785cf07e20e0a1c4c35f12fd0e0e6b58ca086bf0d3c6b880530f5e35d42db86df0dba05a41af8d770706157c875835306aa17342338b2113dd0e0e1af8d7702d235d41a78d710bd6014c3d785b7187e1b7436f805308ce18a42fd8d651af90d7e0b4834d1aea0d3c6b885eb00a61ebc2db86050abe434c87587cf06aa16543038a8e869f086c6a780cf0dca346c0b480530dc2019c36f85ab072a16b40d88d750b6e1b743f2855f0e8a43ac0b9817506a60d5413285cb0b9a119c3168c410c1635da1a1c293019f010c1a18025019e085c6998d7500a6019c37086df069e16ac1c78d71081e16dc1af90b0869f033c6ba85b70086085c699805300ce1b8436f8c2f0fb21e8c0d885ad1ae240042f581bb1ad631e465083ad001a353c0c683f10741033e0218d3302d635d402980670dc21b7c2db834f0b5a06c43f286f9175e0d0c36f86e100ce014c1a785ad036216ac1ca83b118f20094385803b0072043406780c906fa04221a7cd71070635e414b834e870735d42f580d50d7a24421afcaa1185d0d3e36f86db18490d0e699835f008600a42a6903d0a8a13546be83491aea1b741978155099a0d0c83183630d460d3c6bb436397260484514435fa07a35f46ba85b9058a13341a78d770d461a448388c2e869f010c1a4805300ce1e421a1cd750dc21b742ab854d14e229d42e385c914d228fc4098408816b1c4c05a41bf970a36520c1c38917c9060636e80fd17c61a04402417d8dc21b74395406186820cf419b832f07460fac64d83e70745014e0df834f00c2014c0c185530b42155c2bc83bf00b205f404e8383030210dc6504181870640f40df834f00c2014c0be81830aa616842ab8579077e016404e901d0a9a151426d81cf030215dc0d8834306be1b746bf8d831aa21a8c1f384cf17c50d7e370835f1b1a356c2f583e7099e2f7a1afc363074617ac1f3835e874735541f48ca686c703f41b185eb0bba0fba1a1cd9d0f4e36541f68d8880a706fc19e8061068216840f58053212a159400441fd8526040a0dfc06103620e0c1a18d750b6e06fc0fc817d19be346a0dfc0610706155c2a68341067a06fc20190830ae207f40f141bf80860e0c1a18d750b6e01840d880670746328421b8d1b03fe05cc80784390b1206fc1c74439870634cc0b590d2886f0e0c6ba85790aee15cc0c08d4f1aee35c41f883ed8bd60d8a1d1c04300c20e0c03385570a8a0d0419e81f318c20e3c2178b01017a0e8c04e801103c10e8e0058762868710dc1a185730ae20e0c80e80610362019c2ab854506820cf40218589071e10bc052849f03e6085c11280bd03c200b41d187a31a590e8e0f982170ade0e8c3d18d3c8747155c1c1854d0ae2100c1f381f3042e010c1b985730b161b7426285ed07120e8c3d18d1287470fb45728b9f12e207fc25480d908720e8a24fc383068615cc03080430b12019c1c78437203a15941a0833d03f213ac24f81e089d70cdc1a087350429127e2b983830ade06c4580849f19be348a24fc5730ae2127c19e833706820cbc66f9092893f155c1c1854d0ae2100c1f380fd098a177424f44c58aae0e0c2a68571080615cc2b7833d066e09e41b1449f87ce1b7c36e88b3162e2c548698607130110de1a185730706407403081b11a4205a421b81f90f6110de03083430ae6155c1c1901d0362019c2a280430b120e3c21781f3042e08941f7c7a31a710d6e0b4860906b50fb63048607087d0d0e1c180610aae15341a0833d068615d42bb840303c607f403083830aae15141f68043085e29f21f6c3370682301410a43a183f2174a1adc6f102e90d0e1c185570a9a0d0c2bc908306b62cac6bf43898dbe1b745f585c915c50d6e1ad8061068606042ab83830a9a420c0c1817d0af240740d886df074235541c483ef072e16341f68d67194e2ce403683e911da40321f7c56300ce1b7c36e86db07de197c6c8865109163164460860911c90fbe2cd88e311ed0fb62ab8545072e0e7c6b38c7d14fa1d8c21743898dc21b7c1c4891b11ee165a1c4c3890dc2154c2a686070c1211fc5a843898dc21b7c36e85530a9a0e221d0c35b00c20d0c0c085570706153484185790dc21b7c36e85530bd60d8c592838996b63104305848918350d8e37086df0dba2f9c5f2860916990d7e37086dd06820cf419b832f1ac2326c35183eb17cd0d6e2ab83830a9a0d0c841857900c21b8436e8d8d1ab617ac1f380d511d62f9c0218a7d0e2e103c39e434380c20d0419e81e303d600742bd833703fa1c6c10a41fd80c20e0c0218a7d037f2c040f9406187061b8436f901d071210dc1af85eb00c2172c0df85b51a3a35c40b483e706c635420dfc43706be01842e58343007e17ac0df804307120e0c80e81fd07ce0d6c68e8d5102d20d8e2ba8cc71b050d6e1f385710762345c636816907ce0e0c80e87e50b261d146b08add0d7a34b46288d5c83fb10dc1af80610b9617ac1c48383203a346c6b881690ade35dc3f28745107e33e2030c35f086e17ac1c48383203a1b8436f80611a3635c40b485710b6a353c1ca90dc80c30d0c01f835f0bba10dc2f585ef037e010c1c483830ac6019c36f86dd0db6) (ReplayFast.packedGroup 6 0x365402185b700a6019c37086df00c236242d5821b105d01866ca80430b6e01846308bef03f207ca030cd9500b2010c2db80671fb6157c5f78aa10f8a07e40f9821718f642c202cc34f00860d2402c840900110166030903d019e01643d380fd0306153419b820d094903f6021903d00c201640df821b01fa36240298aff190e033c2dd8341067a34a40f583e502d2073c3788a50839f1b8436e844680b340f403083a31ac210dc26a80591a8a05ac1f74059886e135481e8061074635840c1854d066e01646c486e5093e07e425283ce80b310dc26a80fd207a01841d18d61019e16ec370858b039e0d4c7fc83e300c240f4694843709aa0e8c6b0818301fa0d0419e81b103d62dbc0fc83cf1176016404e41cf8b1610dc26a80fd207a01841d18d61019e16ec2ab85530952073c1df881111ba436a254d03d00c210dc26a80fd0746358406785bb0dc22cdc1f1449fa07a018402980670dc21b7c2d686e503622dbc6944437a07a10dc36f88ed0746018481e83951ac20fbe07e80cf0b7643721d1d03d00c2010c1d1818300a60db41ca821b1b12033c07e85bb0dc2127c0fc818d03620fbc47582ac894b42ec050449f81fa033c2dd86e107de23ac5f443efa07a018402180fd04360fba1f1c3e30b1e23ac86943e39142434a1d1c0fd207a0184021821b00a6167406785bb0dc21b741a0833d1a5207ac1f2816915562ab42e487b0830740f407e80610086014c2ab855306820cf424f84a507c6358410d859d0d1600541ad80e9030604741e783a287c7033c81e8061094a32d4036849f01fa16ec02980670dc21b7c1a0833d066e0cbc1f18d27001a342c64384a9081e0f443d48ff906a62e8c1ca84c48953010c1a780670726122c38743e3a07a01842528cb5093e03f402186e106820cdc0b681ff042a0f8c57084d516de2b6c254858f07623622252c49f207a0184009800b002235846858d29094a12a426a83530f261d1466581751b3a09943ae44d5a07a018402980670dc21b7c1ca882b098b16ac6c444a9a07a018402980670dc21b7c0d885ad07c91296030903d002234a40058c8700263584874849f01fa1b8436f86dd17d62f944e18183086e1724044839512de00bc5b7449fa07a018406781bf00261e9a204c5570a9a1024009840283071b8436f8182888f17342e58acc8873146c18390be886f0184021805300ce1b8436f85ab173a1eac6c443f78bd6246a1f7c5eb1b110f966c48c87038234a21f1c0fd0dc21b7c2ab854d06820cdc204821503050f3e07e8061196a07fc69443a38dc226c44ae8ae117da29ea1d0c51b060e1e121c4c38906ad0d6e10d8964855b41943e98b1c840b287c534812116f906064e68a3f024e28f20bec04300a633d207ecfe100c319ec2a6854509aa033c2648043055a086c0308d5500a61b8403386df0b560e542d681b1019e170407e86e51a420e8c1d086df0dba1b6c35e855f21a600fc61e90eb201e0d6c1aa817514fe363207ec043055a014c37080670dbe16ac1d885ad06820cf40f08061200e0812030c5570a9a010c156821b0806014c37080670dbe16ac1d88341067a16b433d80cf0a8a03f40f0817d00c21354264820d079d05f62ab854d00860ab410d84030cf615140c084d502f9060626780ce81fb155c2a68043055a086c20180fd0d7a060207ecb0b01f90f3e37086dd079e2b7c57985c715e1060626682ad0aae1534021821b080635240be8c51155d05f637080fd02fa06045ef81ed0bba2c421e7c1f90dc21b747eb817c871305a486d438382d62812102c16d019e13242a6867b0a8a135402182ad043635542ab84030dc2162c36e85531b1a11fc2388bd5182a304c1f483e300c208141068aea86bf06ec0cb42ad819e170433d8043069e019c36d854d0a8a13541568d7f09920e0c6288c291616245c1af438387120ab41c180cf0992170469b816b00860d3c067805300ce0d7c81883e108ce0dc441943839afe010c1a780cf00ce433c00983911aa233ec2458bbc86bf3f6c3d69011205a0e0c1e742ad819e132402987af0a9a19ec2a284d5019e1704021834f00ce1b8436f86dd0da20d7c2f580d5186a30dc48786bd0d7e1b0435386a30d4a4194808855f20621f4c81684a50b32418c1568465144a198c245815b1042208c1c987010f0e103c1f2823b088d0d7e02987af0712153433d854509aa0d7c06785c10742010c1a780cf00ce40447ed9031205a1eb4232848b0726103c1e783e108ce014c1b8883687431b6c1f743898a9a19ec2a284d5019e170436d84cd07120e841f7c16b122e34e41f6c6bd074731446c843a1819e329c03686ed2062018423383f71b1a11d467f43898aae153420480cf0b821b841c48ca300da0fac1e980fd11d22f7c80185d68713155c2a68409019e170437086dd071201841f583a1206224542e3890e8743119c1fb8cad08ea32321c4c6e10bd62f7a1c1c40f199e0e4a1afc6e10dbe0d0419e90cf001600445dd8bb903d6163c552434f8052010a1a1cff315b9033e02180cf00a6155c2a6802b06be353c1a1859d0e3610221a1c3831aee0d3c067802b00ce0d0419e900703d60d0c0d643839aea0d3c6b885eb019e1b8436f83890706246a1c4cd75069e35c42f580530f5e16dc06790d30f9e16541c1c65f18a235e21afcd75069e35c42f580530f5e)) (q (ReplayFast.packedGroup 6 0xe5c1bb40db855e12b408a90fb01b512c6258849a915302b41818150914f0acc121819d03d122861578662911f006c0854819899a118a109c3ff10310846108821300a521fe230903706a91fae87587ea90d3109c1ed48638482014a42ec51f0861216e28390ba90b306b418782b1007d215e2bc818e90ab08340fa48518a061ada427c3190a5e0552425c4f90d6d2116228909108191eae068884b10b600d442a40b38166224c3d588508167211442c80b310b9211605687ab116920de0fa81f70416081c419c22300a520be106882e83f715dc0fd482f83e607d41a0874887ef140c1fb40bd848a02f4072482b88e214ea40dc6810d1a2452400c801103622e42f088f8903717742ed88b4902714fc20648118a421a543654805862e0c340fb480191f6247c2ef88be8b270c3c2c9452b862e14aa3f9c69b0eff1a7c2fd86b88dcb00542bc877e87ef0fdc37286b68f971ec41ed47c38a3a016425884af05510cbe1978525055212bc02c47b1802a15e44d083dd17f612dc28f84f5089601623d7c3db20fa0e3c1c983378a3a0cda2e9c5eb0ba514a62948bf48f5702c4057888e8ef30d041144749802208346b587490ef206423d4cc390d591e9e26484628f4b00143bfc1f503e606340c8875d05c61dfa3bcc2e30ef11e860fa81f30eff0c2c3bcc24300a51d8e28281468ebb064415c818c839f073c5464753801a076c0c7474f873e0d4a3a4c20d002235ac15c81908e7b14a40aa473990ae21942e488628a6f00ac29b472b8cbe18f2393c8b1111601dc432471789fa0162389c49902111c2e01583928de3082c0fa46e585d207d2205c2e303e9101e205854b080d1b8637088eb1152172447746e18dc2172c2e388b08dc322bc2e6891c8dbf0b9c0fa46dd87320d4a295c52b0d9d18f646689090c7a248a36dc8cb123e18e448d46d1857e040a35fc58717ed1a962d481ea85cb07dc17281f28d3314ac366469785de07d2345c16902d600bc155877f0385190635e8640866f12c419b46838d7a245a328c8a70b1e248a303c5870056181a319c1f30612189e15985ec8c0f06ac15981f7061217be2f781f683df088c0f745f1844607da2f7c1f30bdb092417280528bcf11dc1aa45cf911201dc45745a188c61c8c3e34593861207da2c4c20703e5156e011854c800f059c0b1816b0ab61f8400385890b2a164c0fe8c670b1a003442280088b2b07f464a459382ce058c0b580d1109e07f42c6c13519d116262ad816302ce1f84003855502c215640b2816b03fa33a464a8cc30b1204d408280c7005a21a442788450062002443f801506fa0eea2c4c16302d633a46618c67026a00344228fec800f059c0b1816b004e33a464a8135109e001c0028021206a330c0688c668ab705a40b58d0f004e05a40b581fd1a1d155e00281fd82c205940fe455382ce05842a6453b8a760d5a2a6c22501890f3e2c183ce8a8b0f841ab453ba06e118a29bc587071d145e292805889d700147ef87071fa60de401d81990916043413d810889ab180c13044c584962dfa254c27704b9129617790ba893f03a423fc24503e5111e29985390a761a0417d8bd2886f0b043bc440983ee07cc172824b04290fde17886b687df0fbc03c807d12b50fbe4f9807b12750fb612880e887cb12c425f810887c7002c0a343cf805212641c9436596ee044a1adc4c10cf10d162b9818a868307cc18581f4867b028404d824b01cd00fe01f8bc2866f00fc2f8432f807e0d9210dc03f215105f601f87ca80cf00fc85c4059807e156a029c345007f016401f834b00a6019c82040d587c2010e20783da807f01641a0832f007e010c06a822903e615342a284d907ba0f3c1a580290011035602c80430a9a1514213874880c30b140fb403f808605f4033802b007e1a0c0fb403f808600ac02c817d0696019c1a08337042e089406a80090bfa180401f806103ea08540bd8293035901860218217044a0354015805902fa0d2c00485fd0c0200fc03385570a9a151412c81ad09b20d6c470403f8e9e01842de86dd0aa6153419e83370026004423f8b2904f2086c351803f16a61af461682671a49086e03086db1b32336c69186bd02d21f9434389770156000a099c36314e903fe0918a1281ab010c01580590696002403083ed01a9035e03486f281ab08943a7804300561b6c19e833701ae07b406a813307c600541ad821b0e72348413c80ff1afe31f40e08a9287c701642ab854d0a8a10344da40d5807e035436d85530a9a0d0419e80750016004c00890e918fa355467f848108e62bbc4e3897704720b7c01782031576427c0f588010b16234206bc04302fa1b6c2a9854d067a0cdc0fa868b1aaa035c0088cff090217f4239827901fe2d5206bc68b01aa00ac36d85570aa60d0419b821502661b94006817b202a2ca46bf83bf01ae163c55d43cf8d16155c2a687a087472c14583867f16050d3e3098463039f1f1440641bf93ee118a0c1c35521da05d207ec1b1031d01866ca86e10dbe0d0419e8337065e01840b581691a8a349c8038c510dca36746d08d890cbe0fda030c0431b2a16dc02980670dc21b7c2af806121d636242d5821b072a35841aa84731a150186021805900c20f841ed842719c6103c6ca85b700a60d2c033856d1fb62a848588217043207dc6a2802b0d05033e2db8ff680c3) (q (ReplayFast.packedGroup 6 0xf6c1f085550a8e15642a78be1077e23b41ab43bf8f1e40b44768462803b0f6c1f081bd0aaa151c0b381630ab2153c0b284c30fc201bc5f08cd9197a117c1df88eb16de06c40e08c5b003a0172475c54f0ab2151c2aa8be1072a0e7c4758c5a877f153c2ac85470aaa2f8403a800b077e316c1cf80f088bf153c2ac85470aaa2f84000845f11db05fc65b48eb82ce0594005801d00bd1e462db8bee8a9b15bc3c841bd837a15341a585550a8e05842a7833f065a059426c8b0d0b0215fc24d810500422396114907a91c7151c2a7907b09b123762458104919b040c08388cb8052126a415c16702c220aa460c5bd14ed15362a6816702c220ac451c06b00de3222415c021018d15360de8555067619d41ed83e102ce058c051882b02ce058c3f080a30aaa0cec0b08559067e1654451855b077607842fa85b4837b0f6c1f0834b0a8e0cec19a854f100615f43008aa70ada23042b9882b037a15340f684d904f21352415c4c31056356468184730a7520ae2a785550a8e1564261882b00de2f82460c5590a9e2a9c20648a382ce058482f459582ce05841dcc025084e031a00ec01f0aaa059c2ac816507720074032454d82ce05840b18099013e00141eb80c686cb1a8c69841bd82ce05840b180c5019600141eb809a82ff15542a385590a9e11cc5f0413d88e6326200ec33b067e07ac00e81e281e3059c0b181650b2a03c449d892d027a03b4460896c827b059c0788165125a058c49d817f001600442ca833b066a0cfc1968c5f189633bc67388c112da13b4253813d02ce05844a48165125a058c49d8157023e232c46682ab037a0b64089831b8dfe2cf209ec31b063a0d9409e40f1800a05fc008800b01e2238c2a68c5f005e0cec0b08163067e05944f481e11146058c0b089d702ce031446e89fa8a9b05fc00580f118be238c01783350676004419f832d19ce1654677800502c2239451b81e11196059c0b0806f0a9a32da472ccef066a0cec19f832d19ce047c465c00702ce058c3718b31201e0f84465817291c705fc078859519de05940b1898902c2267408f8121137a0014471800702ce07b404f83e11661238e0b28161133a059c06289b311bb02b465b412985c21ab2078c1290b2a001407848cd800e1b8c807816702c62cc40bb83e1119707e404f40f1919605940b1898902c2040c46089c101e2094c4dc41958aaa151c0b381610ab2153c10b80ad0329232e0b28161133a058c4c48121137904a60bf800b00221654002812918d600bc0fe85550676058c2a7833f03c2232c4f44195818a2f82094c00502fe0044005819502c20594466802f025203b41aa878b1fa6040c13d88dd0152238c7e78c6691c7059c0b0806f11c502a60b38161042e02a4468c0c518b504a6002817f0022002c0ca859511a215540b1854f0252094c4ff80ef09022862094c16102c6275c503812911b9238e2a68c5a91bb001c0b3816300061b8c5988793201e0f841aa809f01de07e40bb48d182c2059408148cd832a0cec0b1833f11c227a40fe81e09147067408145578bfa097a0cac33b02ce05840b1833f02ca31940178103032a275c4f481e1033a031424489fa832b05940b08c65020600bc19d8167067e03ac0ca8a91149207840ce80c515f612260568cbc832b05940b0810306760cfc0fe825303c22a640908a3682ff165419d816702c2058c19a833f065a32642ab81951292275c4728a37191603ac4708a4902fe323a0cac5570b2a3264003833b02ce058c19a833f065a322c0ca81211276228c4728c570252003447586e2832b322c2ab816702c6065449d896711c603ac4b1825312c1065664585570b2a326419d8335067e0cb446688e511a2325424488dd114609ec62b8195001a1d1c475cc8f1ff2403c1aa80ef02e923960b38165036200bc0328c568aaf05940b189890aae1222471c00502c2059446f48e181da03ac0c144898912322a466c00502ce05844704489891223340b3816500ca165400b8c991182270423b80f1195609dc4dc48c18aaa153c2404489919a059c0b2806518ae165400b85550a9e03b40758489005e2302244c55502ce153c4b6896104ee1222466cc95000a05840b28c8b119a237e13d8102919b06c4002816702c20594466892d133a237c470c217015a031464448df8b2a326419d8335067e0cb446f8c57001a323c0ca874d0e8e43ac807835501e205d246fc03b219a0652466c1b10b2a32642aa833b066a153c19f832d01da03ac0c18c8f02fe12045a448a3805a165464c833b02ce058c19f81651276262401789e9119a085c46e827b033a078464a817f032a322c4ff874d01de228a46ec16502c2001408148cd82c605844eb81671276001406288cd13f51656007801318ae0cb419f833b066a00546478595036a237464a48cd815a32222cac00502ca0584009810304f6003c1a6800703fa16544668c1091bb004c468c193000a1652466c33b02c2058c19a833f065a233400a8013191e078462b8c95036a27a408f8a36919b155419d8163066a153c19f832d02ca326c6958c6b002234540f08cef036a27a44d588cb81da23062408aa2917f0ad40d640bd889e02f245dc2b9056206b23f5c477073e197c1aa87eb0b3522e62668464916b13ec0a348b38762007c1c746158b5a16bc25e82bd0c2a180433a48af883e) (ReplayFast.packedGroup 6 0x17d453844798d5a29d2163c1a10242055c10282d30ef61ddc163404781da011c5988478858f06841698057058d0be62ac833f0b4e17da167c0310886045c136c13501b908160b086d90dae29c40998a7283430a6419d816702c2055c0b183350a9e0cfc4ee893f05f2081451486b90c0a068430e861b1402288c16782a701de129c625831b13da04cc512823f167a1bfc3b6811704da00b4018816d0d4a286a18dc02f04760c6c08b41a18a9e0cd40b1820514521adc35c85fb0c0a05844ee82f902ce24fc44382990ab20cfc51382af095a1f6c2fb8a25047e11144ae86a905a20b3c4fa8a010c4a15b40d089ed005e163c333881f04ee2e8410a807501b9068619d833f02f2078c0d081f68d53058c0b3893f047e12b415786d70c0a151c0ab832d0f0e208c354495d82c60814514854f066a1dfe3bf86b68fb7058c2a783350d6e1ae42fd88870d3e19962a3832d10061b3a102c16102c6277417c829905aa081451382af095a199435086030d391b2e2ff869c8d53228431a86ce8ccb058c0b080570a8e156419f832d1b26199436587330d52162c2fb87da8d5305840b189dd0a361b540b3893f02ae1b14512823f088a1e1c3c288230d52199a362c559067e17d2332c6d502c6059c49f81570ab218d4362858b0cca208c3c38237047e27d45d88a248d8b015c6c981630ab20cfc4ae42058d42058c14c80570ab20cfc362869b1b2608144aec5f71b0e1f6e2f58a24840b015c6c9816302ce24fc0b087db144a171c2e4820513ea256c6428031005e286c2d489ec92b7059c2ac854f02ca006c4ab85a9076e2a7402e495782ce0cd419f816500ca017c0ef8b448fb7058c0b3893f02ca04cc2d189ed00ca00bc64246c58d4215542a3833b065a1b1436586750bf61a72362c16102ca191c322810680af151c196867b0d9a015a358c16702c2251c11f8a5e8d1b05840b18a610246284207fc16102c603fa33fc16102c605944c381231335169606c813502250e8e09084f314e90a660b0816302ca268c090898c85031b5c15784ad0d8a1992099c559067e16942fb40578a9e0cd433d86b702c2058c39981330cfe28345c984f314ba146c1838165137e059c4b486d30a8e055c2ac833f0bea2e3c2ee84450bb60e8c5c08281085610bc052829900ad19f639b8150853312842558b8906fa2de2140c54f066a19ec35b81330cfe156419f85f5171e176c0b38969047e177435e816114ba058c5068b9309e60b8433e851b060e05944df86d302ae0cb414c86050d1a08a40c986b1153606745b082a10ef61dbc14046b1847e00bc15587870fb620ec2f586b08d1b059c4b48559067e17d45c7823f02c6283417088d902ca26fc0b08a5d000e055c05282250d1a2d844ab85eb0fca1be47e78d35100634fa14cc54f066a19ec35b81330cfe2e040b389690ab20cfc2fa8b8f047e058452e8163141a2e4c170867d0a360c1c0b289bf0da6001c2a38157053210c405282250d1a2d844ab86a30fca30cc69d4957852e363a346c2a1159e054214cc161067e0cb40b2842704521a3435182991b1d1a360b081651b2e0a6624c8299020d04ce0b081630d1a1a04099467f82c2058c33f80ff81fe298a4a9c3ff002635a41ee886904360db24a4c48f163124b647e879f06ed248e18b82290b0a1b3a48fc4fb2175247627d84a48ddf1bbc231491b859207d248cc2bb097604720d5c2250355244615e86210cf103a612580e8921301bc001447b88f611f402c48fd82d6000a47cc073143923ae2df807111d523de1ee88f1889241f2476c3ad188923ae20d900491c714bc36548e184ee17f431847b1844e088402946298c520af4318436f8a82150c1c9836f07191e3e1eb87b08c4f0c240c8862715cd0ea61d490ac878b0d4c1e283768e0711cc231455b8b6e434a154c34705510efe0058fec837b0a24138825c82ff3f6c55090b0814f15fc1d585710b5d007600e854f0a8e135a04fc1ff02e5007604f801d098605fc053419582ee41747e7417f881e05840b2904f0916008408240a982c205940028104814f15642a3801d013e0dcc218409f814e027c451816702c2156a04fc0a7003a0f5c0b38163013600142a980a711c615642a3801d0862161c1eb816302ce026c008809f06960cec19a854f03da136430184d504c615b413c8625052a1c0a053c01d07ae06f443480a700de330a053c01d07ae21a4451833f065a08a42aa833b02ce058c2a780a3013e026c0fc80050022002c0f08481014e32dc6728c5f036a2b7482e8c46814f059c0b280a7197a3454632821908e62a0c4db802f12bd029e0b380a70152255c4af81b50432316a054c16702fe11cc10c8c6b036a254a053c161015205fc2398219014e31ac0da8a32815305840b18165015206d44f589ad14722a0c1df88e1032902a60b08c5b0152029c52143bf82ca26b45418031015106f600e83d7037a34bc2aa833b02ce058c2ac854f067e059403a80a30136351c008800b03c23464679848118de0eec0da847301e2255c01889ac837b01ac64e401d9056007209ec27715cd00760de801d00de335200ec16702c6007405188a280c3085c030401d87b60f840de84c3003a0efc0348c9911d60d4c3c7902d08c604f464548eb8676059c19f8165072a0e5c1cf8c9d18ae14dc00f845f80ca017c00681e2877f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c284850d14b6045c399412982c201544488163066a15642a7833f0db21b4c36a8a5f0e66298c2fb86650d71025e0b0805502c62754020867f00ae155419d84a7094212ac52c8a5b14a6045c39980970d6204a409986770cf22444324861b148e293407f82db01d60a9c18087e68267025c358816114be045c06d8167128e151c19a85590a9e0cfc19681650b1616a451a802f0556037438a8755038e07240c9816d0bba176c5208a5704520df4060842b03ea1fcc1ee8215190a025402e412982c2059c4a3816313aa15642a7807500f21ee452a40978ab20cfc04b40db82c2059c4a38559067e11142218a5f14a6025e2d185f6808f01040b0816300aa27542738167128e19fc0ab8559067e1c043c1853d10721d6483b87d50dea1cb40238a5f0bee04cc2d18a3514a608ec15582ce808f01040b0816300aa275409284e702ce251c33f80570aaa0cec19a85590a9e17a411f80470c0a1ae433c867501fe162c2be84410b8e172452a8181012e296406d8a47054e43c416780750f72294a06dc16102ce251c19d833501b601d406e802f04f205e451a40db866a15642a7833f042a10342b9817906b216ba04bc16102ce251c0b189d5066a0cfc076860d0fae291c03a821502da05e451a802f05560722023c16102ce251c0b189d5000e0cd42a7812914c61ae430d861d14b2291c15382d9059e011a02ac0970a9e0cd43bf816702c6010409189390d8a283c222823f02c2025c39986d300aa143c33f805702ae03fc34d84e51b2617242e385eb13e228246c380db0d1a0abc25687850e021aac410866681b7059c0b1893912b63214018802f140e16a44f3409782c601040918559067e025c2fa8a0e812f01040918163012e27e40b389390a1e19fc2a383350a9e0cb436786cd01b618d42ff868d095a04dc2728a130d72181445088170e6e22a204bc0550082143c091867f0a8e058c19a854f067e0cb436786cd0c6a17fc06d868d095a04dc2728a130d72181404b88a11246205c052867c826f010433f84ad055e059c0b181231272111436c850f02ae0cd42a787011042198c30286b90d39036e0b0816505ee045c083409782c621f419a854f09ca13845098a0b0c2e1ae202ac16702c60104091893910fa19fc0b0831f060e052c18182ff0e6627e450186c505ee283c346844501b600bc0f189e6808301542ac833f0342059402a89bf012e2e4425682af040a23640b18a0d02ce25a40b08a5d0676055c19a854f067e08fc222804106c61adc35c85fb029a04e416c82dd026e04ec5a38ad921fa1894016802f153605e43fb908703d5053646c8165137e059c4b4816114ba058c183814b06060bfc39980db16062d84332802d005e229c54d4139829a111411f8785064a04e485e8112829b08fc0a64041847e12b415782e1008205360a7814d064a014485e85a480830b842798445047e12b415787850a7a052c37a80d9026a010204bc20500aa05944df8163141a059c4b4816114ba015c2aa833b02ae0cd42a78299012e0aac15082a715362d845a3813305ee2e3c39984450a3609b435c8675086e0d8c31a8b7909e612ac21c426d82ca26fc0b18a0d02c229740ab86050c4218745c3836309da129c3d4420580aa156419f86d9034317d45c7409780aa0b1c14c809702ca26fc0b18a0d02ce25a40b08a5d00ae155419d8157066a153c19f832521662cf402890bd040a43d43aa8b7904da2a6c0178623170e068435c867906c6162c2d184f3088207245c7816d088a172406e8ad900ea0852136c055058e0a6404b805704d90b1e0b08a5d02c60c1c17f873305ee2d8214cc16300aa28340b08a5d066a153c16c82e1168e191c1b1426d82ca26fc0b18a0d02ce25a40b08a5d0aaa055c19290b3217a43d41028b79086e06845c384a701da044a102d0bd00a212ac16741a18c0a186c1b184f30d59025e0b38969047608fc54d8133171d015602b816702c2055c0b1829903420484169895100aa14c429c8533094e128425584ad14da29bc5338a73012e045c399820504da1e1c11d823f14760be4538426d8aaa058415582a71476292c3108436840b155419d8161108620ec36386350cea181430d8478822f151c19686450d9d025e0b0816305ea0bec52782f70e6501560b081a10242059c4a882d305320cec0ab8163066a081451d802f04760aac16387330d8a29c436c844504da0bd452782f714e6163c08b90fd01ba03ac38a8a4b21421d5433380550c0a025a08bc2ab047600bc0b08163066a0cfc03a8077026a060408b82150e5205b43ab805484db0aac11d802f064a0c6c028826c858f0a64155816702c204844a8823b005e0b4c0ab8559067e1b4c17d831b064a04d402880dd088a169a102c161034204840b389510532015c0ab8163066a153c10282c7063a0a8415782a7149e29cc525813314e2111417b87330a6a18d43248a6f0a261b1c42087010746191e30e86b88a6b05840b1812105ee1ccc0b38951088a0b4c2aa81570a6a2dc41d18a750d3618146cf86ad10721b0c38042f78a8e0cb432386ce858f068409081611136058c16382f705ea0bec5228a4f0e66078e0f186a58a8e0cb435241e3833a151c19d83350a9e0cfc19686b70d7219940f186cf0c9a209a352c6cf0d961b32163c1a10242059c0b089510ab20cfc163823f0b4f) (ReplayFast.packedGroup 6 0x15d42b88fc28f031e0c3c047879f0615bc7c447838ae615dc7e147819eb215bc7a846a98d523c5a3bfcfb90ade3efa3bbce4d0af239a23b6cf330aea3d62388c52d20f911de09a847711051b1e47e86c6810b1c4404247598aea39a23a4c13508ea220a399c3f120911cb603580028e5304fc34bc2e70d2d14263e885088d5711cc35547158aee3932385c47308e238f237ac6950af23ea2377d04700060f843e38b8b07b91b4603586f28d8b0e5c3ce90eb0d891b2e610817480870f8402183768d8f0e5c3cf87930d8b0ddc06a8b6a8d8724243f246bf836e1d0c3a686b182e6137466946ad9f5215bc7d646ab88e23c42319c79f0f8e13e20d5c5530ac2089440481ab0c66016a354c56f1e1d1a961cb8de08d3716dc2de8f5c8d2b3ccc2b88f508d1b11cc2388f168d170724218467f899601cc2dd83e70c922992286c31f0a191916528864506a519f61cc83768ccf0b340fa4665899601cc377464d88ea099c0b483230b6e1c7c326814e8cc711c42398f048c9b3fdc325c12501ed110e23984428c932e643c646478996105482746458b961662313c20f1235189604c809d0a0a42ea311c20903e9187624582f88c3706dc0da8dbe8c33159464846178ac60b2c131830f03ed185683e83db0a3a13dc26c4613857a19e2306c16302ce0262303c3db0a3e13620d4c295035117fe2a5843088170bac20543a182b20e822fdc6a30d21124e3cf8378885f124c21745d787322cc22eac30900a51296252809c8b8f0b9c85d45c385d2216a28bd07d11ee145a145c02705161b440d645a98f260d522d3c5bf0abd169687587c50b470d5c21c84628b3f132c1e945458526097a29ec59f0cad14e60398ff68a6b05a43f28745036a2b7426e87a28a6716dc2de8eda8a63123c54345138abe1f94875903106ae0f24001450f80520ebc24883908a1b1d0c0ba45098cba184227fc4f509fa0f7227cc37b081e2b5a279cfd303e613b610b819689cf002c81a44e5859a098226fc1b515ba065c26ec1f90ba90e260b48388898f0e5c14c44a9803e0ec41c844a786ae0f242314487893200a41c84485890e152424244a191fa1f921e5c3c707961bba24fc49f0b8216e4765449f9da216ec76d4479899217048184447898643ac2a283dc88870f6c83e83e1098614ea220c7c710310e2681883890873130c1f083dc886f11c42398e9087431b4c1d0417f8b6e05fa215c01517910fb60398a2c8747159c30a436580e229e21b1c15f0d150ab62db82ac86b715dc3134359868e1f0a197c30b0e910c961a3832e864705a457b431f82d21bca0e4c44903910c76074849e8637181c35f4319843e162204bc57d012d015e2be80568357008c0d541e78aee23820f2c1e7067207920dec5fd03790bee2fe84a882670c3409942f98b0e1c2a17bc57f11650bce18c88e285c30b0c1ad42d388b60fb2167c30d10210b1e2bc8bfa83a7009c0e940938a02024a157c50705e50a9e1f083da853311c45d3848f15090a061cf8354839706b40d781cd039620ca136c44f01c9081617881eb89fe1ada0f1c2e304f107262a5855108960db41b585750905071e16487b0834313a41fa418189be14fc26e414f88ea40c20a6c601052e097a0a5c5fd0c5d04ee27c86b4827315841fc836d026f112c1ed41338d2a1484366412b832605840b1833f065a029410c8229139d04a62fe8278824f1f443094117842e032a07fc40f200903be196833f2055036e2ac854f06960d1c20140978ade19a42d540578ade19a42d640558fea178a023c5b906c901060b081650a8e0cb402a80410d9e192c32681068083036c3028055012e058c02080470256059c0b0812712621b144ef8445047e1b640b2898300ae001c0ab83350a9e1ccc3f982fb0d6e364c4f185eb09ca0b543568d87107220ec2c0857f0e021e1c6a18d6d094212ac15582a10645036e02a8567012e058c02080470256059c0b0812712621b144ef8445047e1b640b2898300ae155419d83350a9e1ae406d89e30d3a1ccc27282d51b260bec2f580ef1b0e12b42be867513c1015604b81630082011c095816702c2049c49886c513be111411f86d910f205944c180570aaa0cec19a854f00aa1ae44f184e505aa036c399869b05f6364c2f58d8701de128425584ad13b6275c4f086750b3e190c2b640ef82c205940b189830aaa055c3c08785107a0a8415786c713a6278431a8b7081b7153c19a86b90d49015604b81630082011c095816702c2049c49886c513be111411f86d902ca260c02b81570c0a01544f184e505aa1ab441c8701094e128425689d913b62784310811713a21ccc153844680ab058c0208047025605840938879066a153c35b85fb00aa18942b640558a9e0cd435b809702c60104023812b02c2049c36289df0fe6058c0b089d10a9e0cd435b85fb02ce24c4222887902ca260c2a38157065a1b3c31a856d0c2e18644ec89e109c203bc67e85eb0501011e0b381610ab20cfc02a8947008e11142fa8a5e808f156419f85f5008205840b1805513aa011c3998125000e297c37985d6808f010433f80470d1a12b4157812902c2058c02a89d5024a139c02b80070a8e055c19a85590a9e0cfc19680970e02208441c85f50d9e297c31a86630c0a1ae407f84410b863fda04bc4c70081011e094816100aa01040b180db012e)) (q (ReplayFast.packedGroup 6 0x26628386b480f700bc0b4816b05960c541878223062e235c44c89170242221440582af10363caa025c02f00a205a40b5804b10c208fc487807b01320c5411188991d2e02bc59388f48133012c430823b114a00bc11b88ad03da01ec04c8051000e05a40b5817d00a6083c12d819d1d2e034c72140b18242226204cc2b90566096a03dc02f0096218411d88a500a201ec19481cd045101ee0258861046e22b411d88a502f2082c01781ed11ae08fc4878051000e05ac0298969106e0c5418b825d11322fe459389170c06152c47a86b7015e206c75b404b80a2211c06c890f047208f445688a5009605ec106903501c5012e01781ed000e012c0ce822302fa096a025c05102d205ac02580e303c21fdc04682bf118a221443a80eb1dbd012e423804b206900be45b802f046608c448780d910c100be45b815100a2001c0b4816b013221840588899015a08743b287550ee601ec16482cb00a60a6c14188c905660ad44528875005e070a141c29b04a305ac13e407b916e05ac0a8809910c202c444c80ad043a0f7c0af805120f6001c46b8121110a094415789150daa0b543bd829b00f6014a128c2ef03e101ee45b8151016222640b5809910c202b410e87650ee6094446b88b7013221840588899015a41ec0b58313051a245c75b812100f6206a058c8b70132218405881f684a323240b5827d0506098c15182a10c6a17f44898875098219d2058c15100a2001c0b582c90596014c0aa829b050e14b446488f504fa02c43ba8767043905461828303122e213c44c40d980a2036204cc05120f622dc04c890f01b3116c2fa40998bba177c48b88f5100a1a6203dc2af11090146028886104a2243c04c88b7065617742ef891711ea41ec34c4051813222dc199822b02d605444528249049e22b448782a5113202b4181821d0ed2014406c807500ee01ec442876311d105460d88099116e0ccc115816902d60b4428a8e97040e22b41528899198a054228ac099116e02b4152889885a3009c14981a682a30b440a842a5813222dc195884f02aa245c29685e111e905460af816b015a0c0c10e80dd0ed20f7c43a873b0ef6054414f85151192040448240998656090404c82a5122e199c366451b9e521af47954445827e2212152c32b013209041228243114a091c48786d902aa226428d830710c2057c4568333045605a40b582d1088a2314152877b0dee1cdc3ab875f02a2070c0688200888b0ccc456822b10c20c1c06e887505a20ce42228885217604fc2a4862500160472222c30702be05a403b8201213e42cc14f81211192094c46b42d185be0b74155c91510b6221206ec16902d600bc155836303860b5c1688751118a235c3b7825304fa232204cc5410a7e09144308247121e111412188a50482087c19c833301ba42ec430816902d61f8404c800b12fa376206ec5410a7e22b44528339066608ac0b48147110a01dc16e82010ec2014406e802d12fb00bc08e887492f70ccc85d49778bb6243a4b9c25101c925c60298119050e040a4b7c0050bfa09dc12f896d86b609824b4c30f048e014a4b3c09b089e02e419e44918052124408e810292cb0e74540496385620adc3154717a15a0db4257871692c30ffc1b6495f8e9a408a0fdc58303f514660d8818a83ab14640ea43b18ade0ec21ecc44b07b10e8e2b183a286c708ec1b1495d869642221d7c57f075d2076007881c8a1f15fc28744a98afe12a2243c583090d07f601381fc92b70d2c7ff49478696002249cc3491ffd248e771800d1b9d18360db8c2288af0044306435388ae2ec20d5c0230355035606a835283a315cc0e845538056154a236c5730ad90ec62be82f7076211b2488c47308e23c2246cc6a31d6114de01285368887123c46c844291f31e740214799a1621e641bb48e384ca3fc2470c7c70f2619ba46cc40f18fd22ce35d8654915307e47ec45a38f8e1e4c23885a28c93132432448a188a6224244dc5b11123093c2fa4887891e11822cfc5b70b3d21f63c987c70b45160624788c083a316040e845fb8b7217ea42cc5fd1e81210e300857d0f2d210626684cb1f6520f62de85b71e3120ee2de85b71f6d20e623986ee9067123c20a88f88d1310543444827891e22e2411c16b02d23c921eac4cb07a920862de8b5c8f831f0409747fb87d2396a07fc55f0f8a1fec265807301fd207e2de8f8c902f16f46f348118b7a3d3a2cfc5bf0b7a3f021c9c4cb163e167a07fc48b01fe0e4a3f9c47120611f9e2658f808fb743ac14046b18df21d143584785836e118482581988a4f149c366466f88e6168a1d7c3af0cde16aa236c669012e16c41278b2688d334fc4178e5e88a311b4234878487b3152c2a1845109b20f62317c20d03210f4e26783d2840b18bc102862a83a32e940e8818f10b20632367c30d0d9d1836417820d0c19154e2a9822506351f5e0b586c28be717cc103824703e5192603985bb07ce19223eac5630ac2126432b47cda01e29423e1c2e7027d1ee6769856f1dad1ede06f8624894f43ac3e284a68c9319241ab46b1836e1ac2343c5bd0d0d16962d286be8f5301ac714408583fe01ac1f88135010a0d5a29bc4270b2a1eba19bd0eb0f8a2e0c1aa42f9a0fa0f6c1eb8537066e0be22cfc0730b3d1bd623a84628d2b1a542b986f48f1b1edc3e647839d6615d475446ad8d5a) (ReplayFast.packedGroup 6 0x14842a08543059a0b2c0b4816b1d2e070c05981f301221c620e1c16902d63a5c0038229048e09140e1822b11f602fc0a6829709dd08ae0b4816b083e02bc78f8867079e02fa0e1c89f1126176c44e412983e6006404882d281a7242c486868111a9014601781f700a208b411580d3038608a41938329061e098c094825a8387070c0fb4283807e199a069c1f70446087c00380d300a60a1402882630ace0a2a069c29301a50946178891a8457001c1158223043e08c40ce8052846309bc142825a84570944115825b061e07d410382308457001c0b5827304de09dc11582630ac6180442a88b503ea06140bc803f062e060413f878f0f9620b430a83f909b22fe42a083a3090619d4134828308ea3be43958ef2850705ac7c78f911f0a1af432886da84ff05ac242826904fb09ac7b484751dd909ae2398bb484d32254441812111a508ae137800704550946003860309aa098c137822b861e08aa116c05103ee08b4003840b0f62008411dc2870576040a116c221044e0894003825b04c21354853823b03ea08c414380bf0f62227c46d82ef0242223205fc16902d6146a028c1f7005e08b406180bf000e09443d8852301320a1c15d80511016185408442518186148c205809989aa0264127c4d9047f13dc1ed4231800e1bc4029826f045f0a1c12d422d83ee0c5411681d3800e0a4c013821f04c6096c2b388bb03a508b60fb83150452070e12081f48163092c0468214813313540c0405184c6180c0c0404b9eda1a8c7b3402f813207dc017805101321bc40258007044a089c3d8826f056e0acc48981f50162063c2b182608163231446b816b187613542fe823b0d66245c48a881b0c123e4204cc051009600bc058809881c70c6402940b185960b2400382890161026616582c900a200bc003809901631ec42c4805281330b3404c88b701620c1418181c28163012c15988a5013222dc11782b510ea057415b89130dae0a6c12988c5059a00bc052816b043a03641ef89150ef60abc16c88848133012c15b8913056a21d425682b3114a0a6c12988c5059a0b2402881ed115a0d140c4818b002215dc2f9813f0d66243c44289150132163c30487e880a3012c14b8050813317242e5891510a223a2028c099059a0b2c028816902d608b4794409980a2012c0b4816b01620c3c189829120f60262058c05101620984071804b000e0ac4115c03f03e9038e0b4816b00a2012c83d822d052e3ca2028c293009700bc025805101ba2022028c0e320f601440b4816b045618040fb8f29059608b2115c0510096038c83d825d059608ac116c63502d605a479586c90d0508ae025805102d205ac79481c58c02097a071c04b00a200bc112822704be02c60b4816b0c02180c11d80999e521a0c795404b80a22324017816902d6038c1128d0d1a22012c46b82f501620ae404c88a48163038c017800708161ec204cc16902d600bc1128d1104ca0aec13888751e4e3b7c23a834f08c60b543de83630e3a218407b80bb0161012e017800705920b3402581c703da0a6c13882b9115a229412882350ede1dec16f82dd122a02644424151859607da071c02f01c60ae400381f7059617ba071c8c9116e0bf4052816b114a08bc14f821d01c61d9203dc023034d0146464802f014a001c0b5805104e609bc3d888b705fa01ec10e87650ee60544452829f04f9070e0e2889882a300bc003827304de1ec40bc81f280f708bc11688a502f222b2028c8c9005e0294003815104b60b2c025807b10ea070c3b28051116e1ec40f682bf04010146003816b043a01441158052838b0bcc48b41c39192096c025816b118a0a74071c77304f901ee464825b00960b2c462829d02a200bc052800702d6057403d87b100a622dc1158207043a22b410083df05ae093c3bd86d9121d01ee464825b0096231414e802f014a05a412887750ee21d9c84b8051116e07b4456820105ae0b04134826b122603ac30488850b862452028c33902d60874117823304622294487886103ba116c2fb404b859a0b2c18082ff122e226429786cc805f01ec0e1802f04e60542017c1c3119201ec025802f00a2001c0b580e311ae0bec17a81c504de014c18a83171132245c0ac86d3047e21d4150828304f908fe36981591192235c17a816b047e244c151863904fe0a0e3b7877b02420b54155423f898219d411ec60104c507160e1825b01c7070c03d802f00a2001c16581ed00a609bc10081cd057e21d402880070596014c03d81c3005e07b4137820103b62314456816b038a0cbc0718861027e221403b80eb1c6108060c581c58ac6097a0e1c051005e0c3c003807b033a0a1c029419d85921bc20a8c2c904b503762b3825e81b305a416d86090ed642ca03dc0d90526036403d804b005e014400381691192054444c82ff033a0b240f68053115a0a6c14187750ee21d5c3af909701ba231416b820104d201d409a844481bb0a6c17f816902d60aec15e82b910ea244c45286d70386071406e802d0b1e218437d890e833b03640a8889900f601440ce423b8c02180c364419d91ae001c131825b0ace067402982ed024222120a8c07b00a2001c0a8826304b6159c0ce81d38816014a0cec0271175054603d802f00a2001c1648bf5109e014c0e985430a5a245c2fb897711e9036603d802f00a208a2069c40b04b5))) (q (q (ReplayFast.packedGroup 6 0x41f419281dd0582012c12f86010906150436784cd1f261cac7c34089805e028403e8001098605ac044820d06fe23c420340cb802a215a050c0cb046101f6025807d00a200bc1378001098605ac03c83dd09fe1f741fe809182d609f448088831186182447f82c310e603ac2668efa80fb0004261800702d601f41ee86e509fe100428284cd1cc23db423b8efa80a300bc19886b3005e09bc19885fd0d6e0244142825e805f001c017805105920b2c02983190d6e024600084c302d6140c044c3dd00f1014601780910de21aca017c051005e001c41b402f80a200bc04485410a8614fc00084c3000e05ac025807920fa0f740fa81f70de2103c29684250fba2ec41bf8207042e014c187816b0aba098c12d81790746120c1548269072a11d477a8ef30f323bba028c001000e05ac16482cb00a60c6403c802f0596001c16480530632012c1038050805f001c04882c9059600ba048c1f704ee17f41308091000e0b240f6805304860302048c2cb061e0bea044c0010986001c0b58089040e08341058053059605443d88bf504460c3c18b807920fa0f7447b8431164e09b43ee825b030a061c0bc82630002130c0b5807920fa0d2c02586010746002432c827f0ce60e1c00f82a912320244050863d01c6197c0698f86814305ac23487ab1be502462668eb68113067404480070632014c16581ee811300040b5804b00a201e203ec00102d601e626687e680a30004261800702d60f7447b81f50dca07cc1658053048a091c066840d0a0a13fc2668f8d1cc23db439c872708e2173c2e488aa809700040b584cd1f2100be02982070f420302000c051059a0b24017884b0112001c0178051059a02440e5807901b20004050818b009501e60c5878f17fa265a025c16b09b213d40f38e5d1f123da41f8827d11cd000602882cd059200bc302813b014222d404881cb031605ac00081cd009601e43518131005e014416680910396062c044800702d60fac1f88f810f963db203cc88b11de01f4458404b805e01441668181011201441648007040e00040e6802f059a02440e5818b0c0a04ec05088b506961f2c0258079089e03a4190826c809705ac351804b07e204c644081351df501e644588ef00f22192000c089005e014416681cb0592181409d80a1116a0b2c1628007000205ac2ae8c93192e398472d85fb0d4620c4412888b0e621fbc09881db03f207b410385d1117a014c1818233053609bc46382d90dee1d9c10e80a5015a09b443241db805e014416680910396062c37081f3089a2fe2050c02f00a20b3404881cb03160224164820d0022247c05041cd80a20b240178075116a05ac04482cd0122072c0c58007030213643e584f51ece11dc77a418b89ee0f5c26d40cd80221892060c2770aee062a044c09100a20b3401781c3019a03040488051005e04cc04484310c0212642c18149852e196a066c02f00a20b34048854b09b102fe4478919020d022606c816b02d23ca40178051059e103c16580910182055474b82cd1e560b142ae80bf113e212434988290fea16cc10b80ad10ce113c0f984310e3200a40448008818305ac0b48051059a036479582c50aba033410b81cb081e030479480bf0b661a4c0a287f8818303340e580c100a20b2400387b102921804144823b04bd072e017805101220b340e1c24f030103360a48051059a0b2c164802f000e00841b080cd089e06044a381f30112092c4b880e8829305ac0b48051059a036479582c5000215740a481310e6220c434981c3052e02fa0e1c051058a05ac0b482cd01b23cac2ae8001029204c439888310d26072c0e681c3029a02fa0e6c6bb059a0b2400387b1017e18040a682bd0ca5072e0b5816900a20b3406c8f2b058a00040a481310e6220c416480070ace097c0e187b104e23c9c2fd8822838705ac0b48051059a036479582c500020524098873110620b2c164800703e6070c02982711e4e17ec79241c382d605a402882cd01b23cac162855d00020524098873110621a4c01782c9049a082445a8e431dbe04d443d85dd111104a616580070572071c2f740d981220144165800701b20554149822500f620242b381f302fa151206cc05105960b2400380d901bb087c0298285004e0a2c11d80dc81c718f431b863b119d036602882cb0592001c149802702060b4415f8128812300bc290851f0a860144166818107b602440e5833904de038c0ee80d903da17dc40040d98122072c017851f00a20b340c083db04de070c12f8541012214fc0038051059a00bc0c086e50902072c28f83db04de038c16081db0536032c29185210a860b240b585630bfa20bc09d831d04fa22ac44a89011186240c42f88ff02b21b54183823701b1072e02882cd005e060428f83db0122070c28e85230a820b2c164800700a6081c3d084ef0401070e16582c9000e094c07182b3025317b43d040e38a8614fc071857906fe1034008818881c7150c29f818b031e00541bf40cb85960b24003831900a60a1416582c9000e0c64029826f01ba0b2c164800703960014065856304ae1e940c781ed039a17ba065c00705920b2c12f826f01c50246048802f0167148c28e890681230144166802f0302147429185210a3e001c04880b3038e0084143810a81670f6c06680cb02522002048c051005e147c1ed851d0a46) (ReplayFast.packedGroup 6 0x41b241e7800223aa0edc0012061074e000855a82ff00040bf41cd800240120e5c001055906f60008a868353000434341a380021bb20c6c0010f21062e00088f282f30004373416f80021b8a0b5c0010dd505a6000905482bf00043f2415d800240420adc00121a505660008fda82af00042af414780024192001c001000504ee0008fe8820300043274095869a15642a7837f066a0cfc04a8214813300046244095828204ec1eb834b069a15642a7837f07c2025400480290202000400e81f90132051c0a5c0010685051e2eb8d188133000400e81f918ca238c00084c30a8e02640a682c5059a32044798c8482030d2c0048101004e319a080c34b001200740138d2f073204020a0c34d0ab2153c201413b8ab2151c1a5907d027602540048021005210c209fc2cd190904ee1a685590a9e0dfc19a833f0429020e00080828263151c2ac857f086104a62c1906a8203000459840f986963fb2074c0010de50366000904681a700a438940bd849207a205dc5fd171902c627e8482814315c42d840938ace068c12f409184ee15dc0a5408f8b0a06a2046c1ad048606ba043c4b30c2501ee187830b06520c9c13c85fd04c5019e0108108808b006c081403d82b605740af803d008a249c4358067010e037c070807a810f019c0ad815d02be00f402289270622021c427815501262644296898f0bb6262a043c15b02ba057c493886b01760c84204404580ce0c44048808d008a021c09f80bb05ce07da022c09100ce00f40ab808d0f860112046c06701220c4401e800102ba037c070808f011a055403d85230a5a0d2c437887710e221b41e18d7319a217143614045862207dc12280bb08b2006c03182b300890246048800b0e51024601e815d02be213481a408782aa14fc330407b8622055400d854316ea0022033c15d007a056c0ac898301220b9c42d815d007a056c0ac898301220b9c4d3808700ce1d8c4cf4067807a02440ac815d134e021c0ad898305ce057c4948157017a265412580b100ce01ec0068753056e02841ad85791b1632a41f88d56817b0f8401e809102b205744d3808702b6260c173815f1252055c0fc85cd03e6329412280bd00ce01ec1ed82b7056626640508d731326362c06983e902de15dc3b6408782ba056c0ac898305ce057c4948157010e0384047808d00ce01ec4cf8995056626640c485cd132605bc68f40d3994a0fa46a9800f18020dc2048c03d02b205740ad898301220abc4d3899b0b26057c494800102ae07d402281f905de023405882b705620acc00689a50ea602844c98ae7019615cc6c58ca91b36355c6c0868507e2163c5f44091807a164c0af815902ba24a40ad898302ae07d402282ef011a02c415882b3001a1d4c57380910ac605740ac815b130622d434e40918a0e1ae2022c1f703ea09141778052807b03e415a815b02b200f400d804501b2024443c80088127116c4b940918a02034c0a040458122024c28086df07c500f6080815f02b200f4024894f02be05644a680910cc2057c0ac84fb08ba254201ec15f02b201144a688970079034e070808d00ce07d2022c0e301a603a41a3804481d303a467684751aad03a623884731a01034e06980e38aca40d2069c15b02be056407186970252034c07481470a0e18c400d90a481a7056c0af815901c60ad4069813b00ce04c209dc20901c20272098c02f0253055c15a825301d204fc147862300a503a60ad815f02b2038e49888790079037610381d70319034e069801b02b6057c0ac80dd001221e4047885281bb251c20340d982be0564429800881a70d1c2ba8045a15a011400440cd8bfa09dc4b640a182ba05648458998807b00f4004409182ba056c0af815913060124498407b85621752025c4750b42404a017c5fd04c1001e2bf856c8003001c000802f059a01ec025805b20f61ec4050809104de1352050c07b000e012c017907b0f62180c00084c3059a1a7434f907d07ba14ac28181bd0d71012e03d802f0002130c16686030d3e001c02580a104ba0c4c0fa886303ed0286017907b009600bc00084c3059a180c34f8007062e0a0a025c04b005e0ca419c88e4812305a40b584cb1e41012e03d802f0c060b34003804b0446087c029828504c501ee01786030002130c16682510d39012e83d802f800205a4017804b00a3133484c404b809602442b3805100b60a4c03d854480a30004261907d009602442c3805111ee10c4296890681230144025807d0002130c83e8089178e241a044c34b00b606ac37e4051809601f40288567011209640488027035d024600084c320fa1494025807d00a2159c044825910120554164800701b90226025807d03a607da03ec2cb0be1014600084c320fa1494025854500fa0af415882bb04c6014434c807b1f9a0554466407d809601f40038053043e17bc168407d8592102c1304051896a0004261907d0a4a012c12f8263059601ec0aa805080f70894094807a80a3009c081404b805e00040b4816b099a3caa017c02f04de014402585fd16da0adc12f404b811200bc050807d009601441378001000e07d437285c7090a0242044c02f014201f4025826f0662000410681470112032c15980d3019a07b412d40d382d6133473087491df503360b58001005e0284137808901960acc03c81f709860f741fc807d000e)) (q (ReplayFast.packedGroup 6 0x2942a381610a9e05944c98123024226bc07d89a8806f07f400e802d00ee0e540b381630fc23254674858d00d6029403f8d2f073205bc695870d0e3a0b1c15483e108ce020401880f2806b18043be401d805a01dc0b08165003a00a4081827b006601fc0528035006200dc4c940a582ce058c0b289330062261203fc16102ca00a4081834903fa151c19d854f067e07840f4857f0ae6410426c80d7008100d600e803302c20594014810304f60d2401681fd0a8e0cec0b3854f067e00d401b894303c207a42bf857320821364020895104a609644a2879701d6132c67b4037823e0b6a01ac16702c2059401b89290e0e047c0bc403380ee151c0b3816102c6153c0b28032803b01dc2a3816702c2058c2a78165003a00ce0198035124e24a40918121125e03ec495401d805a01dc1ca81fd0a8e0cec0b3816102c6156419f8165003a07840f487e100fe00c405682ff0732029445180f1026a0c1c64c8c89042e0b1c3f186e901de10b2056c07700fe00c419f81fd067600b400e81e102ce058c3f08395018a0e6405288a3015903c664580d1196d02b60b2816302c2260c183816f015a1c7465b8cc901e6119c15440c580fe0cfc0fe833b005a00740f0816702c61f840b08c9d00d603440748ccd0e9a008427680c480ff0a7c0fe85470a9e029403f801d00820b340b38163067e07f419d802d03c21f8405288a303d201dc2a3855901de10b4181837511fa1f1c45c8ce1082e35ea077c0410ae615542a3816102ca0d2c421907d119a0964098407f89b20b34077401d803a151c0b3816102c6153c03f893312860484091895501f6256203fc07702ce05840b18165006226144c9811f00fe1f8417f811f060e02940568c89026a32da03fcd19060e0294244401d805a01dc0fe833b02c60cfc0b2816d036a078403f801d01b600c44c28125135d036e00e816702c624cc092895880ff06d4074807e814b05840b2829c80ff15542a3816102ca1d0c3a68199032e09ec10b81f303f205c4132814d119901de0fe816102ca03c40958029020a122c03f80771146330c47e87c705e222e42618ce1059a010203bc12b00520d240788077001101fe07880a5114605940b0812b00520414245807f05e2130c2668041059a342203fc0f1014a228c0b08165025600a4081827b020a122c0fe807f192a03a4178874d1f9e133410b907b196501fe06d816102ca00a408181050546151c0b381630a9e034409a8931124e24ec0b7810f02220df4382870d127a00e403f8081086608d41f083db09ae010449f86cf04a6138c4a082c305ae0e82095c0f105fa15542a3816102ca32746798135027e126c0828021199a07f417e80a5025503c606d82fd03fa059c0b187e101e234bc68c81b5053f04fc0fe8d2f0aaa151c0b0816509362334082827b0042066466682330e9904fe0b08165052e0a8c300810704c6008424582cd199a35b4037832e81e305940b08029020a01d41a4800901e20df44158013020609ec245816702c61f8406d81fd06760cd419f832d053e32dc675813f06250a7e14f8cc91a56345409fc06f0601036e17e813f01b602a400580130916317c14f8c6a827f0bf42aa854702c2059409f8c6f00360a8c24d8104827f059c0b08335067e0594014810509160abc03b88a3027e20740068fd1059a0c5c197c4cd05e10c5e6848d5f053f11cc43f413f85e2130c266813f008101de0b081650052040c082834902ce15642a7882b06c20df41c280f10b2a0a7c12c81ed00ee15b41b38404855f00a415740db82ce058c04d80db001240d40148c6e8627059c0b18c8b0fc2339214ec02111ba05840b2802111be0a7217ec16502c215541b985470626126c082802103fa0c5c24782fd1a7e01bc20f892c862f05940b0855506e6151c189849b020a0084466827b03fa0de43cd879f205a069437c83170c060b3483d87f1042e3f3c69f4319836a05d2189c16102ca0a5c083848b0c02098c16683130f3640b43cf82a300420c5e45c823119c10c4e0b0829702ca2d9c0834311800a42b2183c2fb032d0c162df83d48607059c0b08163127a252c0918974860306d416d408588e6021217fccf3026a3272098c13108d90bf666e848f19990bee074874c85eb40b40ae429d8042059c0b08361053a031a179cfdf028d0bc6167846485df04bc397816a80bf059c0b2805e85db00844a3407782ce058c1f78a1712d601dc56d42e7883e04ea16fc33b02ce0cfc0b2801b08bd0b6e60e8178825734bc2a3816702c6156419f832d199a10c41148219025624d405789fc85b303a44af42d587561f7a169c463059f000c3e342c382ce058c0688135126d0abe1a48008855b000c24942ab800616a2151c16102ca0a8a152c14107a10a8e14b8102853f151c2a784d700810a7610b8b7285230ddc001879e82831eb40b5405f8036017a04ac141069a15642a7837f066a0cfc04a801b168a251a06bc2590ad9000600080d6851b00044b2428b800214c2142c00118b10a0e000851284ff0004377426d800220e2134c0010e59097600086d084af000425040ff800203fa128c00108f1093e0008538849b00043f940cf8002033a125c0010e65091e00085a6846f0004607423380022dea118c001121108b60008664829f00040a740478002011a115c001079508760008ff683df) (ReplayFast.packedGroup 6 0x118e13d8461993e05d222dc7430e9a137a0d5c1ab0d5a238435444598016251a0d5c7810e8a1be40d5878708b2137c22d445984621ee42b283bf04d211620d5c23103561ee222fc6f90e8a158c0ba8cb10331116e70c856f1c2d1166740856f1cf50d46013829308b1010e3ce90eb00860d4222cc5630ac20236046825e88a70ae415a444f89fe12dc2148058889b13340ed444580e6091a1a7c1ff006620fa0dfc5bb099606fc1a785cd072510b666589f71631108635184cd069d105e15f88be80ab16dc02a4407899a1bd2202c2b503e9100e358815e848f03a4123412584ce332c3a187210f8a11d437a80f7024a03a2200c5b1114216aa1f7c1bb188d0f9644d85aa87c718ac31884b918050236046826287bf00a4248810a848b0904122862487af09840b181c483d323b41d681c903d20e3a0e4c1c915f10f5601485770ac6158414b8487038a126432b83e504de19e21e9c1c102e906fe23a81be86b301cc1e941498c02052217ec57105f90cc601483308437004c4b040dd801a0372050c57f0435025e1b6857d06b2025c334854311220282040c5b907d601b404043d1848a1de21e7c2f508c90e16239828a853f134c83e429d853a0e1414f40ed893a03b21e5c51f09a2108402c41618b6e174a098c11f07f20ff40b0813120f90f0e1a481288777132c0f3427584e209d402943b388a62ec21d7c5b703a617ac83443a1899a1f0440c41bf837e20fa11bc397046e23e40ab41d787c203ae03980ea82e3014c0b881d70311094e1ce8252858f12e4163433f84f60cfa0e8c02703a10b7e2bf83ab0ae216ac1d7866b09720b7a1c3c4bd0775086e1d5821a870b06d40e08ef2853b374c14e8dc886ff3c7479183971e3d044e7938df103823e12076c0ed02250df603681a286eb01b4067436f87f201621b2c1b70d950d8e099865486c308640bf40f9884203e21adc0bb18060242186c6570ca60c34293408d811a06bc45d82b486070c0c546434f88ea099c1a7409b8136247404e4359a15a025c22981a4868b158c2b086570c3e097a10dc57107220e3c10d857103d10d0e010871a867f09942ab433b872e094a19ac26f007d0cbe03880e8847f148c19784d90302030c11f432f8a462fd2177c06b05dd0c26301832e854316f40ab40b7897e12ec2a88549016e1012089c2a1022507a629281e885ef15c400784a915aa167417b84af09fa149410d8058800f0d240034163861206440c782b302c50b3e167846086631254212838c865f0b34192c261064a098a196c3f10db90c96158823d83ee08f40fa431b851e0b2c12d43178b0e1642189c41518d2091a06ac79d21d603541bb430f8c220c0e3e8815a82d301ac0b44301881e35a217fc25b01f607d217ec02907562ba4563850f0a4a10840d2805907fa0da217cc07305e7133c2e081cc85bf15c416a9029014e00141608ab1158d007600e80ba858f0ed43ef42c38a46055215ac2e30616014a157c00507b60aa608783dc854b0ffc08f42a385e62e9a14fcedf03763b9a14ec1b71b9509666ee86a51bb5094e1798376847b0c3c01f42358a3e0dba02ac5eb00aa051a10dc44907660db2108c4af09350336037821c803b007406641fd803a25ba0f4c01d0e2d078600e851683a300740e841c7803a0be20d2c01d08f5065600e895282fb00740e34171803a08420b3c01d0f61059600e85ee82c700742f64161803a0d6209fc01d0f4904c600e8324825700743724123803a1eba090c01d0635047e00e87ca807f007401f4111803a13ba087c01d043503ee00e817c80b3007402c4053803a014a07cc3f907b503ce14b823c81e30d5c077cff902b50396072871908fd03ae26581a281b7041415a811c81af15e449240c5801e03e2057c57f154d02b61a3906a815316e4052c06b0439028e2db8156812b01ac1784081899e068a03fc2cf0e0501de13284e480cb15d43cb405f872e24b2022c2c503150106037847301b100de2df841b054900ce3a2815e806303a435f401d803a151c0b0854f02ca00c414b82a30c02034c083804504c60084637848b059a316c26c8c85099a413c2078417006d00c601982cd008200c402f85470a9e0d2c26b405f83fa41ec19f832d00120084114403180620074019805f059a202c13d84d504ca199c83d81f9030a085c0ca8c6480bf01dc1ca81fd00360b7c4ab86668067007403b839502c2059401980a9020e041402f827b0042321462d807f00ca317a03fc077072a02a402f801d02ca0584082802118b600a46378c8102ce1334347848f14de02bc4bc4065803a01dc1ca805f00de00c42a3854f0986136c074874d1f9e085c0f981f7058a01941778c5680cb059c0b1809b0146025463540338aaa151c4658032806f41f463a4033891600c400e8077072a059c0b08165020609ec0198c8100be019400581b1006e32ba019c16102ca040c13d801d00ee0e5403f874b034a1904642805f001600cc659407f82c20594081827b0062007403b839502ce06648118fcf0362085c03288d0806f0664019c06b05f500c600e8077072a07f40b3816102ca319c00d804500be0194151810504f6002c00681b11a7e122c64a8d0f00d603a43a1881502e607e433386411a8500760198077067e07f419d802d006e0784052801d1a1e33a403f803101d6036c286407f80ee)))) (q (q (q (ReplayFast.packedGroup 6 0x68a123c06d048d042e26583cf0216068a268c0eb156a08b2267c4eb02f11306265807305e112f620a90508977105425cc4cb00e607320ebc22d08ce075c1b843ed8afe0fb225bc347124112d60358e6487db0eac1f644b388e6076a04bc56f076e003c04b44af80e201a473244ad80e6000c3d98305882a0c120ebc5bf03ad12ae5af800515d10da60db8d06813b0da404e44a980e616fc12b44a181c21892085c3e10916042a16ac39b05a9012e133804a859b0b3426a449b80e601bc3d4421f873a087a24cd04d0e050b8614f82e0892b033c79f449380d601bc710449180d6033a246c1570f8a1e7424784f889130e6406a42e38afe14da170c2e305c1121e32586f481370ffc6b483dd01361c6a073c33d12f6039a242c2c505dd110e2398442889f08c423b4361883e0d821e8c1b7013d0f36035806f1c550da61e881f280b315442a481e100b20b1a17dc06f05f502e61b584c30799026e05c809a821f004c1ff8d6907ba15c4087836c8553000c2d1421386d2074a09cc1390ac2084c00983ff055235a209cc561042640e46b48139089d0b662db8534853f109414f416183fe05820b9c06f05b105860b987410fb2058222cc01f08b10bee17d8c4688db006c22c403180de00c2189c26513dd0a561ce831282cb08642d9408f852a18040e2826308da0af416580f702ca023a0f4c61903d1120e013808c88ff0fa41be4405839a1014178428188e60a0223dc4c903cd0bce20a82f288df00a419bc33702ad018e1db806288db18041868262868b18041a243c38c020a5c24c84870a7a0f0a1a2c0f3052e0c320a4c499052e0d141e14087829a0a5c0438148879b119c0ed42df879a2b520cfc0a7033e0b7c5ac446b891e0bc20f4c00f003e07a2230c00f068e2a5a21fc15f0e8a06d4231843e879b119c128428380da03a2115c47101b30a0c11580d9079a14ea22fc48f0c8d112e0db8382887f06d41c1443b820614a408442a3873a0a8a16bc48f05ad10ce1a3854c811b180414a808c880b103c30e411b84ca0532031c00f00c6046c05840ad8ae215f405643fd868e200a1fac3ab090d034e06983c287ab0d1c81a433f8052028218cc00d00390a661cc8298833306d40a3815b1fa6403c0cc833f06310f2e00d8108879315cc00343c78ade001a175ca3105e1068622581a085d30e7482b835e8137004c04d41eb85d207aa13cc2eb04f20ce410a43c58a7e1504241410b8b3a158447640db81b6042a1d3c57908ad0e36012838c86230e2c1c6856106210b1e56381e1000a0b1a1cdc005158d018e00d80628287050c0b243918026251a1b7cb27165e0f6a1b4d00f013d0d962a5855109060e9c8568369000a112457c4351803e01da0f0c57f075615c41f2405981f212cc02c851d03c10b8e1fe836e85c30f6c1e583dc826f04dc1b442d7837a2a7c15142b1868e2b1211cc0a3083e31a210fc1bb0b3102c685680b106d9080e0a680f304de0b2c02941b383660a240be41b38ac600fe1308263056200fa0d5c30909b1068627f84b700b100fe1108227007e10120c1c06f1c45050e193832b0596050a07bc21f0592014a071c6bd00a900f601e877708da038c1a88e5a810f021c329403d86123a142668563064a0b1407b858b0306181401e818b1d06034e14b80d281ef06cc1a880f71cb501de0078946807b0d4472d8e6f03560b8c03b82e303560d94132803d0f0a123c0a68e82807b0b8c0d5875b1fa6051c23d83650e8e1f3c3a6879d036e182c2cb803d0bb20dea01ec1ab05c618343ad87470f9e06dc1b2847b0c16165c11c86d90b360e741cd846b08de0b5c24682e104061d84380803d18a901de3ad87470f9e403c3a690eb0df206dc03b839702ea0d542cc859b0db2182c65481a102bd06ae0d582e39cb639ec2b880f71cd106ae72d827b0ac606dc171839103561cfc23043918ac6098c12f82cd04ca39c40ba900f0b7a056a0d5cfd3032e1f4c7ef839703560dda171c47b04f6158c12f8263036e0b8c302816d04f205b419c82151c76332c279873e85c306dc2b1826304be09940ba900f02b60b34167c5bd1d0906863c9879f072e0ddc1bc8b6b078a0d542888433034213a424e878c836739ec2b88e68830711ec03b8e80822b0e4424582ce81ef01dc740847101c639ec23685630ac204540c18db1095238ec737826701ee123c74181b3101a184432e82dd852e195a0d9c47121d61f14074835707921bd20c1c0771d0211c4071846d0ac615840da82e11cde00a41c8839503060d541328b410f15045603b8e8101c611b42458e3b01ef11c4133870f085a21fc4e581b3036a10ec3de871d201e1f4407b80f5107e2edc27882dd0956045439290f50f6a1abc12883f485c30e64071846d036a0d5422f879281c701dc1a6858b0af60b846d8800d01c50b8603b8e81073e0b843a690eb0c7d0b861cf81bb00ee0d342c5857b1d020d7c71d87eb0bce3a0c3c583d51fbe1f4c737867d0357177c2cc40d381a60b843ea407788fe38ec38a83511cb618140d580770b4a39ca03bc71506a2396c30281ab036e158c1288e8500ee05d421f8743201e1f140ad83c70e0511fe2398e3a87930f8426183c907ba39ca23dc7591d0111e624781570f8a22e202dc1650596016a23bc48f0c6511b673d85731c9906ae35481ab0efe1ab4234c4730459) (ReplayFast.packedGroup 6 0x3d3424782851e9617f402888b911821efc162880f06aa098a024c0c70091034624181e300bd031e184869b0199012601a804906123a9c2de83c106960dcc0638ea5099a093475188030906017a063c3091d4e16f424782851d4617f419282c5099a1602024c3730782022402f830903c600d4024840f06121a6c184834b043a12347af84cd00d6104c1f74049a0fa0c240248153038502560ab8471088e0932045c3dd20fa23dc409843080930d2c7fa802107b618540638455020a022c024831c811f093c7a6408d838641f202ac00308ed00d601a8055095a3cba02ac03506123ce42de83c106960dcc04a8e99083e023478e80550432162c1db80f31086200c162869506763cd2046c309004e02340474095806a0c2479c85bd07820d2c1b98021011201542c584cd011e03cc4218803058a1a540808f34811f3ce4266834b1e6e1a3c14d840f0e6a036a044c07d01120894149856703e60b4407d825e806b0c2404a8035011e13ec1b981e30976017a04ac08f006a13ec04a84bb1e99025627d80d1091e0d0c09d837f00a2025209dc8331e9d023e01a808f004e0d1c0048013015207bc2478f4d1ebe3d6c0408e4e81530a4c112880905a2024c15c8142806b0f041a38373015204ec02f8571006904ee04780a987820dcc34d813b00aa12347af8f5b015210f61a1810e887317f4192413b804e0e4421c813b1ebe3d6c054c0a91c9d10e61a38569087104ee247868f1ca201ac09d4439881e036a199cf5f097a3d3a193c0cf1e4900160028390860f0c9c199822905c90b9e03480b48337147c2ff84d8808f04040cd804681b741f430a81c30a82148c06d429180d60a420f7c2e703de138c74e42e785ce04ec20a8e9c841f01ac724400587fe35a4107800481a3123c06888331e9e0c1c79040d181a23a720f7c1ef00d2392217cc41505f1107683f812e8827393c1df8ea4880309d42ab435584f60d521fcc39906c10fbe6f28ee9093219f21dbc3b715523cda1dbc48f1e6d03463448ea6816b034405a817886ff39243448e4e86ab123c320433b899a040204bc57d0ae2003c1db843d012e100433580b0861b19a418641e38afa0d140a680f30cda19a40f14307883e08645544165883e0592047c585011d0bae77482ef1c9d017e138805e8537391414d8f36855b133414dc06b08d509c6184869a84b316f47ab423982ba40b4239870301e310e407841b9899a053a08bc4cd05dd028e144827080ef0a240e2405f80ee015479d805f1e5e0c24028851503b5017e7a3834700be377c00787d71fda3a7202fc39d037608e474e834706863fd4724806b099d015602a8f3d06123d5c266805f1e6209347a985fd064a0b141aa846d1c960bbc773405f9eae133402f83431c963b9c03582ef08d60b140798f5480bf133474f87891eaa03cc162805f1ea604047a8405f869615d48358ee702720bbc725400587ba247c002405580ee01541848f45099a0d2c02f8ddd01463cb40ed8473124640d2051c0c51d3601bc24a405f9e7e06ec1848f45099a17ac05181d3185e1e8c1c187c50f9e41c410b827b1172165c0fb848b0cba18ec1628f4311661a4a02ac077022e015402f834b02ae1b1412e83bf1c89017e02f82371d3213343c48f3708da03cc72284851dc1017e184834b1e72017c1df82eb1ca1017e753841f00de017a02ac309055a015411b8f3880ab055c3ce90eb060e103c1ed83e100aa3ccc3a78de280ab055c3ce8307081e0f6c1f08413083a057c37c818d075e07e436a86a703e607d410b817d06be1e8c02a829b1bb6318c12c81b90d821144021430786760ddc1ce8dda855b055c0af879d0df20ab41f788af1bb50ab63628e98822f045c0078253869640d208bc309055a0dfc1ce81bb0396045c2078252822f0c246b4907d07b639340e183f900d6148c18e8117060d0dfe6f3837f081e35a46f184911b4d0dfe266868f1bca0d0c0798da7058a0bbc6e442ad855a0e740dd81cb04723a821aacf311bc20e641aa84731dcd0d86239835485d701ac36342e9872e0d52156cdb706c2378a11cc41f04320ba206ac39901a901de7908077004208e410e806b0e36390a148c39d055908e678f837f1e3a035606a815680ef3c8c03b8f250472006c6ec42399e3e3a5c1ce823880ef3c7c74b841f00de3c8c148828d00ee3762148cf1f06fe0a420d1c2f50f4d03fe26580ff0ac2068a0e6c2eb039900de038803684a311cc12843a188e60e8228bc5bd1f4d14562398ee48a2709f429d451188e63bea283cbb30ff51416074874314a1140e72581bb1b4d1406397812e84e309c412f44fd802218ba27dc5bf102113e60c68e5889eb16dc40f409980d20262279c069043913c60dd82fa89df06dc10c85bd0f4513b60678f8c89d70b1408040bd831e02f40c8435581de0d52272c5bb0b823eba271c06d1c41136e3ed815689af167c10e44d585423db21ebc0110039028600a80a087871c340b743598b820d62043c601010d0b1e2a882c6848b0ccc12242238c020f5a0cfc57f033d04de1fc813681ef088c07b42358a3a08d2002c00512cd04e60098138829315fc1e1408d8b0a0232069c14901a5120e2c2848288a7090c22944d38afe067c0f08b27067219d2255c07301310d665848359081e0f8425541e783ce3a6a1e7cdad068637da0d1c1db156a)) (q (ReplayFast.packedGroup 6 0xb2c029826f031e058c15f812b02620bb40c4810705861c42008c011041a067422b861703e603b4122810e816f02dc065c0fb02ae00fc07440b78af2115c00a85790196035c41a875d036209cc05b81d900a6065c16581f0816f15e400a8135019620d40c980d7172a0cac2cf875d016e06c41a3838304f63fd40aa813f0205032e103820b002a032c0a180530302005406581430239032e2bc8015026a064c0b980cb017a0ca415f82b30311065e10b859f0f450626103820b002a15e41a3820300123fd401481550312041a0b9c20b040e09bc02981730303089c0c0417384de0476103820b02e502de48c811d016e0dc20c4c4b1042242b205fc0bf0222041c25f90ac8303126c26b4179840e05ce0a8805282e309cc00a81430af2081c3fb805305960a3c13183a3165e0d4c1b6416f82de3c147818dcf073e18fa0b7c157046e12246e9416b9bf637dc4a48dfc82d338f47198e351b4a0a6471f414984de1d4a0a1c57304de07740c741419cf239d40dc8e36819b39e473a8e37099a033209ac3c507e60dc2096ce6716d239aa093c6a30b72049c0ad4101820205a2090c20703b20302087c26f00a5042e19881a481df03bc19641018e3e404a07dc4e50a2d03de2db85bd1f5d03c60af849b000503b627e820d0c4e158c2b98189068207cc12f82b302e2229a075c16304c1039e037806b1c49037e09c895c81b701ac12b40d38b6e3f12068c939077e0ef2031c57903be018a011c57d004500ae1a685068033006401540a38bf2028a01dc03b004d033647e87c70de9031e0588643073502ce07881da80fb150c20640278526009c03e80c70ace0c9412f80b303e603ec0d340c78526009c0d781ad00fa0bfc21d841701ed02d62de847881670a4c01380f7057610ea055c53300d2029a054c1c10425029e2db82ce807300e40558376813b039c252833c81330e740e081ca81271c843e28486811336b40408e0480ff16e402e40338066294202ec1c1073e055c0af815b21d61d143e7864480b701a40ff850480a30fa47cb404d80660f4a01fc073096900ee112829305a2202404982b900b500ae06f800b00b9008e2a8866b076a0f92002c309007e0014026802309f612e420d81ee80470134002807300a213ec015803f0046042c27d808900e612e411682f102d605bc0bc807f01d6103c20c84110836119c24e848b0e5e1c147e984e9197e32ec6db8e9f06221eec0dd8b6306be0e5437f81d5007603b4096404d800a014427d802b007e008c7a78e9d0432050c04c8ddf05ee01347a38f4d01c63d2204cc06f11fa0bec17887c70376122c40c8f4708ce0b52002c005007e02642de8eeb1d4e3ce4239806f04fd0266002803f043a01bc7538e8b01323a62002c02306a2008c053802b032600fc0028493043a09642de881709e23a9a002c3ff000a004c04e40a781f20d241d5857f0ae2210c2a6805909a618541c5402b80560f0401f8051004601cc2df840507763a5a03fc07302820d62026c00f075a007c2c188ed039210bc1c7402b807e008c015804d09f601440a1404f84621102026c04d1e56031c2de844c809b00a44a385870242071c149843b084a0c5c027804c805700fc011802b0b7a01fc0668e9c80ff008c01f802b007e008c01483910562036c21284cd00fe159c2c383251dbe1214721407f856200a41c88493064e01360148121052610ec5fa841707bd00ae7958235005500fe011804d09f6014401f824f028500fe03f8023009a01440c084fb014e009405483ed03260d0c02f82b103ca02cc2b38729007e0b1416586c905d61af4564829d032607945648a2b026a140a059c073039902a61a18e5106ea3d72053c04d0686083c12b407f8046013403f80a70aa6034479540a78aa63c8203fc023009a014427d85531e563b7c0a78f270bfa017c03f82c5007f00fc0fb404d804a04ec21387c90c2a0e340e18523077201344a340899d4e379c7a7832f083608643a687fd0bca0d7c0cb85e91eae06c4053407f9dbe3ca41a18821083a390a02fc14901a5008e18480351e8a12ac01a80231e3e3d147718f3b00be022474d806f099a02a403f8f2c81533a6c03782190b7a3b8c2b8810f1086391c7a182fb02e6000c17786bd036209ec3ff82c504b6178c19285e90745022601a8f450b7a3b8c0448f2d013311cc2264089806a3cec7a28ee3099a026c723816905de40b416286f510b20c92011c0351e8a16f477180231e5a11cc04481a31e75022601a8ee300463cb40808f44804700d47a280891e7613240f380230e3602a2044c347006a3d142b4803501123a6c6ee80b5016600d40448098850b1334082423984723b8a126c47309b508e633f8f3e846b0d242b441ef9d3a3a642348e8a82a715d40ca408f8052023a0a1cee509663cba09dc025084e1f24434861503860e3411a835d12b50416097907f104104062de823881a33c7406386491e4902e61c8801307fe35a41ee8381017100ae01585871d4e3d3c6f383910242048c7288217081e0b9a04cc0d10132391a068c0130d1635a204cc03501323a6a05ac3dd20fa0f841ff840f1c8e01a404184dd0169031e76f84731e39023e07c8ae905fa0fd428784d280930ca419c8287080100d6024803506e60c2427d808f049e0342047c309018e0144199868f011d031e18484151e9e) (ReplayFast.packedGroup 6 0x15d475880071d5e013c00a8013001e001471180a91b710276018815a809f15d40508ead017a36e40278eb7013a032c002404f8aea02f46dc867b009e027400240a18aea075a04ec575013a388c0ff833f1d5e1f340e9404f809e07f405040cf9c4600c47588eab01de3aa41568eb51d62037c08580ce81bf0d343c18027033a3ab481c813901be05343108344833b3aac0ce83fd004d065e0cb8eac833b0a54757416b80623a3423a8eb502d60a2c755416b8ae218140b54197845a11d4746419180620c4c0a6418f8062055a059ce8d08e602ca0c6c03105e902ce01880b2831300c41c44187806214d206dc03101b5061610484a081db00c40018005087e056c0768dbe804f06140398031004e095c75941859d9a06060c08185002a000c75981d11daa0604095811f03f20f840c68ed6830b00c40c0803b000a3acc29a82b11b85060e018847e830300c475e815721d61f140c083091dba3af41288e9083033b343378e90821300c44f740f78062087201ec30b007903c613e82d280ab01547b540d39efa3de47b18f7f098e3dba018c309007600c427a40a784ba08cc7174031814e00c40c080d308b60c2401680e900de14cc09d883a814f00c40c080d308b6122418480f701d208cc03585330136029a069c00304e1006e194801b050e0464084873d020501c64888818806300ec0c28003030e0604002818900e216dc2de83091f6e08c422787c70f263f2441e80310cde034c05680f680e3062403781870b7a0604078830900e2060a0c4c0f1061214ca0c3c03b030b0c2427a418381ee09b441e40f181e20c2441e40f183020d2c0c1847310fa16dc2de83091c3a0efc07841838b6e16f41848e1d018a03da0bec1f302fa07d20c0c3090b3d05e60ff8e3082e73e240ff8e5c8157000c01a407182e603ec0b780cd015605e403883691f7905e607d80731da105ce055821c81f702ac07d817102e605bc066817902f7031409d417982f239fc1b48e2e82f313cc76e834f1db505ce05580cd0aea02f429a813b0fae371a0b8c029072103ee0b780cd01563c540db8f19028e056c7e9900f188e027c74a8e41004a0e42055c0ab02de03340db80d2815702ac0b7859f0a6e0334299803101a502ae066856708c2167c09c813b015603ea0b7c16f0afe0d242a6405980b2058a0b7c3f50ae205ae2bf836502c7067c0f085f5067219d455882c6828306dc0a041359ef23df423a813482ab058c0b48df51f263e1c0aa8e6082d304fc2dc80a51cbd058e6f78f8b1f06396c0aac48f0521035e0f680d708a620d2027c015009d0546095811f03f20f84058414986123e720a0c1b51c0504fe2dc8478827b139c70040d99f8e3ed435580d881d7159c2b080eb04bd036606c84431f7504d613381cf1291031e2758324815f0f7442e83da80cb181c1ee40598b06019407c83ab015e15c40f08059018d01962fc806482630b8c21388690f9221142618ccf07190486034831e821f394c0348ea8821701ac0c1410783fe02c207ec15b01db403c07640fb85b632c428640ed836e118c22540e18afa0c3206ec267024d03360018004813b04e40f483ff207203e423e809c81970a7c2bb801501f20b840d283a8817b03e457e83ad021502462b98091033d024e23a809280730e743ce8709007102de1f0811e816301ac1e18fee81230054011c023075602c2028c3eb00a1000e1848002809f09dc2bb85fd027a013c0c84003800602dc09082770aee17f405d802f05960b2402989630ce207ac04840b7800609dc01782c9029a01de13b802f017615dc2fe83e303d61adc2a4835a809f02f41608204807b090c114400380ee013c00880b7019603b407d8269000600f403785b91c5d032e2b985650ac20c8429b80cb014e01ac47e80cc8197056c0ab8ff90f8a19bc0b7404f8196003422b825300ee013c065814901ba0674029816702a1032e03b8011016e032c07080ec81f71f1c3c9887d0b4619bc34685b91e3503c613480a681db1f5c21b80b2819702dc00880770276032c070c0a700d6000c066c87d0b6e1a32065c34d02b6055c7fc87c50cde05bc421825d02d1013e078849b093e032c48880cd0496013c7e040cb8b761a3411640b780ee00442cf8157043a029438584a7028101de03b800d016e15942bc8fed020e0034106862710aa03b431281f304de038415a40b780ee02dc05fc00d04a502de22b8077019600341ea4077802202fc2bc807701ce08742bc80f680ef004405b80bf0af215cc2b1819d01fa01dc0b381b304de097a03bc1f3025a061c03b40bf802202dc07d80bf002a041c0ce810f02ce09bc14381dd04b607b4100410f827600540f9812d040e06140bd828706de097c2b385af0b5a0f641c340fb817e005400880b7021e00540ce8601064a03dc10e80e701f6085c0b381ed0f4609bc28c40fb83e604b40c28076817f004405b819d017e03ec0a1812d02ce041a096c19d02f207ca08ec16b1b9903ee00880b7017e03ec087c0fd020f039c07b821c81fb04ec07b8147043a3f7c7e987d300d604b207dc19d01ee087407380fb042e059c3d1826f01f903ee0ce81f303ee081c165805304de088a05fc19d032604ac10380bf0286014c0b8831a817f04ac0c980fb03da0c9405f822f017902fe095813104aa0cd418a80be81f704ac103819d03ee))) (q (q (ReplayFast.packedGroup 6 0x39841c880e1001903760038013001e00547308df51e5603d47c3805b80b63e3203cc07901b9042607a8f8680d301a427640e19df6075c2bc85751e563e34070803281eb017c060c571007a01de81c83ff09fe019201ec04f1cc100de1328179021100ae0878349007a00940028321137600ac01b800c805700941a489bb005500de0c68130805700ac23980371de900ae01580f4807b001401e820b041a03041e48129001a04fc1a4827703f60b3403b412982160d24184815b02520aa403b80328183042c30185fd006609ac16982a900f100f6002812f007a0034265818308d238c201ec1f303ea00f4060810b055200ca09fc22b006504be0088004821f017c0878309099a3db2087c10f08b20c240c7813b0466001a087c12f0a6e043a030c1a900c2062a097ce530ace3bb419282c5025e1cc418484d4821f043c07b40e381c600ca079c1f9025502de05b80f28203109c03e87c881e713e472d40c3818608fc83e40e188ea06fa066c0f1004d02ee0a880cc80ab02ec7b5848f00aa130400640559ca601ac02a80bb86e6011414b814d01760994776827d01c2040472940e186e60044022cf6101c201141848f6c808b133477680e31ece011401940e19e3a394c7b381ff06123db409f809d1ed6403c0ab405f888a0032022c4cd0bfa0f5c78e80e11ec2017c7b58045064903862fe867b027e3dac0a6829701e60b2c13a820901c23d9404c805d1bd1057e2398f6c82bb1034032408b8116066c03ec3db038613dc03e40e781ce03da0adc15b000615dc04a415b8ae615e40ad80031ec2063c3ce8f65019e40b42bb8033017e37a41ce8377081e41f426186f51dd9056e00880030ac214dc052415988e6037201bc3e702b200dc00341598692000c01289bb048e38c20abc8070299025604a803281fb014c104817c806300c407e41518062100a0a7c031070902560188094828f00c415140d58062035209cc03109b503fe01880fe826b00c40cc4113806210fa086c03106f903d6018839281e300c43eb40e38062053a06ec03103b5034e0188c2e819f00c40ae40b980620562059c0310d2101fe00c84e6806700cc00684cb00fe01cc078407f816601fc7b940b3806612b4006407f80fe3974058c0290e3501fe03f8f271dee01d4019800d1f1205cc1f580b080ff01fc0188033001a00542bc84d0806700cc79380111cba02cc0a88ef6816700cc793807f802239741848f911f123da426683f10a2500ce01983091f2100ce01880331ee63e2477b816d00fe3e3c0e982a1201e3fe43e2866f1ed202e407c8e5d02c6027c7c281130362038c6788217081101fe019805f1ee500ce018803302e6056c807817704ca05342468f8e80670d2c2738df1006610f47b4827d0311017600581f303ea0d0412282c90f6e08a2019cf891f0a0044793803303f207cc33382171f2201fc0bf83011ed100ce0188032809b00c4246400d806200347b1804d1e42055c1d380cf01d101360068f6300ba00c40598f79009a3dbc7788f7d08ea099c1458f7f0afa180418781bd0cba122c16e40b3806201347b78ef10b1602cc7be813508ea099c7bf815f037a1c8c3a2848b01ea0f4c0868deb052e0f2a059c00d1ec601760598196809b00347b18ef100ba3de402682671efa02cc1588e571bd6070404e900f013e3dea026c03100ba3de40068f63056201346f5405d801a3d8c77885710afe0eac0148ac7091601742198f7d08ea10b458c81b10f7a14242d8405d9de20d1c133854d1ef90036006805d01a63bc202ec031043a3dbc06e813901be033a006c05d001a3c82075c03106c1017602e80eb1bd501760188f7900ba3dea069c0310afe034a059c1471ef2067c05941478aea0f5c0cf8f6f0062004c18482d703c63dfa059c0311ede0ac46f5839d028e3f7c1a183770166001a0cfc031002624e409c821c833b11cc15540dd81ba37aa093c03102bd03ae0cb80df024d034e239846e801b06740188f791ec6034c7be801d001a3bc41268dea81a700c43028f631ef211c40cf814d01a6136c0148deb001a03ac19b419f806209941818f7f00be0ba47b7419d874e065e06780f6830b001c0b5c06901ed04e60378006824f001c077c06f01ed037e00c83be81bb00c41fc8ef0819f01ac72b40cb8016006400440b3883e106c7b740a98062095a050c217003700c455e40198ad6028400d82870032097a050c56b0142098c11e82608143002c16582c9030a014a00cc2bb05720062023c031066d008e0188146800f001c75480231d5a3ac433f8e8c800f001c0188eab02b21eb401183051d59001e0038027032e008e0508eb10046003c6dc8e8d002a001400983091d6e10840138007019d008e01880231d5602cc01380a91d6a0c2475b81471fbe032c75880470236049a023c3091d6e119c8568371072a0f841bc845d008d032e1848eb70166009c2bc8eb1000a108474640238166009c1848eb71d1a3ac423a80230af20374002402380620c2475b80b3004e3ac43518e8d08ea02a475a80231d5e02742f583af024e1fbc3e885d104ce10ac00240b380620c2475b857502ba40b40ab881904ba119c81c8e22815300c40548575000e0b5c75540a980620c2475b815b0fa218d4013816b1d1a3abc23a865f11b2183a052c10b01ed02860598ea8809f00c405240078bfa) (ReplayFast.packedGroup 6 0xce337811c804300342fe8325009200f200dc00d003600cc3008325000e000c01a8309007a0a240e28265057a0aec010803700ce08ec207848b01860dec0f988a90f2900f616482cb01f900de184907d0c2a0d8a019c007061200440018373002e15040a6829703c6125c3098111109e195200dc601064a0b24165800d000e0d2c0c988030146014c104817d00ba001c054806f01d9005e1848431011900462a583fb00c90036004800b001a001c026809d019e3fe4816866f01b639aa006c007001200441b9800d000600d4051817d03f20642008c009000e000c1b9800d002200cc2a4854b002e07cc2048279042a2ec419c8249029a07cc0fc800b000e000c01a83730cea02740118127201e3f7c358883f004203242078377072a16d406c8faa802f004400383090696085c0b380c30036005a019c30900ca0574224807d11ed005e00380031fea00840818119002d0046003840b05920b94008825a803709ec00d400d8612022a004c009009e00cc0058007000600d40268373006e193400681511cf900e604980a8806f0c242b880ad00523a1c2108e888067001c07880090016001c0018035000e054402680a9030e063c01980ad1f86099c04940339c36031476c402984360ffc6b490390e360abc21481a0801315d42fe80090f2e013c0148007000600d40a8804d0152033c81680b920e2027480785fd064a0b140048575000e133407888190166119c35081370c6218a4132817702ea07e40d881f302fa2fe41e680571c5900a60038003006a0c24742804d1d1215f473f86b10d7e17ac3f680a7043e03146da401184f60282005c007088a002c001800506123c340088f07002a374401481e31e1500a600380d3154200a477f80cf205a02d478083490afe15340384029800e0d1c05682f7001e3c2c7808fed02ca3a3a005c011000e000c00283090066002c78a8f13013a02e40678023201e41c48168fd309be374c26688271042018478182c5081e007c09185670649002e0038003000a00cc069818f20e200dc0058039058a133441080288073001c001819303ea07dc120822900f60c6a014c2331d25002e00380231fa6027480784df006e033c81682e305da00e4007800b00522064266882703163bf4331803b858a10e201ccdd5104e373a01bc0070612008c7e9809d201e137c6eb807f01b63902019c6010022001c00180050056044c6e9800700fe036c71c402b800e000c18481e28053036c71f401d800e000c0028015830e001a008c0bb000f00ec003805e80130c242ba8076800f00ec1848009013a3fe400a818f0f8a19bc0678145003a0b2416582c5002200140c4846708e200cc26680b30d42012402980490bfa049c184834d069608c40038ff5004208840be8ef5098a08240648037084618c4316814d02ba15bc2a48676803b005419285fd012900560088015061200240088005003a00a477a84cd0056158c2ba80c7006500ae0ca8e3103a6403c158808f053a027a014c3090012004400284cd01c60c240a980bd0276042c18f818e803b0c24004800d003a395477780290c020c941628116805339547ba83090012004400284cd020a012c1628439006500760068309069600742b085630aea15c419280a5018a3fd41b383dd02aa04cc043401d801a02940628011000a0c24004818f024e013400e8843005209a472d402984ba396404c8da8803b05a47c54015821e0112008c011002a00ac00e80551ec10076015801d1dde11cc008830900121334014853a803b0c24004801d0ae6210c0c790eb0f8a19bc05a8ef8803b007406a80bf1bd900761cb80eb01aa063c021847100660c646e54015802a04ac0fc857908ae013c05b4015803a04ac103820b002a047c0318143025a014c06b8593064a0ecc12d87f70745007600a801c805705b40158015003a05b401580151272001c09581f9023e0ecc2bc8457012205ac05b40299caa0fc47b8400d9ad20ffc1ee851f001a13fc0d5400d861235a41ff83dd0a3e004c1a3903906d615c40d583d90a920344057400980723cac0148009001a15e400a81d6807300a4004800d0776001c25b80290012003401c8f770776001c1a18e611bea0a0c3a18109028e0f4c08d8f92807300f4014834300b500a677d8f6d001211a40064009805239840048f6d00f23e32004cefb0052398401c83e11f1a00240838f2a8013011c6fa803907c200a4730834b002a002407980830042001a023c0291cc203140c240398052398401c82b11bea03041ed8f87081e01ac14640399eee00e40238f6c807300e41a88df4807300a4730803900d2001a01cc0291cc2256c2138025002a2ba47c68f2b1f0e07041538160805300e40148f6c807303741a180071df60ac401c8df481bb00a47b682a51e5500a6014846d1be900a601480d51eed01e61f8834d00f20d5c0af8efa80f343ac0c740479eee00f4014c0791f0e00a42bf8511008d01e628880dd0a22116403c40dd827237d205ec575017900e601c83bb001900e606e8f7700723e1c07a8f6d073201bc0ce40398382051c7c9814d04ca14340ba80390e85037601480dd1f0e02740c78ff902420a04730871b1ed90376047857f1eda057c0378029033a0e5408a405b81ba001c0708df500b60422070c00700de037400f80ff128e003202dc02900b6)) (q (ReplayFast.packedGroup 5 0x8c0048309007600d4700403b800e008c0048015000608e479d40378046013c71a804f061239c40c787c5013a3fe4128866f1cd9000673680011d81008e00484451f29008600d8007031e00841978dbc804301fc0018005024e1d140db83bb1c4e027c762401b800e000c0048021004600dc01d8f951e5e35346a5801a8077000c25b8e0118ee31cc6ef801b831e054400d40378042117c0118037007612dc0a48e6309920144086403b80460c2401b80891c1500de03a80df079d00d670582511b9d008e0048021004611a4005402380460c240c787c510821c0c7804023829e002a010c0090042037c011402980da0bca011c445009e39da010c0091c260c2470f8dd504a237f470d8081068636ca00dc48f0f3a1f145d3837b110e119425184350a1613841d240178156001a008c031000d00260038003000a0024184801102f60024008817101f2001c07780e5002e17f405e83c70c36049c0c387451b46027c6e04017801203e4003800b004e061c09281b1036e33c402c8dbe8023002c00380090022005c22c80f1000e02740c781871ff21f143378dba802f00240088017001603bc00d85fd031e009c3e28406803700440038325058a063c87587c5005219bc7124017800e002c004830901f6004400b845901e23afc76d80851c5d005e003830901e2061c6e34011861204ec06f8100801b0b141424009801600240038003000a003400880170c020c9416280210036008c014c4cd0a02034a011c0070646063c0c3902d21d6008c06f866f1cc5006e00380c5013602b40a0821300350086003830900423e74062809b1c1639c412e845a804311cc0c44017800e0c2400b8323031e061c81690eb1c1619bc0628f9c802f005c010802901be398c019c4cd02b100a60038323031e061c81690eb004719bc6fb4021800e031404d801b85b236b200bc421000e07fc035814b002e03147048e07099a00ec0824017899a005c16283250bfa05647cc401783160e847cd4011800e063c0c390eb0f8a381433780c51f2d00360038009061200340788ec6801b001c0058003000a0024078809d019e40b47fc818f1d8a19bc2108eb9030215d4014825d1c4d002600680090016001c001803506e60c240c9801b00420c1c01185fd064a0b2c0088017015e14fc2a083e107ee1204019803700ba0824200827500a60adc3164037809a37140208dfc806704d40034023801a008400d80090016001c001803506e6064c04e8023201e3f4c26f803300ba07e441f80cc8067033c816809d1ff200ca010c01b001a00240038003006a0dcc00580df004202740678023201e3fe48168fd309be) (q (ReplayFast.packedGroup 4 0x9941d8802f001a3e92007c01d000a000400b800f1d7637e400f80cb095e03da007c01d000a00041848017001e007c06580e6801f36ec23d8dfe800b00040b78001001e00040038003000a24e40098461000e00242228015024e38346d78e0f0e8a0f42007c0b10012126c07b4001801e00642fe8009000e000c002800101de006c0088ec906123b4401580b51d9d006e25680008033003c00580070006001400c82670072063a00cc0ef004d003e00c8007001e000200cc019000e002406f84b7002e00fc05440198002006418480170012006c6ff8df9005236aa00dc0090036001c2548601000e0c240018ddf1c2a37447078011084238341fe8e1080330d0c0048309002e37fc17c8df8802f007400480170032037c1848021088a013c73c4021895600cc0278e368033063c074807f0935005e004818f0f8a0c240058703099a132c70a400f830e005a000c007000600141848019068e0024011800f1fda00047d983bb1d8d000600c8023001e0d1c7f6802d0012063c018800105be0cbc0108ec28003063c00c8347027a0002018c0190046003c1a38fed0012001c04b80311d8213bc7d84031800e0064011800f068e3fb40c780970c020cbc0188ec28047002400a80f700e6380200cc0370012008c01a80190076002c234813c806b) (ReplayFast.packedGroup 1 0x9000a005c2228fa1088a005c0028001001e009400380031e5e0c247d380151bf2032c732800b024e1d14210809f03fe3e8c0db81771f3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32119 : (runProg 6 (evenMask 217) (s32119,get4 s32119 0) p32119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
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
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [15] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h41 h50 h51 h55 h57 h69 h74 h75 h77 h85 h89 h105 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u75 (R u65 Z446 65) 75) 89)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have good : Claims4 f s32119 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3827,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1116 u21 21),Z5122,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1959,Z5829,Z1959,Z1959⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6848,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R Z269 u2 2),Z4153,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R Z1385 u11 11),Z5332,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R (R Z2184 u74 74) u105 105),Z6022,(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3109,(R Z7028 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u75 Z548 75),Z4665,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1579 32),Z5529,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2387 112),(R Z6221 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3337,(R Z7257 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z924,Z4903,Z924,Z924⟩,⟨Z1798,Z5727,Z1798,Z1798⟩,⟨(R u113 Z2605 113),Z6661,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3617,Z7611,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3863,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u85 Z1177 85),Z5164,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2004,Z5852,Z2004,Z2004⟩,⟨Z2988,Z6887,Z2988,Z2988⟩⟩,⟨⟨(R Z298 u69 69),Z4277,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1419 32),Z5374,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),Z6072,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3158,(R Z7090 u118 118),Z3158,Z3158⟩⟩,⟨⟨(R u13 Z621 13),Z4720,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u32 Z1633 32),Z5562,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2430 112),(R Z6384 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3418,Z7493,Z3418,Z3418⟩⟩,⟨⟨Z969,Z4929,Z969,Z969⟩,⟨Z1839,Z5760,Z1839,Z1839⟩,⟨Z2670,Z6712,Z2670,Z2670⟩,⟨Z3654,(R Z7743 u118 118),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z174,Z3885,Z174,Z174⟩,⟨(R u96 Z1229 96),Z5224,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),Z5869,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6916 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z345,Z4429,Z345,Z345⟩,⟨(R u96 Z1457 96),Z5407,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2287 112),Z6116,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u55 Z3226 55),Z7137,(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4767,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1656 96),Z5585,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2473 112),Z6444,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3491,Z7536,Z3491,Z3491⟩⟩,⟨⟨Z1005,Z5014,Z1005,Z1005⟩,⟨Z1871,Z5784,Z1871,Z1871⟩,⟨(R u49 Z2698 49),(R Z6743 u118 118),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3701,(R Z7811 u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z190,Z4029,Z190,Z190⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5265,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R Z5964 u74 74),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,⟨Z3074,Z6970,Z3074,Z3074⟩⟩,⟨⟨Z391,Z4573,Z391,Z391⟩,⟨(R u32 Z1535 32),Z5477,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),Z6166,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7205 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4828,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1753,Z5658,Z1753,Z1753⟩,⟨(R u113 Z2506 113),Z6568,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3533,Z7588,Z3533,Z3533⟩⟩,⟨⟨Z1036,Z5070,Z1036,Z1036⟩,⟨Z1924,Z5808,Z1924,Z1924⟩,⟨(R u55 Z2807 55),Z6800,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3832,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u85 Z1124 85),Z5139,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1974 u118 118),Z5833,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2959,Z6854,Z2959,Z2959⟩⟩,⟨⟨Z285,Z4173,Z285,Z285⟩,⟨(R u89 Z1390 89),Z5336,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2188 u74 74),Z6030,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3119,Z7036,Z3119,Z3119⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4681,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1599 96),Z5543,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2402 48),(R Z6230 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3357,(R Z7269 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R Z930 u81 81),Z4911,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1810,Z5738,Z1810,Z1810⟩,⟨(R Z2626 u119 119),Z6672,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3632,(R Z7624 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3867,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R Z1199 u119 119),Z5185,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2018,Z5857,Z2018,Z2018⟩,⟨Z2993,Z6893,Z2993,Z2993⟩⟩,⟨⟨Z303,Z4333,Z303,Z303⟩,⟨(R u32 Z1426 32),Z5381,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),Z6089,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3175,Z7097,Z3175,Z3175⟩⟩,⟨⟨(R u13 Z632 13),Z4734,(R u13 Z632 13),(R u13 Z632 13)⟩,⟨(R u96 Z1644 96),Z5568,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2434 112),Z6400,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3436,Z7499,Z3436,Z3436⟩⟩,⟨⟨(R Z984 u81 81),Z4941,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1846,Z5770,Z1846,Z1846⟩,⟨Z2674,Z6718,Z2674,Z2674⟩,⟨Z3661,(R Z7754 u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z178,Z3970,Z178,Z178⟩,⟨(R u96 Z1238 96),Z5237,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),Z5874,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3035,Z6951,Z3035,Z3035⟩⟩,⟨⟨(R Z349 u69 69),Z4493,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5411,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u41 Z2312 41),Z6130,(R u41 Z2312 41),(R u41 Z2312 41)⟩,⟨(R Z3259 u119 119),Z7146,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z724,Z4774,Z724,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5610,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2477 112),Z6536,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3500,(R Z7541 u118 118),Z3500,Z3500⟩⟩,⟨⟨Z1015,Z5053,Z1015,Z1015⟩,⟨Z1880,Z5788,Z1880,Z1880⟩,⟨Z2749,(R Z6750 u74 74),Z2749,Z2749⟩,⟨Z3708,(R Z7848 u118 118),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4049,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1328 u25 25),Z5280,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u41 Z2138 41),Z5980,(R u41 Z2138 41),(R u41 Z2138 41)⟩,⟨Z3080,(R Z6996 u118 118),Z3080,Z3080⟩⟩,⟨⟨Z405,Z4601,Z405,Z405⟩,⟨(R u96 Z1549 96),Z5482,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2359 48),(R Z6182 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3320,(R Z7213 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4854,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1759,Z5684,Z1759,Z1759⟩,⟨(R u113 Z2513 113),Z6592,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3542,Z7594,Z3542,Z3542⟩⟩,⟨⟨Z1040,Z5078,Z1040,Z1040⟩,⟨Z1931,Z5813,Z1931,Z1931⟩,⟨Z2840,Z6808,Z2840,Z2840⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1133,Z5145,Z1133,Z1133⟩,⟨(R u55 Z1980 55),Z5837,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6860,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z289,Z4212,Z289,Z289⟩,⟨(R u89 Z1399 89),Z5342,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u75 Z2224 75),Z6048,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3130 u57 57),(R Z7050 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z580,Z4696,Z580,Z580⟩,⟨(R u96 Z1604 96),Z5554,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2406 48),Z6351,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3380,(R Z7280 u74 74),Z3380,Z3380⟩⟩,⟨⟨(R Z934 u81 81),Z4920,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1815,Z5744,Z1815,Z1815⟩,⟨Z2647,(R Z6684 u118 118),Z2647,Z2647⟩,⟨Z3639,Z7631,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z159,Z3871,Z159,Z159⟩,⟨(R u32 Z1209 32),Z5192,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2028 u119 119),Z5861,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2997,(R Z6904 u74 74),Z2997,Z2997⟩⟩,⟨⟨Z310,Z4361,Z310,Z310⟩,⟨(R u96 Z1440 96),Z5391,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2273 112),Z6096,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3184,(R Z7102 u118 118),Z3184,Z3184⟩⟩,⟨⟨(R u13 (R Z644 u9 9) 13),Z4751,(R u13 (R Z644 u9 9) 13),(R u13 (R Z644 u9 9) 13)⟩,⟨(R u96 Z1648 96),Z5574,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2457 48),Z6416,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3447,Z7525,Z3447,Z3447⟩⟩,⟨⟨Z989,Z4957,Z989,Z989⟩,⟨Z1854,Z5775,Z1854,Z1854⟩,⟨Z2678,(R Z6726 u118 118),Z2678,Z2678⟩,⟨Z3668,Z7770,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z182,Z3981,Z182,Z182⟩,⟨(R u96 Z1247 96),Z5257,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),(R Z5934 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3046,Z6958,Z3046,Z3046⟩⟩,⟨⟨Z354,Z4512,Z354,Z354⟩,⟨(R u32 Z1521 32),Z5415,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2329,Z6137,Z2329,Z2329⟩,⟨Z3264,Z7151,Z3264,Z3264⟩⟩,⟨⟨(R Z749 u11 11),Z4779,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5634,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2481 112),Z6548,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3508,(R Z7552 u118 118),Z3508,Z3508⟩⟩,⟨⟨Z1019,Z5060,Z1019,Z1019⟩,⟨(R Z1894 u33 33),Z5794,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R Z2756 u50 50),(R Z6756 u74 74),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4092,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u89 Z1337 89),Z5303,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u41 Z2144 41),Z5996,(R u41 Z2144 41),(R u41 Z2144 41)⟩,⟨Z3093,Z7008,Z3093,Z3093⟩⟩,⟨⟨Z478,Z4617,Z478,Z478⟩,⟨(R u96 Z1560 96),Z5499,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2363 48),(R Z6196 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3324,(R Z7219 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R Z905 u50 50),Z4874,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1763,Z5699,Z1763,Z1763⟩,⟨(R u113 Z2551 113),Z6608,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3574,(R Z7600 u118 118),Z3574,Z3574⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5091,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1943,Z5819,Z1943,Z1943⟩,⟨Z2866,Z6815,Z2866,Z2866⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3859,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u55 Z1167 55),Z5150,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u55 Z1991 55),Z5847,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z2983,(R Z6875 u118 118),Z2983,Z2983⟩⟩,⟨⟨(R Z294 u69 69),Z4233,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u75 Z1406 75),Z5363,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u75 Z2235 75),Z6062,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3153 u117 117),Z7085,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u75 Z599 75),Z4708,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1608 96),Z5558,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),Z6366,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3397,(R (R Z7286 u74 74) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4924,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1822,Z5752,Z1822,Z1822⟩,⟨(R (R Z2651 u50 50) u51 51),Z6704,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3645,Z7738,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3878,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1216 32),Z5201,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2039 48),Z5865,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3006,(R Z6911 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z333,Z4405,Z333,Z333⟩,⟨(R u96 Z1450 96),Z5400,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2280 112),(R Z6104 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3210 u118 118),Z7128,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u13 Z678 13),Z4757,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u96 Z1652 96),Z5581,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2466 48),(R Z6432 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3462,Z7530,Z3462,Z3462⟩⟩,⟨⟨Z996,Z4981,Z996,Z996⟩,⟨Z1865,Z5779,Z1865,Z1865⟩,⟨(R u49 Z2686 49),Z6735,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3677,(R Z7803 u118 118),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z186,Z3993,Z186,Z186⟩,⟨(R u89 Z1293 89),Z5261,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u112 Z2074 112),Z5956,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3050,Z6965,Z3050,Z3050⟩⟩,⟨⟨Z377,Z4536,Z377,Z377⟩,⟨(R u32 Z1531 32),Z5459,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2344 u77 77) u105 105),(R Z6150 u118 118),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7165 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4794,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1749,Z5646,Z1749,Z1749⟩,⟨(R u112 Z2485 112),Z6558,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3514,(R Z7558 u118 118),Z3514,Z3514⟩⟩,⟨⟨Z1028,Z5066,Z1028,Z1028⟩,⟨(R Z1919 u69 69),Z5801,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u55 Z2790 55),Z6793,(R u55 Z2790 55),(R u55 Z2790 55)⟩,Z3764⟩⟩,⟨⟨⟨Z262,Z4124,Z262,Z262⟩,⟨(R Z1359 u74 74),Z5309,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2162,Z6000,Z2162,Z2162⟩,⟨Z3104,Z7015,Z3104,Z3104⟩⟩,⟨⟨(R u75 Z544 75),Z4633,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1575 32),Z5508,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2377 112),(R Z6204 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3328,(R Z7225 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z920,Z4889,Z920,Z920⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5712,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2558 113),Z6624,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3613,Z7606,Z3613,Z3613⟩⟩,⟨⟨Z1095,Z5104,Z1095,Z1095⟩,⟨Z1951,Z5825,Z1951,Z1951⟩,⟨(R u113 Z2921 113),Z6840,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3828,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R Z1119 u21 21),Z5127,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z1971 u118 118),Z5830,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6850,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R Z270 u2 2),Z4161,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R (R Z1386 u11 11) u25 25),Z5333,(R (R Z1386 u11 11) u25 25),(R (R Z1386 u11 11) u25 25)⟩,⟨(R (R Z2185 u74 74) u105 105),Z6024,(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3113,(R Z7029 u118 118),Z3113,Z3113⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4669,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1580 32),Z5537,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2388 112),(R Z6222 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3339,(R Z7259 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z925,Z4904,Z925,Z925⟩,⟨Z1799,Z5730,Z1799,Z1799⟩,⟨(R u113 Z2615 113),Z6664,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3618,(R Z7618 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1185 85),Z5173,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2007,Z5854,Z2007,Z2007⟩,⟨Z2989,Z6888,Z2989,Z2989⟩⟩,⟨⟨Z299,Z4285,Z299,Z299⟩,⟨(R u32 Z1420 32),Z5375,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2253 48),Z6080,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3163,Z7092,Z3163,Z3163⟩⟩,⟨⟨(R u13 Z622 13),Z4725,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u32 Z1636 32),Z5563,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2431 112),Z6392,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3420,Z7495,Z3420,Z3420⟩⟩,⟨⟨Z971,Z4932,Z971,Z971⟩,⟨Z1843,Z5764,Z1843,Z1843⟩,⟨Z2671,Z6713,Z2671,Z2671⟩,⟨Z3656,Z7745,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z175,Z3886,Z175,Z175⟩,⟨(R u96 Z1232 96),Z5228,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),Z5870,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3028,Z6946,Z3028,Z3028⟩⟩,⟨⟨Z346,Z4441,Z346,Z346⟩,⟨(R u96 Z1458 96),Z5408,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2295,Z6118,Z2295,Z2295⟩,⟨(R u55 Z3228 55),Z7139,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4768,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1657 96),Z5586,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2474 112),Z6446,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3495,Z7537,Z3495,Z3495⟩⟩,⟨⟨Z1010,Z5026,Z1010,Z1010⟩,⟨Z1873,Z5785,Z1873,Z1873⟩,⟨Z2736,Z6745,Z2736,Z2736⟩,⟨Z3703,(R Z7834 u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z191,Z4033,Z191,Z191⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5266,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),Z5973,(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,⟨Z3075,Z6992,Z3075,Z3075⟩⟩,⟨⟨Z400,Z4577,Z400,Z400⟩,⟨(R u96 Z1546 96),Z5478,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),Z6168,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3317,(R Z7206 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4839,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1755,Z5671,Z1755,Z1755⟩,⟨(R u113 Z2508 113),Z6572,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3536,Z7589,Z3536,Z3536⟩⟩,⟨⟨Z1037,Z5071,Z1037,Z1037⟩,⟨Z1925,Z5809,Z1925,Z1925⟩,⟨(R u55 (R Z2809 u51 51) 55),(R Z6801 u118 118),(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3842,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1126 85),Z5141,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1975 u118 118),Z5834,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2962,Z6855,Z2962,Z2962⟩⟩,⟨⟨Z286,Z4181,Z286,Z286⟩,⟨(R u75 Z1394 75),Z5337,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2189,(R Z6034 u74 74),Z2189,Z2189⟩,⟨Z3120,(R Z7039 u74 74),Z3120,Z3120⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4685,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1600 96),Z5547,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2403 48),(R Z6232 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3359,(R Z7270 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R Z931 u81 81),Z4913,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1812,Z5741,Z1812,Z1812⟩,⟨Z2628,(R Z6677 u118 118),Z2628,Z2628⟩,⟨Z3633,(R Z7625 u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1201,Z5186,Z1201,Z1201⟩,⟨(R Z2024 u119 119),Z5858,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2994,Z6895,Z2994,Z2994⟩⟩,⟨⟨Z304,Z4341,Z304,Z304⟩,⟨(R u32 Z1430 32),Z5386,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2260 48),Z6090,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3176,Z7098,Z3176,Z3176⟩⟩,⟨⟨(R u13 Z634 13),Z4740,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u96 Z1645 96),Z5570,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2435 112),Z6410,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3437,Z7500,Z3437,Z3437⟩⟩,⟨⟨(R Z985 u81 81),Z4942,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1847,Z5771,Z1847,Z1847⟩,⟨Z2675,Z6721,Z2675,Z2675⟩,⟨Z3663,Z7756,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z179,Z3973,Z179,Z179⟩,⟨(R u96 Z1241 96),Z5242,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),(R Z5887 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3042,Z6953,Z3042,Z3042⟩⟩,⟨⟨(R Z350 u69 69),Z4497,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5412,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u41 (R u13 Z2313 13) 41),Z6132,(R u41 (R u13 Z2313 13) 41),(R u41 (R u13 Z2313 13) 41)⟩,⟨Z3260,(R Z7147 u118 118),Z3260,Z3260⟩⟩,⟨⟨(R u13 Z738 13),Z4776,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5615,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2478 112),Z6537,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3503,Z7543,Z3503,Z3503⟩⟩,⟨⟨Z1016,Z5056,Z1016,Z1016⟩,⟨Z1881,Z5789,Z1881,Z1881⟩,⟨Z2750,(R Z6751 u74 74),Z2750,Z2750⟩,Z3756⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z4052,(R u13 (R u1 Z199 1) 13),(R u13 (R u1 Z199 1) 13)⟩,⟨(R Z1329 u25 25),Z5283,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u41 Z2139 41),Z5990,(R u41 Z2139 41),(R u41 Z2139 41)⟩,⟨Z3086,Z6999,Z3086,Z3086⟩⟩,⟨⟨Z471,Z4605,Z471,Z471⟩,⟨(R u96 Z1556 96),Z5489,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),(R Z6184 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3321,(R Z7214 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4859,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1760,Z5686,Z1760,Z1760⟩,⟨(R u113 Z2518 113),Z6596,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3564,Z7595,Z3564,Z3564⟩⟩,⟨⟨Z1041,Z5081,Z1041,Z1041⟩,⟨Z1934,Z5814,Z1934,Z1934⟩,⟨(R u55 Z2841 55),Z6810,(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3855,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1138,Z5146,Z1138,Z1138⟩,⟨(R u55 Z1983 55),Z5843,(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6861,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z290,Z4221,Z290,Z290⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5351,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2232,Z6049,Z2232,Z2232⟩,⟨(R Z3131 u57 57),(R Z7051 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z588 u11 11),Z4697,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1605 96),Z5555,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2407 48),Z6352,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3384,(R Z7281 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z936,Z4921,Z936,Z936⟩,⟨Z1817,Z5745,Z1817,Z1817⟩,⟨Z2648,(R Z6686 u118 118),Z2648,Z2648⟩,⟨Z3641,Z7632,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z160,Z3874,Z160,Z160⟩,⟨(R u32 Z1210 32),Z5194,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2032 48),Z5862,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2998,(R Z6907 u74 74),Z2998,Z2998⟩⟩,⟨⟨Z320,Z4385,Z320,Z320⟩,⟨(R u96 Z1444 96),Z5393,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2274 112),Z6098,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3206 u118 118),Z7104,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z671,Z4752,Z671,Z671⟩,⟨(R u96 Z1649 96),Z5576,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2461 48),Z6420,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3452,(R Z7526 u118 118),Z3452,Z3452⟩⟩,⟨⟨Z991,Z4969,Z991,Z991⟩,⟨Z1856,Z5776,Z1856,Z1856⟩,⟨Z2679,Z6729,Z2679,Z2679⟩,⟨Z3670,Z7775,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z183,Z3984,Z183,Z183⟩,⟨(R u89 Z1281 89),Z5258,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2070 112),Z5942,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3047,Z6961,Z3047,Z3047⟩⟩,⟨⟨Z356,Z4525,Z356,Z356⟩,⟨(R u32 Z1522 32),Z5416,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2335,Z6140,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7158 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u75 Z768 75),Z4785,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5636,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R Z6549 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3509,Z7554,Z3509,Z3509⟩⟩,⟨⟨Z1024,Z5061,Z1024,Z1024⟩,⟨(R Z1896 u33 33),Z5795,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R Z2757 u50 50),(R Z6758 u74 74),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3761⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),Z4093,(R u13 (R u1 Z212 1) 13),(R u13 (R u1 Z212 1) 13)⟩,⟨(R u89 Z1338 89),Z5304,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u41 Z2145 41),Z5997,(R u41 Z2145 41),(R u41 Z2145 41)⟩,⟨Z3100,(R Z7011 u118 118),Z3100,Z3100⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4620,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1561 96),Z5501,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2364 48),(R Z6198 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3325,(R Z7221 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4875,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1765,Z5704,Z1765,Z1765⟩,⟨(R u113 Z2552 113),(R Z6609 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3575,Z7602,Z3575,Z3575⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5092,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1946,Z5820,Z1946,Z1946⟩,⟨(R (R Z2888 u118 118) u119 119),Z6816,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3860,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u55 Z1168 55),Z5152,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u55 Z1993 55),Z5848,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2984,(R Z6876 u118 118),Z2984,Z2984⟩⟩,⟨⟨(R Z295 u69 69),Z4236,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1413,Z5368,Z1413,Z1413⟩,⟨(R Z2236 u105 105),Z6064,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R Z3155 u117 117),Z7086,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u75 Z600 75),Z4709,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1627 32),Z5559,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2411 48),Z6372,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3399,(R Z7291 u74 74),Z3399,Z3399⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4926,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1824,Z5757,Z1824,Z1824⟩,⟨(R (R Z2652 u50 50) u51 51),Z6705,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3647,Z7739,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3879,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1218 32),Z5203,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2041 48),Z5866,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3009,(R (R Z6912 u74 74) u118 118),Z3009,Z3009⟩⟩,⟨⟨Z334,Z4409,Z334,Z334⟩,⟨(R u96 Z1451 96),Z5402,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2281 112),Z6113,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3211,Z7129,Z3211,Z3211⟩⟩,⟨⟨(R u13 Z679 13),Z4758,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u96 Z1653 96),Z5582,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2467 48),Z6438,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3465,Z7531,Z3465,Z3465⟩⟩,⟨⟨Z999,Z5001,Z999,Z999⟩,⟨Z1866,Z5780,Z1866,Z1866⟩,⟨(R u49 Z2687 49),Z6738,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3694,Z7805,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z187,Z4009,Z187,Z187⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5262,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2076 112),Z5958,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3051,(R Z6966 u118 118),Z3051,Z3051⟩⟩,⟨⟨Z378,Z4549,Z378,Z378⟩,⟨(R u32 Z1532 32),Z5464,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2345 u77 77),Z6160,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7166 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4803,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1750,Z5648,Z1750,Z1750⟩,⟨(R u112 Z2487 112),Z6560,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3515,(R Z7559 u118 118),Z3515,Z3515⟩⟩,⟨⟨Z1029,Z5067,Z1029,Z1029⟩,⟨(R (R Z1920 u69 69) u117 117),Z5803,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u55 Z2795 55),Z6796,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3765⟩⟩,⟨⟨⟨Z263,Z4133,Z263,Z263⟩,⟨Z1360,Z5318,Z1360,Z1360⟩,⟨Z2176,Z6008,Z2176,Z2176⟩,⟨Z3105,(R Z7022 u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u75 Z545 75),Z4645,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1576 32),Z5511,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2378 112),(R Z6212 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3331,(R Z7226 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z921,Z4900,Z921,Z921⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5713,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R Z2574 u118 118),Z6626,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3614,(R Z7607 u118 118),Z3614,Z3614⟩⟩,⟨⟨Z1112,Z5105,Z1112,Z1112⟩,⟨Z1954,Z5826,Z1954,Z1954⟩,⟨(R u113 Z2924 113),Z6845,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1121,Z5137,Z1121,Z1121⟩,⟨Z1972,Z5831,Z1972,Z1972⟩,⟨Z2946,(R Z6851 u118 118),Z2946,Z2946⟩⟩,⟨⟨(R Z272 u2 2),Z4169,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u89 Z1388 89),Z5334,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R (R Z2186 u74 74) u105 105),Z6026,(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,⟨Z3114,(R Z7030 u118 118),Z3114,Z3114⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4673,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1581 32),Z5540,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2389 112),(R Z6224 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3351,(R Z7262 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z926,Z4905,Z926,Z926⟩,⟨Z1808,Z5731,Z1808,Z1808⟩,⟨(R u113 Z2616 113),Z6668,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3619,Z7620,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3865,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1186 85),Z5183,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2014,Z5855,Z2014,Z2014⟩,⟨Z2990,Z6891,Z2990,Z2990⟩⟩,⟨⟨Z300,Z4293,Z300,Z300⟩,⟨(R u32 Z1424 32),Z5376,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2254 48),(R Z6081 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3166,Z7093,Z3166,Z3166⟩⟩,⟨⟨(R u13 Z627 13),Z4732,(R u13 Z627 13),(R u13 Z627 13)⟩,⟨(R u32 Z1642 32),Z5564,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2432 112),Z6396,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3433,(R Z7496 u118 118),Z3433,Z3433⟩⟩,⟨⟨Z980,Z4934,Z980,Z980⟩,⟨Z1844,Z5765,Z1844,Z1844⟩,⟨Z2672,(R Z6714 u74 74),Z2672,Z2672⟩,⟨Z3658,Z7746,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z176,Z3902,Z176,Z176⟩,⟨(R u96 Z1235 96),Z5230,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),Z5871,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3031,Z6949,Z3031,Z3031⟩⟩,⟨⟨(R Z347 u69 69),Z4449,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1466,Z5409,Z1466,Z1466⟩,⟨Z2303,Z6119,Z2303,Z2303⟩,⟨(R u55 Z3229 55),(R Z7140 u118 118),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R Z721 u77 77),Z4771,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1658 96),Z5597,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2475 112),Z6448,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3496,Z7538,Z3496,Z3496⟩⟩,⟨⟨Z1011,Z5028,Z1011,Z1011⟩,⟨Z1874,Z5786,Z1874,Z1874⟩,⟨Z2744,Z6746,Z2744,Z2744⟩,⟨Z3704,(R Z7836 u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z192,Z4041,Z192,Z192⟩,⟨Z1307,Z5267,Z1307,Z1307⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),Z5974,(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,⟨Z3077,Z6993,Z3077,Z3077⟩⟩,⟨⟨Z403,Z4581,Z403,Z403⟩,⟨(R u96 Z1547 96),Z5479,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),(R Z6178 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3318,(R Z7207 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4848,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1756,Z5679,Z1756,Z1756⟩,⟨(R u113 Z2509 113),Z6580,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3539,Z7591,Z3539,Z3539⟩⟩,⟨⟨Z1038,Z5072,Z1038,Z1038⟩,⟨Z1927,Z5811,Z1927,Z1927⟩,⟨(R u55 (R Z2810 u51 51) 55),Z6804,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3848,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1127 85),Z5143,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1976 u118 118),Z5835,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2965,Z6857,Z2965,Z2965⟩⟩,⟨⟨Z287,Z4185,Z287,Z287⟩,⟨(R u89 Z1397 89),Z5338,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u41 Z2200 41),(R Z6036 u74 74),(R u41 Z2200 41),(R u41 Z2200 41)⟩,⟨Z3121,(R Z7040 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z565,Z4689,Z565,Z565⟩,⟨(R u96 Z1602 96),Z5548,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2404 48),Z6349,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3372,(R Z7271 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R Z932 u81 81),Z4916,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1813,Z5742,Z1813,Z1813⟩,⟨Z2645,(R Z6680 u118 118),Z2645,Z2645⟩,⟨Z3635,(R Z7626 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,Z3869,Z141,Z141⟩,⟨(R u32 Z1203 32),Z5189,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2025,Z5859,Z2025,Z2025⟩,⟨Z2995,Z6899,Z2995,Z2995⟩⟩,⟨⟨Z308,Z4349,Z308,Z308⟩,⟨(R u32 Z1431 32),Z5388,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2261 48),Z6092,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3181,Z7099,Z3181,Z3181⟩⟩,⟨⟨(R u13 (R Z640 u9 9) 13),Z4741,(R u13 (R Z640 u9 9) 13),(R u13 (R Z640 u9 9) 13)⟩,⟨(R u96 Z1646 96),Z5571,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2436 112),Z6412,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3439,Z7522,Z3439,Z3439⟩⟩,⟨⟨(R Z986 u81 81),Z4945,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1848,Z5772,Z1848,Z1848⟩,⟨Z2676,Z6722,Z2676,Z2676⟩,⟨Z3665,(R Z7760 u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z180,Z3976,Z180,Z180⟩,⟨(R u96 Z1242 96),Z5247,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),Z5922,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3043,(R Z6954 u118 118),Z3043,Z3043⟩⟩,⟨⟨(R Z352 u69 69),Z4501,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5413,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u41 (R u13 Z2314 13) 41),Z6134,(R u41 (R u13 Z2314 13) 41),(R u41 (R u13 Z2314 13) 41)⟩,⟨(R Z3261 u119 119),Z7149,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u13 Z739 13),Z4777,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1712,Z5621,Z1712,Z1712⟩,⟨(R u112 Z2479 112),Z6539,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3505,Z7544,Z3505,Z3505⟩⟩,⟨⟨Z1017,Z5058,Z1017,Z1017⟩,⟨Z1891,Z5792,Z1891,Z1891⟩,⟨Z2754,(R Z6754 u74 74),Z2754,Z2754⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4064,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1333,Z5293,Z1333,Z1333⟩,⟨(R u41 Z2141 41),Z5992,(R u41 Z2141 41),(R u41 Z2141 41)⟩,⟨Z3087,Z7001,Z3087,Z3087⟩⟩,⟨⟨Z472,Z4609,Z472,Z472⟩,⟨(R u96 Z1557 96),Z5490,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),(R Z6193 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3322,(R Z7217 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z883,Z4861,Z883,Z883⟩,⟨Z1761,Z5692,Z1761,Z1761⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6598,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3566,Z7596,Z3566,Z3566⟩⟩,⟨⟨(R u85 Z1070 85),Z5083,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1936,Z5815,Z1936,Z1936⟩,⟨(R u55 Z2843 55),Z6812,(R u55 Z2843 55),(R u55 Z2843 55)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3856,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1147 u118 118),Z5147,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u55 Z1989 55),Z5845,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2976,Z6862,Z2976,Z2976⟩⟩,⟨⟨Z292,Z4225,Z292,Z292⟩,⟨(R u89 Z1401 89),Z5358,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u75 Z2233 75),Z6050,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3147,(R Z7052 u74 74),Z3147,Z3147⟩⟩,⟨⟨(R Z590 u11 11),Z4701,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1606 96),Z5556,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),Z6362,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3394,(R Z7282 u74 74),Z3394,Z3394⟩⟩,⟨⟨(R Z958 u51 51),Z4922,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1818,Z5746,Z1818,Z1818⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6688 u118 118),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3642,Z7733,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z161,Z3875,Z161,Z161⟩,⟨(R u32 Z1212 32),Z5197,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2035 48),Z5863,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2999,(R Z6908 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R Z323 u3 3),Z4389,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1445 96),Z5394,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2275 112),Z6100,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3207,Z7105,Z3207,Z3207⟩⟩,⟨⟨(R u13 Z676 13),Z4754,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u96 Z1650 96),Z5577,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2462 48),Z6426,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3454,Z7528,Z3454,Z3454⟩⟩,⟨⟨Z992,Z4971,Z992,Z992⟩,⟨Z1858,Z5777,Z1858,Z1858⟩,⟨Z2680,Z6730,Z2680,Z2680⟩,⟨Z3672,Z7784,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z184,Z3985,Z184,Z184⟩,⟨(R u89 Z1284 89),Z5259,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2071 112),Z5953,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3048,Z6962,Z3048,Z3048⟩⟩,⟨⟨Z359,Z4529,Z359,Z359⟩,⟨(R u32 Z1523 32),Z5417,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2342 u105 105),Z6146,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7160,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z774 u77 77),Z4788,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5637,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2483 112),(R Z6552 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3510,Z7555,Z3510,Z3510⟩⟩,⟨⟨Z1025,Z5062,Z1025,Z1025⟩,⟨(R Z1897 u33 33),Z5797,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R Z2759 u50 50),(R Z6762 u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3762⟩⟩,⟨⟨⟨Z247,Z4101,Z247,Z247⟩,⟨(R u89 Z1340 89),Z5305,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u41 Z2146 41),Z5998,(R u41 Z2146 41),(R u41 Z2146 41)⟩,⟨Z3101,Z7013,Z3101,Z3101⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4629,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1573 32),Z5503,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2375 112),(R Z6200 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3326,(R (R Z7222 u74 74) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4878,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1770,Z5706,Z1770,Z1770⟩,⟨(R u113 Z2556 113),(R Z6612 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3577,Z7603,Z3577,Z3577⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5097,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1948,Z5823,Z1948,Z1948⟩,⟨(R (R Z2890 u118 118) u119 119),Z6817,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1169 u21 21),Z5156,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u55 Z1994 55),Z5849,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z2985,(R Z6877 u118 118),Z2985,Z2985⟩⟩,⟨⟨(R Z296 u69 69),Z4237,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1414 32),Z5369,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2243 48),Z6066,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3156 u117 117),Z7087,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z617 u74 74),Z4713,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1628 32),Z5560,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2428 112),Z6380,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3412,Z7491,Z3412,Z3412⟩⟩,⟨⟨Z967,Z4927,Z967,Z967⟩,⟨Z1828,Z5758,Z1828,Z1828⟩,⟨Z2664,Z6708,Z2664,Z2664⟩,⟨Z3649,Z7740,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z172,Z3880,Z172,Z172⟩,⟨(R u32 Z1219 32),Z5211,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),Z5867,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3018,(R Z6914 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z336,Z4413,Z336,Z336⟩,⟨(R u96 Z1452 96),Z5404,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2285 112),Z6114,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u55 Z3222 55),Z7134,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z697,Z4760,Z697,Z697⟩,⟨(R u96 Z1654 96),Z5583,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2471 48),Z6440,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3488,Z7533,Z3488,Z3488⟩⟩,⟨⟨Z1001,Z5002,Z1001,Z1001⟩,⟨Z1869,Z5782,Z1869,Z1869⟩,⟨(R u55 (R u49 Z2692 49) 55),Z6739,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,⟨Z3697,Z7807,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z188,Z4017,Z188,Z188⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5263,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u41 Z2084 41),Z5960,(R u41 Z2084 41),(R u41 Z2084 41)⟩,⟨Z3052,Z6968,Z3052,Z3052⟩⟩,⟨⟨Z379,Z4553,Z379,Z379⟩,⟨(R u32 Z1533 32),Z5473,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2346 u77 77) u105 105),Z6162,(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7171,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4804,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1751,Z5649,Z1751,Z1751⟩,⟨(R u49 Z2501 49),Z6564,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3528,(R Z7560 u118 118),Z3528,Z3528⟩⟩,⟨⟨Z1030,Z5068,Z1030,Z1030⟩,⟨(R (R Z1922 u69 69) u117 117),Z5805,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u55 Z2796 55),Z6797,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3767⟩⟩,⟨⟨⟨Z267,Z4148,Z267,Z267⟩,⟨(R (R Z1381 u11 11) u25 25),Z5323,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨Z2179,(R Z6012 u118 118),Z2179,Z2179⟩,⟨Z3107,Z7024,Z3107,Z3107⟩⟩,⟨⟨(R u75 Z546 75),Z4657,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u32 Z1577 32),Z5513,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2385 112),(R (R Z6214 u74 74) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3333,(R Z7248 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z922,Z4901,Z922,Z922⟩,⟨Z1796,Z5720,Z1796,Z1796⟩,⟨(R u113 Z2603 113),Z6628,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3615,Z7609,Z3615,Z3615⟩⟩,⟨⟨Z1113,Z5107,Z1113,Z1113⟩,⟨Z1955,Z5827,Z1955,Z1955⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6846,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1122 85),Z5138,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1973 u118 118),Z5832,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2958,Z6853,Z2958,Z2958⟩⟩,⟨⟨Z284,Z4172,Z284,Z284⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5335,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R (R Z2187 u74 74) u105 105),Z6028,(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,⟨Z3115,Z7034,Z3115,Z3115⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4676,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1582 32),Z5541,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2390 112),(R Z6228 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3352,(R Z7266 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z927,Z4910,Z927,Z927⟩,⟨Z1809,Z5733,Z1809,Z1809⟩,⟨(R u113 Z2617 113),Z6670,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3620,Z7622,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3866,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u85 Z1188 85),Z5184,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2016,Z5856,Z2016,Z2016⟩,⟨Z2992,Z6892,Z2992,Z2992⟩⟩,⟨⟨Z302,Z4309,Z302,Z302⟩,⟨(R u32 Z1425 32),Z5377,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),(R Z6084 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3167,Z7094,Z3167,Z3167⟩⟩,⟨⟨(R u13 Z628 13),Z4733,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u96 Z1643 96),Z5565,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2433 112),Z6398,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3434,Z7498,Z3434,Z3434⟩⟩,⟨⟨(R Z983 u81 81),Z4935,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1845,Z5767,Z1845,Z1845⟩,⟨Z2673,Z6717,Z2673,Z2673⟩,⟨Z3660,Z7747,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z177,Z3954,Z177,Z177⟩,⟨(R u96 Z1236 96),Z5236,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2053,Z5872,Z2053,Z2053⟩,⟨Z3032,Z6950,Z3032,Z3032⟩⟩,⟨⟨(R Z348 u69 69),Z4461,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5410,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u41 (R u13 Z2308 13) 41),Z6120,(R u41 (R u13 Z2308 13) 41),(R u41 (R u13 Z2308 13) 41)⟩,⟨Z3234,Z7144,Z3234,Z3234⟩⟩,⟨⟨(R Z723 u74 74),Z4773,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5603,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2476 112),Z6534,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3498,Z7540,Z3498,Z3498⟩⟩,⟨⟨Z1014,Z5041,Z1014,Z1014⟩,⟨Z1879,Z5787,Z1879,Z1879⟩,⟨Z2748,Z6747,Z2748,Z2748⟩,⟨Z3706,Z7840,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z193,Z4045,Z193,Z193⟩,⟨Z1327,Z5272,Z1327,Z1327⟩,⟨Z2136,Z5978,Z2136,Z2136⟩,⟨Z3078,Z6995,Z3078,Z3078⟩⟩,⟨⟨Z404,Z4593,Z404,Z404⟩,⟨(R u96 Z1548 96),Z5480,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),(R Z6180 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3319,(R Z7209 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4849,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1757,Z5681,Z1757,Z1757⟩,⟨(R u113 Z2512 113),(R Z6584 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3540,(R Z7592 u118 118),Z3540,Z3540⟩⟩,⟨⟨Z1039,Z5077,Z1039,Z1039⟩,⟨Z1930,Z5812,Z1930,Z1930⟩,⟨(R u55 (R Z2813 u51 51) 55),Z6805,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3852,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1129 85),Z5144,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1977,Z5836,Z1977,Z1977⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6858 u118 118),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z288,Z4197,Z288,Z288⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5339,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u41 Z2203 41),Z6046,(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨Z3125,(R Z7045 u74 74),Z3125,Z3125⟩⟩,⟨⟨Z579,Z4693,Z579,Z579⟩,⟨(R u96 Z1603 96),Z5551,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2405 48),Z6350,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3375,(R (R Z7278 u74 74) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R Z933 u81 81),Z4917,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1814,Z5743,Z1814,Z1814⟩,⟨Z2646,(R Z6682 u118 118),Z2646,Z2646⟩,⟨Z3637,Z7630,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z158,Z3870,Z158,Z158⟩,⟨(R u32 Z1206 32),Z5191,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2027 u119 119),Z5860,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2996,Z6900,Z2996,Z2996⟩⟩,⟨⟨Z309,Z4353,Z309,Z309⟩,⟨(R u32 Z1432 32),Z5389,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2269 112),Z6094,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3182,Z7101,Z3182,Z3182⟩⟩,⟨⟨(R u13 (R Z643 u9 9) 13),Z4746,(R u13 (R Z643 u9 9) 13),(R u13 (R Z643 u9 9) 13)⟩,⟨(R u96 Z1647 96),Z5573,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2437 112),Z6414,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3445,Z7523,Z3445,Z3445⟩⟩,⟨⟨(R Z988 u81 81),Z4947,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1852,Z5774,Z1852,Z1852⟩,⟨Z2677,Z6723,Z2677,Z2677⟩,⟨Z3666,(R Z7762 u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z181,Z3977,Z181,Z181⟩,⟨(R u96 Z1245 96),Z5253,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),Z5930,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3045,Z6957,Z3045,Z3045⟩⟩,⟨⟨Z353,Z4509,Z353,Z353⟩,⟨(R u32 Z1520 32),Z5414,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u13 Z2315 13),Z6136,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨(R Z3262 u119 119),Z7150,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u13 Z740 13),Z4778,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨Z1723,Z5624,Z1723,Z1723⟩,⟨(R u112 Z2480 112),Z6540,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3506,Z7545,Z3506,Z3506⟩⟩,⟨⟨Z1018,Z5059,Z1018,Z1018⟩,⟨(R Z1892 u33 33),Z5793,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R Z2755 u50 50),(R Z6755 u74 74),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3759⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z4088,(R u13 (R u1 Z205 1) 13),(R u13 (R u1 Z205 1) 13)⟩,⟨(R u89 Z1335 89),Z5298,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u41 Z2142 41),Z5994,(R u41 Z2142 41),(R u41 Z2142 41)⟩,⟨Z3092,(R Z7004 u118 118),Z3092,Z3092⟩⟩,⟨⟨Z475,Z4613,Z475,Z475⟩,⟨(R u96 Z1559 96),Z5493,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2362 48),(R Z6194 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3323,(R Z7218 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z894,Z4873,Z894,Z894⟩,⟨Z1762,Z5698,Z1762,Z1762⟩,⟨(R u113 Z2550 113),Z6600,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3572,Z7597,Z3572,Z3572⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5087,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1941,Z5816,Z1941,Z1941⟩,⟨(R u55 Z2844 55),(R Z6813 u118 118),(R u55 Z2844 55),(R u55 Z2844 55)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3858,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1148,Z5148,Z1148,Z1148⟩,⟨Z1990,Z5846,Z1990,Z1990⟩,⟨Z2978,(R Z6869 u118 118),Z2978,Z2978⟩⟩,⟨⟨Z293,Z4228,Z293,Z293⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5362,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R u75 Z2234 75),Z6051,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R Z3152 u117 117),Z7082,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z591,Z4705,Z591,Z591⟩,⟨(R u96 Z1607 96),Z5557,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2409 48),Z6364,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3395,(R (R Z7284 u74 74) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4923,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1821,Z5747,Z1821,Z1821⟩,⟨(R (R Z2650 u50 50) u51 51),Z6702,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3644,(R Z7736 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3877,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u32 Z1215 32),Z5198,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2038 48),Z5864,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3005,(R Z6909 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z332,Z4401,Z332,Z332⟩,⟨(R u96 Z1446 96),Z5399,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2279 112),(R Z6102 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3208 u118 118),Z7106,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u13 Z677 13),Z4755,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u96 Z1651 96),Z5580,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2465 48),Z6428,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3460,Z7529,Z3460,Z3460⟩⟩,⟨⟨Z993,Z4972,Z993,Z993⟩,⟨Z1860,Z5778,Z1860,Z1860⟩,⟨(R u55 (R u49 Z2682 49) 55),Z6734,(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,⟨Z3675,(R Z7790 u118 118),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z185,Z3989,Z185,Z185⟩,⟨(R u89 Z1287 89),Z5260,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u112 Z2073 112),Z5954,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3049,Z6963,Z3049,Z3049⟩⟩,⟨⟨Z374,Z4533,Z374,Z374⟩,⟨(R u32 Z1530 32),Z5453,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2343 u77 77) u105 105),Z6148,(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7164 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z777,Z4792,Z777,Z777⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5644,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2484 112),Z6557,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3512,Z7556,Z3512,Z3512⟩⟩,⟨⟨Z1027,Z5063,Z1027,Z1027⟩,⟨Z1899,Z5798,Z1899,Z1899⟩,⟨(R u55 Z2789 55),(R Z6763 u74 74),(R u55 Z2789 55),(R u55 Z2789 55)⟩,Z3763⟩⟩,⟨⟨⟨Z261,Z4104,Z261,Z261⟩,⟨(R u89 Z1342 89),Z5306,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2156,Z5999,Z2156,Z2156⟩,⟨Z3103,Z7014,Z3103,Z3103⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4632,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1574 32),Z5505,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2376 112),(R Z6202 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3327,(R Z7224 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4888,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5707,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2557 113),Z6620,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3589,Z7604,Z3589,Z3589⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5101,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1950,Z5824,Z1950,Z1950⟩,⟨(R Z2892 u118 118),Z6839,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3862,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1175 85),Z5160,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u55 Z1996 55),Z5851,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2987,Z6883,Z2987,Z2987⟩⟩,⟨⟨(R Z297 u69 69),Z4249,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1418 32),Z5370,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2248 48),Z6068,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3157 u117 117),Z7089,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u13 Z620 13),Z4717,(R u13 Z620 13),(R u13 Z620 13)⟩,⟨(R u32 Z1629 32),Z5561,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2429 112),(R Z6381 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3417,Z7492,Z3417,Z3417⟩⟩,⟨⟨Z968,Z4928,Z968,Z968⟩,⟨Z1834,Z5759,Z1834,Z1834⟩,⟨Z2668,Z6710,Z2668,Z2668⟩,⟨Z3651,Z7742,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z173,Z3881,Z173,Z173⟩,⟨(R u32 Z1221 32),Z5217,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),Z5868,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6915 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z343,Z4417,Z343,Z343⟩,⟨(R u96 Z1456 96),Z5405,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2286 112),Z6115,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u55 Z3225 55),Z7136,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4763,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1655 96),Z5584,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2472 112),Z6442,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3489,(R Z7534 u118 118),Z3489,Z3489⟩⟩,⟨⟨Z1002,Z5007,Z1002,Z1002⟩,⟨Z1870,Z5783,Z1870,Z1870⟩,⟨(R u55 (R u49 Z2693 49) 55),Z6742,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,⟨Z3699,(R Z7809 u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z189,Z4021,Z189,Z189⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5264,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u41 (R (R Z2105 u9 9) u33 33) 41),(R Z5962 u74 74),(R u41 (R (R Z2105 u9 9) u33 33) 41),(R u41 (R (R Z2105 u9 9) u33 33) 41)⟩,⟨Z3054,Z6969,Z3054,Z3054⟩⟩,⟨⟨Z380,Z4572,Z380,Z380⟩,⟨(R u32 Z1534 32),Z5476,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2347 u77 77) u105 105),Z6164,(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7202 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4819,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1752,Z5652,Z1752,Z1752⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6566,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3531,Z7566,Z3531,Z3531⟩⟩,⟨⟨Z1031,Z5069,Z1031,Z1031⟩,⟨(R (R Z1923 u69 69) u117 117),Z5807,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u55 Z2797 55),Z6798,(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3769⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4149,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R Z1382 u25 25),Z5330,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R Z2183 u105 105),Z6020,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3108,Z7026,Z3108,Z3108⟩⟩,⟨⟨(R u75 Z547 75),Z4661,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u32 Z1578 32),Z5526,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2386 112),(R (R Z6216 u74 74) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3335,(R Z7249 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z923,Z4902,Z923,Z923⟩,⟨Z1797,Z5723,Z1797,Z1797⟩,⟨(R u113 Z2604 113),(R Z6656 u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3616,Z7610,Z3616,Z3616⟩⟩,⟨⟨Z1114,Z5117,Z1114,Z1114⟩,⟨Z1957,Z5828,Z1957,Z1957⟩,⟨(R u113 Z2930 113),Z6847,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32119 ok32119)
