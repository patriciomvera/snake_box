import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s29433 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1134996725959720976) (lf 90117) (lf 90117)) (node (lf 16174686381) (lf 7305541231908302716936) (lf 16174686381) (lf 16174686381)) (node (lf 8855378520966094717072) (lf 945838390623223830) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1144050661371822294)) (node (node (lf 96217938927759) (lf 918829992434565166) (lf 96217938927759) (lf 96217938927759)) (node (lf 138001528610971) (lf 7748524298456525225992) (lf 138001528610971) (lf 138001528610971)) (node (lf 9076798002144061472918) (lf 9076743924857162055706) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1056881)) (node (node (lf 102814874558603) (lf 1135023665269669972) (lf 102814874558603) (lf 102814874558603)) (node (lf 2105521) (lf 137448349024268) (lf 2105521) (lf 2105521)) (node (lf 6376087583) (lf 137452107366438) (lf 6376087583) (lf 6376087583)) (lf 3408169)) (node (node (lf 57727112241189) (lf 675616912134291468) (lf 57727112241189) (lf 57727112241189)) (node (lf 13826097290) (lf 945833992576614414) (lf 13826097290) (lf 13826097290)) (node (lf 16913105068) (lf 1108016363371151428) (lf 16913105068) (lf 16913105068)) (lf 3408225))) (node (node (node (lf 13490069641) (lf 1134996726765027356) (lf 13490069641) (lf 13490069641)) (node (lf 12685058213) (lf 9002650693891923230728) (lf 12685058213) (lf 12685058213)) (node (lf 51132995625029) (lf 9076743922658138800150) (lf 51132995625029) (lf 51132995625029)) (lf 9445854497302006923448)) (node (node (lf 114908697059465) (lf 981883685752750132) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685107381) (lf 5534662810227242549260) (lf 12685107381) (lf 12685107381)) (node (lf 16711885001) (lf 1107975676205776932) (lf 16711885001) (lf 16711885001)) (lf 3416479)) (node (node (lf 103914386186381) (lf 5829873768000938803216) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 1071965572361142284) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 134156391448614) (lf 17114587295) (lf 17114587295)) (lf 3350935)) (node (node (lf 1044936280432255112) (lf 84664945745946) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1679501) (lf 8560172033800502018062) (lf 1679501) (lf 1679501)) (node (lf 16175194321) (lf 1126035160061362246) (lf 16175194321) (lf 16175194321)) (lf 3539313))) (node (node (node (lf 1269899) (lf 1134996726899245086) (lf 1269899) (lf 1269899)) (node (lf 65424633159703) (lf 738665108229881864) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443416773) (lf 8560027925209495666714) (lf 16443416773) (lf 16443416773)) (lf 1711438235534524508)) (node (node (lf 152835740385303) (lf 918836589504331834) (lf 152835740385303) (lf 152835740385303)) (node (lf 8523341879) (lf 7305586270103599759372) (lf 8523341879) (lf 8523341879)) (node (lf 14967070875) (lf 1071965573971755044) (lf 14967070875) (lf 14967070875)) (lf 3457297)) (node (node (lf 122606218076303) (lf 7379409283991684235292) (lf 122606218076303) (lf 122606218076303)) (node (lf 57730333745223) (lf 1126035156169048076) (lf 57730333745223) (lf 57730333745223)) (node (lf 1777873) (lf 1098987168514752562) (lf 1777873) (lf 1777873)) (lf 3293511)) (node (node (lf 11879686285) (lf 15972220961) (lf 11879686285) (lf 11879686285)) (node (lf 14966972615) (lf 9003056021156922195982) (lf 14966972615) (lf 14966972615)) (lf 2007157) (lf 3187075))) (node (node (node (lf 112711552966797) (lf 1144006675268616232) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639145) (lf 1098953083654029320) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415303) (lf 1098962979258777626) (lf 135804250415303) (lf 135804250415303)) (lf 140204578889951)) (node (node (lf 1777801) (lf 954875282128011340) (lf 1777801) (lf 1777801)) (node (lf 516145) (lf 738667307253137420) (lf 516145) (lf 516145)) (node (lf 8389369885) (lf 1126034058268016676) (lf 8389369885) (lf 8389369885)) (lf 3359007)) (node (node (lf 29140078338053) (lf 7896044228741662457902) (lf 29140078338053) (lf 29140078338053)) (node (lf 128107132035269) (lf 9002704740385986658318) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803241) (lf 137455328985138) (lf 136905372803241) (lf 136905372803241)) (lf 3277139)) (node (node (lf 1450033) (lf 1107994367903711265) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 738672805616582678) (lf 5436448841) (lf 5436448841)) (lf 1135041812513849524) (lf 734172510832263184)))) (node (node (node (node (lf 872488965) (lf 774708756574732316) (lf 872488965) (lf 872488965)) (node (lf 32439284441139) (lf 9002641686692668473352) (lf 32439284441139) (lf 32439284441139)) (node (lf 185823237144659) (lf 137449020211222) (lf 185823237144659) (lf 185823237144659)) (lf 1144050111280234678)) (node (node (lf 783713206245908618) (lf 981880387217866798) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 137451705688218) (lf 1126008767621152776) (lf 137451705688218) (lf 137451705688218)) (node (lf 5973401673) (lf 1126027460527063066) (lf 5973401673) (lf 5973401673)) (lf 2105585)) (node (node (lf 837756402579759242) (lf 1117010366271782998) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 42336097181701) (lf 1044912086343630860) (lf 42336097181701) (lf 42336097181701)) (node (lf 8523604047) (lf 1098987168514752550) (lf 8523604047) (lf 8523604047)) (lf 3309867)) (node (node (lf 89464347826477860678582280) (lf 141303217225740) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535388872717) (lf 1107963581577871374) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773255855) (lf 8560235114981610897478) (lf 140203773255855) (lf 140203773255855)) (lf 3514795))) (node (node (node (lf 1138699) (lf 783715955963707422) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 675614714251886600) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230546) (lf 9076843001849941131286) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 140204713140411)) (node (node (lf 114910844559497) (lf 837769597188259894) (lf 114910844559497) (lf 114910844559497)) (node (lf 12685058221) (lf 639588116256112652) (lf 12685058221) (lf 12685058221)) (node (lf 51133398278171) (lf 945846087204618276) (lf 51133398278171) (lf 51133398278171)) (lf 3547567)) (node (node (lf 990895282651873420) (lf 6420178585559972954128) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 179226167328839) (lf 8560235083095773691916) (lf 179226167328839) (lf 179226167328839)) (node (lf 778273) (lf 137455328985126) (lf 778273) (lf 778273)) (lf 3506497)) (node (node (lf 483373) (lf 90162503909409) (lf 483373) (lf 483373)) (node (lf 13758931085) (lf 1126007668512161806) (lf 13758931085) (lf 13758931085)) (node (lf 16175145169) (lf 137454927102034) (lf 16175145169) (lf 16175145169)) (lf 3309941))) (node (node (node (lf 42333143965709) (lf 810740302842593320) (lf 42333143965709) (lf 42333143965709)) (node (lf 135252682408119) (lf 7748371176069194350600) (lf 135252682408119) (lf 135252682408119)) (node (lf 48934106488855) (lf 1125990077131161626) (lf 48934106488855) (lf 48934106488855)) (lf 14020102025498824769596)) (node (node (lf 1252047979033116695) (lf 981886984287633466) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819325111) (lf 1125982379610128396) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855771) (lf 8560235096289913225252) (lf 138003407855771) (lf 138003407855771)) (lf 3227927)) (node (node (lf 999886538786652302) (lf 9150296715071022415900) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 99135164195684672269221896) (lf 7305586271203111387150) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990819) (lf 130855977238578) (lf 1990819) (lf 1990819)) (lf 3490121)) (node (node (lf 846773498580074636) (lf 17248927794) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972559) (lf 1108016359747272718) (lf 14966972559) (lf 14966972559)) (lf 68727329169461) (lf 3416479))) (node (node (node (lf 918828892453707914) (lf 900814494413422636) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1515701) (lf 891787497708077064) (lf 1515701) (lf 1515701)) (node (lf 135804653068499) (lf 7748515301152875118618) (lf 135804653068499) (lf 135804653068499)) (lf 140204578693311)) (node (node (lf 32437673631771) (lf 1135019267223158860) (lf 32437673631771) (lf 32437673631771)) (node (lf 466977) (lf 7748371178268217606156) (lf 466977) (lf 466977)) (node (lf 14832853149) (lf 115454224252966) (lf 14832853149) (lf 14832853149)) (lf 3490079)) (node (node (lf 99517413531813) (lf 9150422830154240180278) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595131529) (lf 738668407570071566) (lf 128106595131529) (lf 128106595131529)) (node (lf 136355549880488) (lf 1071965576119238724) (lf 136355549880488) (lf 136355549880488)) (lf 3391829)) (node (node (lf 3288703017) (lf 141303217979496) (lf 3288703017) (lf 3288703017)) (node (lf 5436416017) (lf 1125990076862726166) (lf 5436416017) (lf 5436416017)) (lf 69827109511223) (lf 783715955024183312)))) (node (node (node (node (lf 4630618117) (lf 837759151358033948) (lf 4630618117) (lf 4630618117)) (node (lf 1482805) (lf 6051171642093026263048) (lf 1482805) (lf 1482805)) (node (lf 1089990970954121427) (lf 9076680872263355498518) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 113643749955258445145505848)) (node (node (lf 1187857) (lf 1144009973803499566) (lf 1187857) (lf 1187857)) (node (lf 4094124061) (lf 1071984263790657544) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 1126035157108572186) (lf 8120901705) (lf 8120901705)) (lf 3219847)) (node (node (lf 1286173) (lf 1135026963804553306) (lf 1286173) (lf 1286173)) (node (lf 1459208065542299652) (lf 137448349122572) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14967070927) (lf 130855977238566) (lf 14967070927) (lf 14967070927)) (lf 3162419)) (node (node (lf 128105521160357) (lf 130851413434382) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027432133) (lf 945833992576712718) (lf 14027432133) (lf 14027432133)) (node (lf 139654017433774) (lf 1126015368851767366) (lf 139654017433774) (lf 139654017433774)) (lf 3342697))) (node (node (node (lf 1812062219) (lf 900809546275553310) (lf 1812062219) (lf 1812062219)) (node (lf 65424767508519) (lf 9076473698983914684424) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330785989) (lf 9076897045045469675542) (lf 121510330785989) (lf 121510330785989)) (lf 140204578857179)) (node (node (lf 936845489248239752) (lf 954863187500105782) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16980091053) (lf 8559928838321111941132) (lf 16980091053) (lf 16980091053)) (node (lf 14832853203) (lf 1107975676205875236) (lf 14832853203) (lf 14832853203)) (lf 3293449)) (node (node (lf 86441664234464075638292494) (lf 7526983229984559317008) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 14362935495) (lf 1126015364959453196) (lf 14362935495) (lf 14362935495)) (node (lf 663585) (lf 1044942872669356082) (lf 663585) (lf 663585)) (lf 3195205)) (node (node (lf 483339) (lf 141303217422372) (lf 483339) (lf 483339)) (node (lf 1504253957957607438) (lf 9002902898769591320590) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 9445818464106941382832) (lf 1108016365787070568) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3277175))) (node (node (node (lf 81000834017453136196747268) (lf 918826693899681832) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1515577) (lf 9076536749378697986056) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 945840589646381082) (lf 65426781003799) (lf 65426781003799)) (lf 16980598973)) (node (node (lf 118209782210711) (lf 918844286085726280) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292335) (lf 7231817308207136849932) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 1071984265669705764) (lf 6241869909) (lf 6241869909)) (lf 3244315)) (node (node (lf 270367) (lf 9298113862040845713436) (lf 270367) (lf 270367)) (node (lf 119310502125765) (lf 1125982379744346126) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642281) (lf 130857453813810) (lf 66528037642281) (lf 66528037642281)) (lf 3457357)) (node (node (lf 3154436111) (lf 1107993269130674244) (lf 3154436111) (lf 3154436111)) (node (lf 131405532684431) (lf 1126035156303265806) (lf 131405532684431) (lf 131405532684431)) (lf 139104933028083) (lf 3539325))) (node (node (node (lf 43432789811215) (lf 963864889196724268) (lf 43432789811215) (lf 43432789811215)) (node (lf 2039993) (lf 1098953083654127624) (lf 2039993) (lf 2039993)) (node (lf 135804116164759) (lf 9076680874462378754074) (lf 135804116164759) (lf 135804116164759)) (lf 9445881521099734106334)) (node (node (lf 50029859659787) (lf 1080977171206242382) (lf 50029859659787) (lf 50029859659787)) (node (lf 1564857) (lf 76969169698828) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 135247849472038) (lf 16980353229) (lf 16980353229)) (lf 3309861)) (node (node (lf 98967590576290) (lf 9371900852629469298742) (lf 98967590576290) (lf 98967590576290)) (node (lf 7969930299079227113608) (lf 8560027918612425900046) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16980517069) (lf 8560235113882099269700) (lf 16980517069) (lf 16980517069)) (lf 3473751)) (node (node (lf 7583703081) (lf 141303754899574) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 945838390623125526) (lf 16174948559) (lf 16174948559)) (lf 1684412239320891446) (lf 900809545336029200)))) (node (node (node (node (lf 1188972292932182020) (lf 954852741669879836) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 64325255864357) (lf 7305550239107557474312) (lf 64325255864357) (lf 64325255864357)) (node (lf 133055538446547) (lf 9002902903167637831702) (lf 133055538446547) (lf 133055538446547)) (lf 136905775456473)) (node (node (lf 82209907429036952849072136) (lf 918833290969448500) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107765) (lf 137454926495752) (lf 8389107765) (lf 8389107765)) (node (lf 1777879) (lf 945846087204519972) (lf 1777879) (lf 1777879)) (lf 3293443)) (node (node (lf 10478164998020239958028) (lf 1144046257687216240) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 116561924391109) (lf 9076680866765797359628) (lf 116561924391109) (lf 116561924391109)) (node (lf 17114587351) (lf 130857453813798) (lf 17114587351) (lf 17114587351)) (lf 3326259)) (node (node (lf 828759099802157192) (lf 141303217307670) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1679557) (lf 1107963581577969678) (lf 1679557) (lf 1679557)) (node (lf 1657395039200477232) (lf 1108016363505369158) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3441009))) (node (node (node (lf 10403029131) (lf 963859941058854942) (lf 10403029131) (lf 10403029131)) (node (lf 30239992635415) (lf 7748326140072920563720) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443416787) (lf 738675004639838234) (lf 16443416787) (lf 16443416787)) (lf 1144052860663316666)) (node (node (lf 14295670941) (lf 1116992774085738550) (lf 14295670941) (lf 14295670941)) (node (lf 4228341807) (lf 1125977981563551756) (lf 4228341807) (lf 4228341807)) (node (lf 14967070931) (lf 9076680879959936892964) (lf 14967070931) (lf 14967070931)) (lf 3244303)) (node (node (lf 87421577519247) (lf 9297870661063897497616) (lf 87421577519247) (lf 87421577519247)) (node (lf 48933166964805) (lf 1108016359613054988) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827025) (lf 137452107366450) (lf 1827025) (lf 1827025)) (lf 3162439)) (node (node (lf 4094009381) (lf 108856349081633) (lf 4094009381) (lf 4094009381)) (node (lf 14027448463) (lf 9002956941965119864846) (lf 14027448463) (lf 14027448463)) (node (lf 16846348531) (lf 1108019664724607092) (lf 16846348531) (lf 16846348531)) (lf 3424633))) (node (node (node (lf 112710479093899) (lf 981877088682983464) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825639465) (lf 891787497707978760) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215052822) (lf 1107970178647638042) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1720445434923499582)) (node (node (lf 1777815) (lf 1080973872671359048) (lf 1777815) (lf 1777815)) (node (lf 17114325167) (lf 1071941383104970764) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 1099009161968910372) (lf 8389369941) (lf 8389369941)) (lf 3391773)) (node (node (lf 1351717) (lf 7822194193255813709854) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 7231817309306648477710) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621361844068098088) (lf 134156391448626) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3457359)) (node (node (lf 104465417232526) (lf 945864782056669254) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436465229) (lf 1071941383776059414) (lf 5436465229) (lf 5436465229)) (lf 139104664330421) (lf 3441023))) (node (node (node (lf 9961593097067841052682) (lf 810743601377476654) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 4228341811) (lf 7748515291257270468616) (lf 4228341811) (lf 4228341811)) (node (lf 9076798002144061571270) (lf 9076689881661633511450) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445881518900173848766)) (node (node (lf 10404369013426366930954) (lf 963886879429279828) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1548465) (lf 1044912086343532556) (lf 1548465) (lf 1548465)) (node (lf 1826911) (lf 1044942872669356070) (lf 1826911) (lf 1826911)) (lf 3227943)) (node (node (lf 161631833538599) (lf 738665108095639560) (lf 161631833538599) (lf 161631833538599)) (node (lf 13893214347) (lf 1125990076325855246) (lf 13893214347) (lf 13893214347)) (node (lf 16913400012) (lf 1071984267817189444) (lf 16913400012) (lf 16913400012)) (lf 3440987)) (node (node (lf 11879702673) (lf 6051162634893771505672) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 1107967979624382486) (lf 14027432081) (lf 14027432081)) (lf 140204444672183) (lf 963859940119330832))))) (node (node (node (node (node (lf 17314168836) (lf 1144003925214478352) (lf 17314168836) (lf 17314168836)) (node (lf 11879653521) (lf 7748263089678137262088) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 130851950444566) (lf 1728595) (lf 1728595)) (lf 1144050661371822262)) (node (node (lf 113810124972175) (lf 927837191689322542) (lf 113810124972175) (lf 113810124972175)) (node (lf 104466222637210) (lf 8560181037701221892104) (lf 104466222637210) (lf 104466222637210)) (node (lf 9076798001593970114710) (lf 1126015365898977306) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105599)) (node (node (lf 120407060603019) (lf 1144030864524427348) (lf 120407060603019) (lf 120407060603019)) (node (lf 1153025970829459632) (lf 882782497342373900) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 6376054863) (lf 945864778902454310) (lf 6376054863) (lf 6376054863)) (lf 3424553)) (node (node (lf 26940786663433) (lf 675616918576742412) (lf 26940786663433) (lf 26940786663433)) (node (lf 14631403658) (lf 1044913185855160334) (lf 14631403658) (lf 14631403658)) (node (lf 140203907735759) (lf 137454926987332) (lf 140203907735759) (lf 140203907735759)) (lf 3440993))) (node (node (node (lf 110512261177481) (lf 1144003926019784732) (lf 110512261177481) (lf 110512261177481)) (node (lf 16443220149) (lf 1125977981295116296) (lf 16443220149) (lf 16443220149)) (node (lf 64327672045651) (lf 1126015365630541846) (lf 64327672045651) (lf 64327672045651)) (lf 9445854496202495295672)) (node (node (lf 114910844559503) (lf 1116991674574110772) (lf 114910844559503) (lf 114910844559503)) (node (lf 12685107373) (lf 5682236762817187397644) (lf 12685107373) (lf 12685107373)) (node (lf 1777865) (lf 137449959637028) (lf 1777865) (lf 1777865)) (lf 3449251)) (node (node (lf 12684861581) (lf 7895909104260166680592) (lf 12684861581) (lf 12684861581)) (node (lf 47834058006599) (lf 9002902897670079692812) (lf 47834058006599) (lf 47834058006599)) (node (lf 9371950412022486253726) (lf 135255903092774) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3375425)) (node (node (lf 3959808045) (lf 84671052693530) (lf 3959808045) (lf 3959808045)) (node (lf 14027432133) (lf 1071964472983715854) (lf 14027432133) (lf 14027432133)) (node (lf 16175194289) (lf 1071984268756713554) (lf 16175194289) (lf 16175194289)) (lf 3178869))) (node (node (node (lf 1155085) (lf 1144003926154002462) (lf 1155085) (lf 1155085)) (node (lf 135802102669463) (lf 738665109035188232) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834406084) (lf 1071946881602715674) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1711438235534524476)) (node (node (lf 152837887868951) (lf 927843788759089210) (lf 152837887868951) (lf 152837887868951)) (node (lf 4228243487) (lf 7748308127873434304524) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356763) (lf 9002902910864219226148) (lf 138003676356763) (lf 138003676356763)) (lf 3490065)) (node (node (lf 122608365592731) (lf 7600770212876601507868) (lf 122608365592731) (lf 122608365592731)) (node (lf 57729259986953) (lf 6051207674188580175886) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105561) (lf 1107994367903711282) (lf 2105561) (lf 2105561)) (lf 3342663)) (node (node (lf 12684992677) (lf 17248927782) (lf 12684992677) (lf 12684992677)) (node (lf 16040714439) (lf 9076842997451894620174) (lf 16040714439) (lf 16040714439)) (lf 68727597867093) (lf 3219847))) (node (node (node (lf 774704907479523466) (lf 783720904101576748) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1515703) (lf 1107960283042988040) (lf 1515703) (lf 1515703)) (node (lf 119311441649815) (lf 1107970178647736346) (lf 119311441649815) (lf 119311441649815)) (lf 140204578889919)) (node (node (lf 1777849) (lf 963882481382768716) (lf 1777849) (lf 1777849)) (node (lf 516129) (lf 738667308058443788) (lf 516129) (lf 516129)) (node (lf 14832853205) (lf 1126035157779660836) (lf 14832853205) (lf 14832853205)) (lf 3408159)) (node (node (lf 1315075283132653572) (lf 9371783754641110941742) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 114912455598217) (lf 9076491716680959082510) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789159081) (lf 137455463219250) (lf 132506789159081) (lf 132506789159081)) (lf 3293523)) (node (node (lf 3288719401) (lf 1107994368642302022) (lf 3288719401) (lf 3288719401)) (node (lf 7583965261) (lf 8560027923010472411158) (lf 7583965261) (lf 7583965261)) (lf 1135043461982617780) (lf 734173610343907344)))) (node (node (node (node (lf 2483101701) (lf 783715955829489692) (lf 2483101701) (lf 2483101701)) (node (lf 168228903354419) (lf 9076428662987640897544) (lf 168228903354419) (lf 168228903354419)) (node (lf 185823505580115) (lf 7305793441184017317910) (lf 185823505580115) (lf 185823505580115)) (lf 2039929)) (node (node (lf 927828394321764490) (lf 1080959579020197934) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1548349) (lf 8560235080896750436360) (lf 1548349) (lf 1548349)) (node (lf 8120901719) (lf 1108016360552579098) (lf 8120901719) (lf 8120901719)) (lf 3162371)) (node (node (lf 981871590655615114) (lf 1135024764781297750) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 46734143692805) (lf 130851279355916) (lf 46734143692805) (lf 46734143692805)) (node (lf 6375989279) (lf 1107994367903711270) (lf 6375989279) (lf 6375989279)) (lf 3391789)) (node (node (lf 89464347826477860678565896) (lf 738668406630522894) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 51132458639373) (lf 137448483241998) (lf 51132458639373) (lf 51132458639373)) (node (lf 139654084813006) (lf 1071972173323321414) (lf 139654084813006) (lf 139654084813006)) (lf 3539297))) (node (node (node (lf 1006739467) (lf 810737553727979550) (lf 1006739467) (lf 1006739467)) (node (lf 31339772796967) (lf 7748308125674411048968) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308438262711230532) (lf 1126027460258627606) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 139105067229403)) (node (node (lf 936828446616682632) (lf 900819991971561526) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12685058205) (lf 7231763265011608305676) (lf 12685058205) (lf 12685058205)) (node (lf 52232909905947) (lf 1044925280483164196) (lf 52232909905947) (lf 52232909905947)) (lf 3383707)) (node (node (lf 1302559) (lf 6641539514444890226704) (lf 1302559) (lf 1302559)) (node (lf 118211393167559) (lf 1071972169431007244) (lf 118211393167559) (lf 118211393167559)) (node (lf 761945) (lf 137455463219238) (lf 761945) (lf 761945)) (lf 3522881)) (node (node (lf 368651) (lf 90163309215777) (lf 368651) (lf 368651)) (node (lf 1695823) (lf 7748524301755060109326) (lf 1695823) (lf 1695823)) (node (lf 16175145137) (lf 1126034061355024466) (lf 16175145137) (lf 16175145137)) (lf 3342709))) (node (node (node (lf 42334217707533) (lf 819747502097350696) (lf 42334217707533) (lf 42334217707533)) (node (lf 135252279746710) (lf 8560027915313891016712) (lf 135252279746710) (lf 135252279746710)) (node (lf 52232641470535) (lf 84665751093274) (lf 52232641470535) (lf 52232641470535)) (lf 16980599029)) (node (node (lf 12282224791) (lf 1080966176089964602) (lf 12282224791) (lf 12282224791)) (node (lf 12819325103) (lf 6051225687487578062860) (lf 12819325103) (lf 12819325103)) (node (lf 16846119067) (lf 1071972171041620004) (lf 16846119067) (lf 16846119067)) (lf 3277079)) (node (node (lf 999903581552459926) (lf 9371657643955939688476) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 99135754527527676485877768) (lf 7748308128972945932302) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1982626) (lf 1098993765584617522) (lf 1982626) (lf 1982626)) (lf 3539273)) (node (node (lf 1433647) (lf 135247849472033) (lf 1433647) (lf 1433647)) (node (lf 16040714383) (lf 137454926544910) (lf 16040714383) (lf 16040714383)) (lf 1675407239156768852) (lf 3441021))) (node (node (node (lf 918828892453732493) (lf 918828892922937388) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622837) (lf 945830694041829384) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631447) (lf 8560172040397571784730) (lf 122609976631447) (lf 122609976631447)) (lf 140204310388959)) (node (node (lf 50029859676187) (lf 1144026466477916236) (lf 50029859676187) (lf 50029859676187)) (node (lf 401441) (lf 1071946880663191564) (lf 401441) (lf 401441)) (node (lf 14832804045) (lf 127550328553510) (lf 14832804045) (lf 14832804045)) (lf 3522847)) (node (node (lf 810742502202319010) (lf 9371783759039157452854) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 128107132035209) (lf 7231862345302922264590) (lf 128107132035209) (lf 128107132035209)) (node (lf 131957033337000) (lf 9002902928456405270596) (lf 131957033337000) (lf 131957033337000)) (lf 3424597)) (node (node (lf 3288702993) (lf 1108013059601661985) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 82466727837718) (lf 7583965201) (lf 7583965201)) (lf 66528440148023) (lf 810737552788455440)))) (node (node (node (node (lf 4630814725) (lf 900809546141335580) (lf 4630814725) (lf 4630814725)) (node (lf 31339638579237) (lf 639585916427550728) (lf 31339638579237) (lf 31339638579237)) (node (lf 119861130461395) (lf 1126007669049032726) (lf 119861130461395) (lf 119861130461395)) (lf 113643749955257345633878072)) (node (node (lf 9346855575561) (lf 819754099167117364) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107771) (lf 9076842994153359736840) (lf 8389107771) (lf 8389107771)) (node (lf 14564384981) (lf 90163309232164) (lf 14564384981) (lf 14564384981)) (lf 3227907)) (node (node (lf 10478164982626875817996) (lf 1144034163059310682) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1459212463588810756) (lf 7305793435686459179020) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 17114587355) (lf 1098993765584617510) (lf 17114587355) (lf 17114587355)) (lf 3195187)) (node (node (lf 128104447385737) (lf 130851414220814) (lf 128104447385737) (lf 128104447385737)) (node (lf 1712333) (lf 1044913185855258638) (lf 1712333) (lf 1712333)) (node (lf 1974385) (lf 1071984267951407174) (lf 1974385) (lf 1974385)) (lf 3285391))) (node (node (node (lf 122891) (lf 918823944785068062) (lf 122891) (lf 122891)) (node (lf 34638307680295) (lf 6051225685288554807304) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832804051) (lf 1126034057328492566) (lf 14832804051) (lf 14832804051)) (lf 140204578660539)) (node (node (lf 1482909) (lf 963870386754863158) (lf 1482909) (lf 1482909)) (node (lf 16980091037) (lf 1071934786035105804) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139091) (lf 137449959735332) (lf 138003542139091) (lf 138003542139091)) (lf 3178765)) (node (node (lf 86441664369572614550798358) (lf 7822131135164449013776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14362984647) (lf 1071984264059093004) (lf 14362984647) (lf 14362984647)) (node (lf 106390194915959185433296928) (lf 130855037599794) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3260741)) (node (node (lf 1342104577880981514) (lf 1107975676205760545) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 12322848423588720590862) (lf 9076689875064563744782) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16577896691) (lf 137454927282280) (lf 16577896691) (lf 16577896691)) (lf 3309943))) (node (node (node (lf 86321394720907) (lf 927833893154439208) (lf 86321394720907) (lf 86321394720907)) (node (lf 3825655861) (lf 1125990075923202056) (lf 3825655861) (lf 3825655861)) (node (lf 65427317907527) (lf 1044919782924927002) (lf 65427317907527) (lf 65427317907527)) (lf 16980549853)) (node (node (lf 117659959279767) (lf 927851485340483656) (lf 117659959279767) (lf 117659959279767)) (node (lf 12819292319) (lf 7305604284502109274124) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 9003056033251550101540) (lf 6241869901) (lf 6241869901)) (lf 3277083)) (node (node (lf 270365) (lf 6641584558137745408030) (lf 270365) (lf 270365)) (node (lf 128106595147973) (lf 6051225688587089690638) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 1099005860212703282) (lf 62129453998121) (lf 62129453998121)) (lf 3490125)) (node (node (lf 11142112670088899641358) (lf 137452107366433) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 131406606491791) (lf 693636808537489430) (lf 131406606491791) (lf 131406606491791)) (lf 139104933028053) (lf 3359103))) (node (node (node (lf 43433863553039) (lf 1080958479508570156) (lf 43433863553039) (lf 43433863553039)) (node (lf 1531963) (lf 1107960283043086344) (lf 1531963) (lf 1531963)) (node (lf 135804653068487) (lf 1126007669317468186) (lf 135804653068487) (lf 135804653068487)) (lf 9445881521099734106302)) (node (node (lf 50031738740763) (lf 1117005968225271886) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564849) (lf 882782497342275596) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 16777625638) (lf 14832738461) (lf 14832738461)) (lf 3326245)) (node (node (lf 30239724216359) (lf 9150548930943806783542) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262142083443769480) (lf 1071946880797409294) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16980517037) (lf 1071972173189103684) (lf 16980517037) (lf 16980517037)) (lf 3490135)) (node (node (lf 7583703057) (lf 17249026286) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 1044917583901671446) (lf 14027448465) (lf 14027448465)) (lf 140204444672243) (lf 918823943845543952)))) (node (node (node (node (lf 1188989885118226436) (lf 963859940924637212) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 11363716799950966136882) (lf 7748272096877392019464) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1744981) (lf 9076689879462610255894) (lf 1744981) (lf 1744981)) (lf 136905641238745)) (node (node (lf 82209907429036952849055752) (lf 927840490224205876) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094009373) (lf 9076897037348888281096) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 1044925280483065892) (lf 14564368585) (lf 14564368585)) (lf 3318163)) (node (node (lf 10537361549) (lf 1135043456478969976) (lf 10537361549) (lf 10537361549)) (node (lf 13691846853) (lf 1126007668377944076) (lf 13691846853) (lf 13691846853)) (node (lf 14967038111) (lf 1099005860212703270) (lf 14967038111) (lf 14967038111)) (lf 3391797)) (node (node (lf 1044936280432255140) (lf 1107967979624341526) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 13758931085) (lf 137448483340302) (lf 13758931085) (lf 13758931085)) (node (lf 13577380161131920359472) (lf 137454927003718) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3457393))) (node (node (node (lf 1155211) (lf 981874339568369694) (lf 1155211) (lf 1155211)) (node (lf 65424633258023) (lf 1071941382836535304) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368581) (lf 7231862351899992031258) (lf 14564368581) (lf 14564368581)) (lf 1135045111048782010)) (node (node (lf 14228553884) (lf 1135007172595253302) (lf 14228553884) (lf 14228553884)) (node (lf 4228341791) (lf 5682272791614206427148) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356819) (lf 1126007669988556836) (lf 138003676356819) (lf 138003676356819)) (lf 3260687)) (node (node (lf 105014032031895) (lf 6198817663272125448220) (lf 105014032031895) (lf 105014032031895)) (node (lf 57729259987013) (lf 137454926528524) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810649) (lf 945864778902454322) (lf 1810649) (lf 1810649)) (lf 3211591)) (node (node (lf 3020201997) (lf 115454224154657) (lf 3020201997) (lf 3020201997)) (node (lf 131405666967751) (lf 9076743918260092289038) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577880275) (lf 137455329984628) (lf 16577880275) (lf 16577880275)) (lf 3449251))) (node (node (node (lf 95118293082253) (lf 1080956280485314600) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639541) (lf 945830694041731080) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038389123694614) (lf 137449288548378) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1720445434923302974)) (node (node (lf 14563860617) (lf 1117002669690388552) (lf 14563860617) (lf 14563860617)) (node (lf 17114325151) (lf 9002704739286475030540) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 1108016361223667748) (lf 6241820701) (lf 6241820701)) (lf 3440925)) (node (node (lf 29140078370853) (lf 6715398556030482104350) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668906183) (lf 7305604285601620901902) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621357445551554600) (lf 135255903092786) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3162451)) (node (node (lf 130854635831471) (lf 130855171833889) (lf 130854635831471) (lf 130854635831471)) (node (lf 5436465225) (lf 9076491721079005593622) (lf 5436465225) (lf 5436465225)) (lf 1135043461982863572) (lf 3473791))) (node (node (node (lf 9961593105863934074890) (lf 819750800632234030) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3959840795) (lf 8560172030501967134728) (lf 3959840795) (lf 3959840795)) (node (lf 8191327264458147414166) (lf 1126008768829112346) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1056895)) (node (node (lf 10404369013426501148682) (lf 981901277938794580) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2105533) (lf 130851279257612) (lf 2105533) (lf 2105533)) (node (lf 6376087639) (lf 130855037599782) (lf 6376087639) (lf 6376087639)) (lf 3260711)) (node (node (lf 1384489) (lf 74769341095944) (lf 1384489) (lf 1384489)) (node (lf 14698520715) (lf 78068681326606) (lf 14698520715) (lf 14698520715)) (node (lf 16913399980) (lf 9076843027138708570180) (lf 16913399980) (lf 16913399980)) (lf 3539291)) (node (node (lf 16174686383) (lf 630578717172793352) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 137449020112918) (lf 16174948553) (lf 16174948553)) (lf 136905775308983) (lf 981874338628845584))))) (node (node (node (node (node (lf 1335435) (lf 734173611149213724) (lf 1335435) (lf 1335435)) (node (lf 16174686377) (lf 8559919828922833928200) (lf 16174686377) (lf 16174686377)) (node (lf 50033618231379) (lf 1098960780235522070) (lf 50033618231379) (lf 50033618231379)) (lf 1117028513516011702)) (node (node (lf 113811198713999) (lf 954858789453594670) (lf 113811198713999) (lf 113811198713999)) (node (lf 137451705696443) (lf 1071965572092706824) (lf 137451705696443) (lf 137451705696443)) (node (lf 1777753) (lf 9003056027753991962650) (lf 1777753) (lf 1777753)) (lf 2105597)) (node (node (lf 120409073885339) (lf 981902377450422358) (lf 120409073885339) (lf 120409073885339)) (node (lf 1613893) (lf 891789696731332620) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 1044943972181000230) (lf 8523604055) (lf 8523604055)) (lf 3522857)) (node (node (lf 57727112241161) (lf 76974471397388) (lf 57727112241161) (lf 57727112241161)) (node (lf 14631420042) (lf 130851413475342) (lf 14631420042) (lf 14631420042)) (node (lf 140203907735727) (lf 1126034060415500356) (lf 140203907735727) (lf 140203907735727)) (lf 3473761))) (node (node (node (lf 13490266249) (lf 756694358199435294) (lf 13490266249) (lf 13490266249)) (node (lf 16443154597) (lf 6051207670890045292552) (lf 16443154597) (lf 16443154597)) (node (lf 64327135158341) (lf 1071984264730181654) (lf 64327135158341) (lf 64327135158341)) (lf 140204713140467)) (node (node (lf 97316510998665) (lf 1135006073083625524) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685107357) (lf 6051171644292049518604) (lf 12685107357) (lf 12685107357)) (node (lf 2040025) (lf 882795691481907236) (lf 2040025) (lf 2040025)) (lf 3482023)) (node (node (lf 14832345229) (lf 6198817656675055681552) (lf 14832345229) (lf 14832345229)) (node (lf 179225630408775) (lf 9076689873965052117004) (lf 179225630408775) (lf 179225630408775)) (node (lf 778333) (lf 16779165734) (lf 778333) (lf 778333)) (lf 3408193)) (node (node (lf 385069) (lf 84665751052314) (lf 385069) (lf 385069)) (node (lf 14027432077) (lf 9002893891570336563214) (lf 14027432077) (lf 14027432077)) (node (lf 132507192074449) (lf 9076843034835289964626) (lf 132507192074449) (lf 132507192074449)) (lf 3195253))) (node (node (node (lf 42334217674763) (lf 774711505823563816) (lf 42334217674763) (lf 42334217674763)) (node (lf 135802505322647) (lf 7231862342004387381256) (lf 135802505322647) (lf 135802505322647)) (node (lf 1761367) (lf 9002749782979330211866) (lf 1761367) (lf 1761367)) (lf 14020102025498824769596)) (node (node (lf 152837888065559) (lf 954865386523361338) (lf 152837888065559) (lf 152837888065559)) (node (lf 8523341871) (lf 1071939184081682444) (lf 8523341871) (lf 8523341871)) (node (lf 16846119123) (lf 9076689887159191650340) (lf 16846119123) (lf 16846119123)) (lf 3522833)) (node (node (lf 122606218043535) (lf 7895918118056491204636) (lf 122606218043535) (lf 122606218043535)) (node (lf 44535120437257) (lf 675618011981463566) (lf 44535120437257) (lf 44535120437257)) (node (lf 2105553) (lf 137452241600562) (lf 2105553) (lf 2105553)) (lf 3424585)) (node (node (lf 11611185293) (lf 15972319265) (lf 11611185293) (lf 11611185293)) (node (lf 13893165199) (lf 1126027459721756686) (lf 13893165199) (lf 13893165199)) (lf 68727597867061) (lf 3375485))) (node (node (node (lf 918820095555379338) (lf 819749701120606252) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16711622839) (lf 137448080588808) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415255) (lf 137449288646682) (lf 135804250415255) (lf 135804250415255)) (lf 140204578824415)) (node (node (lf 118759605059720) (lf 1080976071694614604) (lf 118759605059720) (lf 118759605059720)) (node (lf 499761) (lf 7231862344203410636812) (lf 499761) (lf 499761)) (node (lf 14832853197) (lf 107756703334438) (lf 14832853197) (lf 14832853197)) (lf 3440927)) (node (node (lf 1315079681179164676) (lf 7896107282434980642868) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 128107668906181) (lf 1125984578767634446) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835670185) (lf 7748524331441874059332) (lf 136904835670185) (lf 136904835670185)) (lf 3342675)) (node (node (lf 3288719377) (lf 137452241600545) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 1071946881334280214) (lf 5436448785) (lf 5436448785)) (lf 2023543) (lf 756694357259911184)))) (node (node (node (node (lf 4630585349) (lf 810737553593761820) (lf 4630585349) (lf 4630585349)) (node (lf 168229171789875) (lf 1125976881783472136) (lf 168229171789875) (lf 168229171789875)) (node (lf 185823505596499) (lf 7748515298953851863062) (lf 185823505596499) (lf 185823505596499)) (lf 66528440393833)) (node (node (lf 927837190414786698) (lf 1116988376039227438) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4094124085) (lf 9076743914961557405704) (lf 4094124085) (lf 4094124085)) (node (lf 5973385289) (lf 137454926643226) (lf 5973385289) (lf 5973385289)) (lf 3187075)) (node (node (lf 981886983818403978) (lf 1144031964036055126) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 46734412128261) (lf 1098955282677383180) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523603999) (lf 137452241600550) (lf 8523603999) (lf 8523603999)) (lf 3506477)) (node (node (lf 128104984289445) (lf 882783596853862414) (lf 128104984289445) (lf 128104984289445)) (node (lf 1495245659191222284) (lf 882783596854001678) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 139654084812974) (lf 9002956972751445442630) (lf 139654084812974) (lf 139654084812974)) (lf 3178857))) (node (node (node (lf 1812045835) (lf 819744752982736926) (lf 1812045835) (lf 1812045835)) (node (lf 31339772796951) (lf 8559964864919107715080) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311307530437) (lf 1108016360284143638) (lf 119311307530437) (lf 119311307530437)) (lf 139105067229371)) (node (node (lf 936845489248256140) (lf 918834390481076278) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 16980091061) (lf 7305550241306580729868) (lf 16980091061) (lf 16980091061)) (node (lf 12765570287955625000986) (lf 130852889968676) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3178761)) (node (node (lf 17044242358287) (lf 6862900443329807499280) (lf 17044242358287) (lf 17044242358287)) (node (lf 117661570236615) (lf 9002956940865608237068) (lf 117661570236615) (lf 117661570236615)) (node (lf 761889) (lf 891820483057057842) (lf 761889) (lf 761889)) (lf 3547567)) (node (node (lf 483375) (lf 882795691481792545) (lf 483375) (lf 483375)) (node (lf 44535523106831) (lf 8560181040999756775438) (lf 44535523106831) (lf 44535523106831)) (node (lf 16174948529) (lf 1126035160866668626) (lf 16174948529) (lf 16174948529)) (lf 3211639))) (node (node (node (lf 42334217805837) (lf 837761900606865448) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107989974287310998) (lf 1071946880394756104) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65426781003847) (lf 882790193923670042) (lf 65426781003847) (lf 65426781003847)) (lf 139105067245757)) (node (node (lf 14429708439) (lf 1116994973108994106) (lf 14429708439) (lf 14429708439)) (node (lf 12819325087) (lf 693631310979350540) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675162) (lf 9076743930354720194596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293463)) (node (node (lf 999903581552459918) (lf 7822338307344378200092) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 99135754527527676485861384) (lf 1071939184215900174) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 1108000964973576242) (lf 1908841) (lf 1908841)) (lf 3391821)) (node (node (lf 3288719399) (lf 141303217684548) (lf 3288719399) (lf 3288719399)) (node (lf 131406606491847) (lf 9076897040647423164430) (lf 131406606491847) (lf 131406606491847)) (lf 1675405039931916340) (lf 3473789))) (node (node (node (lf 1171471) (lf 927836092177694764) (lf 1171471) (lf 1171471)) (node (lf 1515689) (lf 1044909887320375304) (lf 1515689) (lf 1515689)) (node (lf 135804116164807) (lf 1071964473789022234) (lf 135804116164807) (lf 135804116164807)) (lf 140204310388927)) (node (node (lf 50031738724379) (lf 954876381639639118) (lf 50031738724379) (lf 50031738724379)) (node (lf 96718788214909369626001440) (lf 9076536751577721241612) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 15972319270) (lf 16980353237) (lf 16980353237)) (lf 3178789)) (node (node (lf 94569275629730) (lf 7527172402059630149686) (lf 94569275629730) (lf 94569275629730)) (node (lf 128107668906121) (lf 7305649321597894688782) (lf 128107668906121) (lf 128107668906121)) (node (lf 136355079848104) (lf 9076689904751377694788) (lf 136355079848104) (lf 136355079848104)) (lf 3359063)) (node (node (lf 7583703085) (lf 1108013060339974248) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 882787994900414486) (lf 14027448525) (lf 14027448525)) (lf 69826975031351) (lf 819744752043212816)))) (node (node (node (node (lf 1122313) (lf 918823944650850332) (lf 1122313) (lf 1122313)) (node (lf 33538661834789) (lf 639585917232857096) (lf 33538661834789) (lf 33538661834789)) (node (lf 133055269994707) (lf 7748524306153106620438) (lf 133055269994707) (lf 133055269994707)) (lf 136905775554793)) (node (node (lf 82208726765350394861289480) (lf 837768497676632116) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094074925) (lf 1126027459319103496) (lf 4094074925) (lf 4094074925)) (node (lf 14564384969) (lf 882795691481808932) (lf 14564384969) (lf 14564384969)) (lf 3260675)) (node (node (lf 10478164998020239958042) (lf 1117024659922944112) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1459212463857246212) (lf 7748515293456293724172) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14967070879) (lf 1108000964973576230) (lf 14967070879) (lf 14967070879)) (lf 3277107)) (node (node (lf 128104984289417) (lf 738672804677034006) (lf 128104984289417) (lf 128104984289417)) (node (lf 14027432077) (lf 130851413573646) (lf 14027432077) (lf 14027432077)) (node (lf 1657395039200673872) (lf 9076843028238220197958) (lf 1657395039200673872) (lf 1657395039200673872)) (lf 3375473))) (node (node (node (lf 221195) (lf 927831144039825438) (lf 221195) (lf 221195)) (node (lf 34638307680279) (lf 693629111956094984) (lf 34638307680279) (lf 34638307680279)) (node (lf 134704470319301) (lf 1126035156840136726) (lf 134704470319301) (lf 134704470319301)) (lf 1144052860663513306)) (node (node (lf 1745053) (lf 981884785264377910) (lf 1745053) (lf 1745053)) (node (lf 1564735) (lf 9002650696090946486284) (lf 1564735) (lf 1564735)) (node (lf 16846135515) (lf 7748515306650433257508) (lf 16846135515) (lf 16846135515)) (lf 3244301)) (node (node (lf 86441664369572614550798350) (lf 8043492064049366286352) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1646665) (lf 9076842996352382992396) (lf 1646665) (lf 1646665)) (node (lf 1827037) (lf 1098986069003108402) (lf 1827037) (lf 1827037)) (lf 3293509)) (node (node (lf 1417261) (lf 107756703236129) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 1126008768023805966) (lf 14027448519) (lf 14027448519)) (node (lf 16846332147) (lf 1126034062831419496) (lf 16846332147) (lf 16846332147)) (lf 3342711))) (node (node (node (lf 95117487743115) (lf 954855490918711336) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825655849) (lf 74770146443272) (lf 3825655849) (lf 3825655849)) (node (lf 65426780905495) (lf 130852218781722) (lf 65426780905495) (lf 65426780905495)) (lf 9445872513900345000124)) (node (node (lf 1237129) (lf 954873083104755784) (lf 1237129) (lf 1237129)) (node (lf 17114325175) (lf 7748326142271943819276) (lf 17114325175) (lf 17114325175)) (node (lf 8389369947) (lf 9076843009546522525732) (lf 8389369947) (lf 8389369947)) (lf 3293467)) (node (node (lf 270353) (lf 7379472335485979164702) (lf 270353) (lf 270353)) (node (lf 110514274869385) (lf 693632410490978318) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 1108013059601662002) (lf 66527500509225) (lf 66527500509225)) (lf 3359055)) (node (node (lf 131403519221903) (lf 137452107866180) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125265038) (lf 693636809342795798) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 139104933028021) (lf 3383707))) (node (node (node (lf 43433863667727) (lf 1116987276527599660) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124083) (lf 137448080687112) (lf 4094124083) (lf 4094124083)) (node (lf 122609976533143) (lf 7748524308352129875994) (lf 122609976533143) (lf 122609976533143)) (lf 9445881521099733975230)) (node (node (lf 50031738707979) (lf 1135020366734786638) (lf 50031738707979) (lf 50031738707979)) (node (lf 2105535) (lf 891789696731234316) (lf 2105535) (lf 2105535)) (node (lf 16980353181) (lf 891820483057057830) (lf 16980353181) (lf 16980353181)) (lf 3162407)) (node (node (lf 161631296618535) (lf 9298122883533751631926) (lf 161631296618535) (lf 161631296618535)) (node (lf 8560262142083443753096) (lf 9002749776382260445198) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16174915757) (lf 9076743947946906239044) (lf 16174915757) (lf 16174915757)) (lf 3359067)) (node (node (lf 11879702701) (lf 5239505895649074839560) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 130851950346262) (lf 14027432137) (lf 14027432137)) (lf 136905775538359) (lf 927831143100301328)))) (node (node (node (node (lf 9740205152083120300036) (lf 981874339434151964) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11363716799950966136868) (lf 8559928836122088685576) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 48933972369477) (lf 1126008768560676886) (lf 48933972369477) (lf 48933972369477)) (lf 9445854497302812360888)) (node (node (lf 79724190736521) (lf 954862087988478004) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107757) (lf 1126034056388968456) (lf 8389107757) (lf 8389107757)) (node (lf 16711885013) (lf 130852889870372) (lf 16711885013) (lf 16711885013)) (lf 3326211)) (node (node (lf 12684861595) (lf 1144050655733727352) (lf 12684861595) (lf 12684861595)) (node (lf 14228717765) (lf 7748524300655548481548) (lf 14228717765) (lf 14228717765)) (node (lf 17114587343) (lf 1108013059601661990) (lf 17114587343) (lf 17114587343)) (lf 3424565)) (node (node (lf 1044931881915941000) (lf 1107967980363235350) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1810637) (lf 7305793436785970806798) (lf 1810637) (lf 1810637)) (node (lf 13577380161131920359472) (lf 9076897071433748742214) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3482023))) (node (node (node (lf 10403045515) (lf 1080953531370700830) (lf 10403045515) (lf 10403045515)) (node (lf 65424633258007) (lf 9076491713382424199176) (lf 65424633258007) (lf 65424633258007)) (node (lf 16443449557) (lf 7305649328194964455450) (lf 16443449557) (lf 16443449557)) (lf 1144052310303523002)) (node (node (lf 1237015) (lf 1144014371850010678) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 675616912469835788) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066907) (lf 7748524313849688014884) (lf 122610245066907) (lf 122610245066907)) (lf 3293455)) (node (node (lf 122606218076311) (lf 6346391615862070296604) (lf 122606218076311) (lf 122606218076311)) (node (lf 40136939708425) (lf 9076897039547911536652) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810641) (lf 1044943972181000242) (lf 1810641) (lf 1810641)) (lf 3227975)) (node (node (lf 11068316686594672459788) (lf 115457378631718) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912858267791) (lf 1126015365093670926) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315731) (lf 137455464202358) (lf 16846315731) (lf 16846315731)) (lf 3473785))) (node (node (node (lf 112710479126669) (lf 1116985077504344104) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639529) (lf 1044909887320277000) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748167) (lf 891797393312727066) (lf 119311441748167) (lf 119311441748167)) (lf 14093889002893308837950)) (node (node (lf 14564139159) (lf 1135017068199903304) (lf 14564139159) (lf 14564139159)) (node (lf 9371806279240076607646) (lf 9076491715581447454732) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369933) (lf 137454926725156) (lf 8389369933) (lf 8389369933)) (lf 3473693)) (node (node (lf 24741763391493) (lf 6863008537417445982238) (lf 24741763391493) (lf 24741763391493)) (node (lf 119310502125705) (lf 7748326143371455447054) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361843598065704) (lf 16779165746) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3195219)) (node (node (lf 130853696299150) (lf 130855172317254) (lf 130853696299150) (lf 130853696299150)) (node (lf 7583965263) (lf 1125984579304505366) (lf 7583965263) (lf 7583965263)) (lf 1135043461982863540) (lf 3506559))) (node (node (node (lf 9961593105864873598986) (lf 837765199141748782) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11584834534455804051482) (lf 9076680864566774104072) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9076798002144061571222) (lf 8560235090792355086362) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1056893)) (node (node (lf 102815008792731) (lf 1080980469741125716) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515697) (lf 1098955282677284876) (lf 1515697) (lf 1515697)) (node (lf 6376087631) (lf 1098986069003108390) (lf 6376087631) (lf 6376087631)) (lf 3309863)) (node (node (lf 26940786663461) (lf 1044909887320236040) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698537099) (lf 882783596853903374) (lf 14698537099) (lf 14698537099)) (node (lf 16107798700) (lf 1126027463345635396) (lf 16107798700) (lf 16107798700)) (lf 3318163)) (node (node (lf 11879686313) (lf 630578717978099720) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 882787994900512790) (lf 14027399313) (lf 14027399313)) (lf 140204310421719) (lf 1080953530431176720))))) (node (node (node (node (node (lf 1327242) (lf 756694358065217564) (lf 1327242) (lf 1327242)) (node (lf 16174686353) (lf 1071933686255026184) (lf 16174686353) (lf 16174686353)) (node (lf 1522266157846528083) (lf 1107967979624480790) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 1144050661371592886)) (node (node (lf 113811198828687) (lf 963865988708352046) (lf 113811198828687) (lf 113811198828687)) (node (lf 137451571470490) (lf 9076689871766028861448) (lf 137451571470490) (lf 137451571470490)) (node (lf 5973401685) (lf 9076843004048964386842) (lf 5973401685) (lf 5973401685)) (lf 2105593)) (node (node (lf 120409073901723) (lf 1080981569252753494) (lf 120409073901723) (lf 120409073901723)) (node (lf 46734412161093) (lf 945832893065084940) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 130855171833894) (lf 6376054815) (lf 6376054815)) (lf 3244331)) (node (node (lf 57727112224777) (lf 882782497342234636) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 1098956382188912654) (lf 1679437) (lf 1679437)) (node (lf 132507191861423) (lf 1126035159927144516) (lf 132507191861423) (lf 132507191861423)) (lf 3490145))) (node (node (node (lf 109962438246537) (lf 774708756708950046) (lf 109962438246537) (lf 109962438246537)) (node (lf 1098981675520925860) (lf 675614713446580232) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327403610181) (lf 9003056025554968707094) (lf 64327403610181) (lf 64327403610181)) (lf 140204713140443)) (node (node (lf 114908697043081) (lf 1144013272338382900) (lf 114908697043081) (lf 114908697043081)) (node (lf 16980091067) (lf 639588115450806284) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 891802890870865956) (lf 1794139) (lf 1794139)) (lf 3514795)) (node (node (lf 14832607389) (lf 6346391609265000529936) (lf 14832607389) (lf 14832607389)) (node (lf 179226167279687) (lf 1126008767889588236) (lf 179226167279687) (lf 179226167279687)) (node (lf 778321) (lf 1108019656671526950) (lf 778321) (lf 778321)) (lf 3473729)) (node (node (lf 3959791627) (lf 84671052791834) (lf 3959791627) (lf 3959791627)) (node (lf 14832738501) (lf 9076680867865308987406) (lf 14832738501) (lf 14832738501)) (node (lf 132507191877809) (lf 1108016364310675538) (lf 132507191877809) (lf 132507191877809)) (lf 3277173))) (node (node (node (lf 24740957921293) (lf 783718705078321192) (lf 24740957921293) (lf 24740957921293)) (node (lf 104465954168982) (lf 7305649318299359805448) (lf 104465954168982) (lf 104465954168982)) (node (lf 65426915254343) (lf 9076536759274302636058) (lf 65426915254343) (lf 65426915254343)) (lf 1711438235534327868)) (node (node (lf 1252047979033116695) (lf 963872585778118714) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8523341855) (lf 9076473701182937939980) (lf 8523341855) (lf 8523341855)) (node (lf 14698569883) (lf 1126008769500200996) (lf 14698569883) (lf 14698569883)) (lf 3211543)) (node (node (lf 855771350710796430) (lf 8855148809891132719132) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729259970569) (lf 675618012786769934) (lf 57729259970569) (lf 57729259970569)) (node (lf 1153043565163249872) (lf 1044950569250865202) (lf 1153043565163249872) (lf 1153043565163249872)) (lf 3457353)) (node (node (lf 12684992653) (lf 15972966450) (lf 12684992653) (lf 12684992653)) (node (lf 16040845519) (lf 1099009160492515342) (lf 16040845519) (lf 16040845519)) (lf 66528305913909) (lf 3391869))) (node (node (node (lf 918828891648401546) (lf 837764099630121004) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416622761) (lf 882780298319118344) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631495) (lf 7305793443383040573466) (lf 122609976631495) (lf 122609976631495)) (lf 140204578824383)) (node (node (lf 1269787) (lf 1117004868713644108) (lf 1269787) (lf 1269787)) (node (lf 499745) (lf 7305649320498383061004) (lf 499745) (lf 499745)) (node (lf 16980353243) (lf 108856349179942) (lf 16980353243) (lf 16980353243)) (lf 3473695)) (node (node (lf 1315079681447600132) (lf 7896044233139708969014) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 119310502109321) (lf 738668406764765198) (lf 119310502109321) (lf 119310502109321)) (node (lf 136355549880520) (lf 8560181070686570725444) (lf 136355549880520) (lf 136355549880520)) (lf 3375445)) (node (node (lf 7583703087) (lf 141303217799250) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 9076536757075279380502) (lf 7583965257) (lf 7583965257)) (lf 69827109511255) (lf 774708755769425936)))) (node (node (node (node (lf 2483134469) (lf 819744752848519196) (lf 2483134469) (lf 2483134469)) (node (lf 168229171806259) (lf 5682236760618164142088) (lf 168229171806259) (lf 168229171806259)) (node (lf 120410953392339) (lf 1071964473520586774) (lf 120410953392339) (lf 120410953392339)) (lf 113643749955258445950812216)) (node (node (lf 927837191354310794) (lf 1135002774548742190) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4094124077) (lf 1126015364691017736) (lf 4094124077) (lf 4094124077)) (node (lf 8120901717) (lf 1126034057596928026) (lf 8120901717) (lf 8120901717)) (lf 3195139)) (node (node (lf 981886983952621706) (lf 1080983768276009050) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1459212463857270853) (lf 1107962482066341900) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070935) (lf 1044950569250865190) (lf 14967070935) (lf 14967070935)) (lf 3359023)) (node (node (lf 101716168319113) (lf 891790796242821134) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249052440094493409292) (lf 891790796242960398) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 131957436039342) (lf 9076743949046417866822) (lf 131957436039342) (lf 131957436039342)) (lf 3309929))) (node (node (node (lf 106507) (lf 837759151492251678) (lf 106507) (lf 106507)) (node (lf 31339772698647) (lf 1071939183813246984) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368595) (lf 137454926610454) (lf 14564368595) (lf 14564368595)) (lf 139105067032763)) (node (node (lf 936845489248256136) (lf 927841589735833654) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12684992669) (lf 7748272099076415275020) (lf 12684992669) (lf 12684992669)) (node (lf 1558297154291458074) (lf 1098968476816916516) (lf 1558297154291458074) (lf 1558297154291458074)) (lf 3211529)) (node (node (lf 34636696870927) (lf 7379409277394614468624) (lf 34636696870927) (lf 34636696870927)) (node (lf 13826064583) (lf 9076743917160580661260) (lf 13826064583) (lf 13826064583)) (node (lf 729121) (lf 945863679390810162) (lf 729121) (lf 729121)) (lf 3178821)) (node (node (lf 385035) (lf 945846087204503585) (lf 385035) (lf 385035)) (node (lf 52232104501263) (lf 1071965572495360014) (lf 52232104501263) (lf 52232104501263)) (node (lf 132506789224625) (lf 1099009166532313192) (lf 132506789224625) (lf 132506789224625)) (lf 3252619))) (node (node (node (lf 80999653353768227677749252) (lf 900812295390167080) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135252682399894) (lf 9002749773083725561864) (lf 135252682399894) (lf 135252682399894)) (node (lf 47834326425623) (lf 891797393312628762) (lf 47834326425623) (lf 47834326425623)) (lf 16980599005)) (node (node (lf 14429905047) (lf 1144016570873266234) (lf 14429905047) (lf 14429905047)) (node (lf 17114325179) (lf 693631311784656908) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 1126015366570065956) (lf 1810525) (lf 1810525)) (lf 3326231)) (node (node (lf 999903581552427150) (lf 9298077833243826683932) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 114912455614661) (lf 9076473702282449567758) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 137453047005234) (lf 66528037642313) (lf 66528037642313)) (lf 3440973)) (node (node (lf 3288719375) (lf 1107993268392067105) (lf 3288719375) (lf 3288719375)) (node (lf 122609439662223) (lf 1126034056791621646) (lf 122609439662223) (lf 122609439662223)) (lf 1675407238955171892) (lf 3506557))) (node (node (node (lf 25840603766799) (lf 954857689941966892) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622825) (lf 130851010920456) (lf 16711622825) (lf 16711622825)) (node (lf 118211661586583) (lf 9002893898167406329882) (lf 118211661586583) (lf 118211661586583)) (lf 140204310257855)) (node (node (lf 32437673615371) (lf 963883580894396494) (lf 32437673615371) (lf 32437673615371)) (node (lf 1564861) (lf 1125990076191637516) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 134148203626534) (lf 14832803997) (lf 14832803997)) (lf 3195173)) (node (node (lf 98967322140834) (lf 9150539923744552026166) (lf 98967322140834) (lf 98967322140834)) (node (lf 8560262142083443769540) (lf 7748371179367729233934) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117024664621220008) (lf 1126008771647684676) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3424599)) (node (node (lf 3288670225) (lf 141303620681844) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 891795194289373206) (lf 14027448521) (lf 14027448521)) (lf 1684415537923154006) (lf 837759150552727568)))) (node (node (node (node (lf 40134926016521) (lf 927831143905607708) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987412517) (lf 7231763262812585050120) (lf 64324987412517) (lf 64324987412517)) (node (lf 133055538430163) (lf 1071965573032230934) (lf 133055538430163) (lf 133055538430163)) (lf 136905775554777)) (node (node (lf 82209907429036952849072140) (lf 900818892459933748) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094074909) (lf 1108016359344619528) (lf 4094074909) (lf 4094074909)) (node (lf 16711885015) (lf 891802890870767652) (lf 16711885015) (lf 16711885015)) (lf 3285391)) (node (node (lf 85837127663781805736280076) (lf 1135039058432458864) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111747322053) (lf 1071964472849498124) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038159) (lf 137453047005222) (lf 14967038159) (lf 14967038159)) (lf 3309875)) (node (node (lf 128105521160329) (lf 882787994900373526) (lf 128105521160329) (lf 128105521160329)) (node (lf 14832738501) (lf 1098956382189010958) (lf 14832738501) (lf 14832738501)) (node (lf 1657395039200673840) (lf 1099009164250611782) (lf 1657395039200673840) (lf 1657395039200673840)) (lf 3408241))) (node (node (node (lf 9597722763) (lf 954852741804097566) (lf 9597722763) (lf 9597722763)) (node (lf 65425170161715) (lf 7231817306008113594376) (lf 65425170161715) (lf 65425170161715)) (node (lf 14295916741) (lf 738675003834531866) (lf 14295916741) (lf 14295916741)) (lf 1144052860663513274)) (node (node (lf 1745077) (lf 1080963977066709046) (lf 1745077) (lf 1745077)) (node (lf 4228341815) (lf 9076437672385918910476) (lf 4228341815) (lf 4228341815)) (node (lf 14832853147) (lf 8560172045895129923620) (lf 14832853147) (lf 14832853147)) (lf 3211535)) (node (node (lf 86441664369572614550765582) (lf 8855148803294062952464) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 44535120453701) (lf 1126027459587538956) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827033) (lf 1107993268392067122) (lf 1827033) (lf 1827033)) (lf 3342661)) (node (node (lf 3288703013) (lf 107760797122598) (lf 3288703013) (lf 3288703013)) (node (lf 16040730831) (lf 1071972169565224974) (lf 16040730831) (lf 16040730831)) (node (lf 16443662547) (lf 1126035162343063656) (lf 16443662547) (lf 16443662547)) (lf 3375481))) (node (node (node (lf 95118293049483) (lf 963862690173468712) (lf 95118293049483) (lf 95118293049483)) (node (lf 8120639543) (lf 882780298319020040) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151126) (lf 1098962979258679322) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2089087)) (node (node (lf 1515671) (lf 963880282359513160) (lf 1515671) (lf 1515671)) (node (lf 12819226783) (lf 8559982881516640485388) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 1126027461198151716) (lf 6241820749) (lf 6241820749)) (lf 3375389)) (node (node (lf 1351843) (lf 7527046288075924013086) (lf 1351843) (lf 1351843)) (node (lf 128107132035271) (lf 693632411296284686) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621361844068098120) (lf 137454523580466) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3440975)) (node (node (lf 131404458745999) (lf 945864778902454305) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 7305604289999667413014) (lf 1712209) (lf 1712209)) (lf 136905641074869) (lf 3408255))) (node (node (node (lf 9961448981879765196810) (lf 1144008874291871788) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 33539064487963) (lf 7305793433487435923464) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804116066455) (lf 9002902905366661087258) (lf 135804116066455) (lf 135804116066455)) (lf 9445881521099197104318)) (node (node (lf 10404224882845128286218) (lf 1144027565989544014) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1548473) (lf 945832893064986636) (lf 1548473) (lf 1548473)) (node (lf 9298154428528259072156) (lf 945863679390810150) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3211559)) (node (node (lf 161631833489447) (lf 9298113888429124780108) (lf 161631833489447) (lf 161631833489447)) (node (lf 14698537165) (lf 9076536752677232869390) (lf 14698537165) (lf 14698537165)) (node (lf 16980222125) (lf 1126015368717549636) (lf 16980222125) (lf 16980222125)) (lf 3391835)) (node (node (lf 11879702697) (lf 5682227753418909384712) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 1098960780235423766) (lf 16174948557) (lf 16174948557)) (lf 140204444672215) (lf 954852740864573456)))) (node (node (node (node (lf 11342585993) (lf 1080953531236483100) (lf 11342585993) (lf 11342585993)) (node (lf 12416622757) (lf 1071934785766670344) (lf 12416622757) (lf 12416622757)) (node (lf 64327403610195) (lf 1071972170102095894) (lf 64327403610195) (lf 64327403610195)) (lf 9445854497302812229816)) (node (node (lf 114908697059469) (lf 963869287243235380) (lf 114908697059469) (lf 114908697059469)) (node (lf 8389107741) (lf 1126035155900612616) (lf 8389107741) (lf 8389107741)) (node (lf 1777877) (lf 1098968476816818212) (lf 1777877) (lf 1777877)) (lf 3350935)) (node (node (lf 14832345243) (lf 1144052854756982908) (lf 14832345243) (lf 14832345243)) (node (lf 14228750533) (lf 8560181039900245147660) (lf 14228750533) (lf 14228750533)) (node (lf 14966972575) (lf 137454523580454) (lf 14966972575) (lf 14966972575)) (lf 3391803)) (node (node (lf 1044936279962452104) (lf 738675003700289562) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14832738445) (lf 7748515294555805351950) (lf 14832738445) (lf 14832738445)) (node (lf 16175194345) (lf 1126034060549718086) (lf 16175194345) (lf 16175194345)) (lf 3506545))) (node (node (node (lf 1171595) (lf 1116982328389730334) (lf 1171595) (lf 1171595)) (node (lf 34638307581975) (lf 1125984578364981256) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804037) (lf 7748371185964799000602) (lf 14832804037) (lf 14832804037)) (lf 2072701)) (node (node (lf 47832447049751) (lf 900822190994817082) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309023) (lf 7231799293808627335180) (lf 4228309023) (lf 4228309023)) (node (lf 16846151899) (lf 8560181053094384680996) (lf 16846151899) (lf 16846151899)) (lf 3375377)) (node (node (lf 105014032031887) (lf 6420178592157042720796) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729796874311) (lf 1126034056657403916) (lf 57729796874311) (lf 57729796874311)) (node (lf 2105565) (lf 130855171833906) (lf 2105565) (lf 2105565)) (lf 3260743)) (node (node (lf 11879686309) (lf 127550328455201) (lf 11879686309) (lf 11879686309)) (node (lf 131405666967695) (lf 1071984264193310734) (lf 131405666967695) (lf 131405666967695)) (node (lf 1126035163149394130) (lf 1126035163148370036) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3539321))) (node (node (node (lf 112711552868493) (lf 1134999476013858856) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639157) (lf 130851010822152) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748119) (lf 130852218880026) (lf 119311441748119) (lf 119311441748119)) (lf 140204578889967)) (node (node (lf 1515657) (lf 1144024267454660680) (lf 1515657) (lf 1515657)) (node (lf 516157) (lf 1125984578633416716) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 9076897052742051069988) (lf 6241755165) (lf 6241755165)) (lf 3490077)) (node (node (lf 29139809902597) (lf 6863008546213539004462) (lf 29139809902597) (lf 29139809902597)) (node (lf 128106595147913) (lf 1071941383239188494) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803273) (lf 1108019656671526962) (lf 136905372803273) (lf 136905372803273)) (lf 3227987)) (node (node (lf 130854635823246) (lf 141303217700934) (lf 130854635823246) (lf 130854635823246)) (node (lf 5436465169) (lf 738672804811276310) (lf 5436465169) (lf 5436465169)) (lf 1117027414004367540) (lf 3539327))) (node (node (node (lf 113809185431691) (lf 900815593925050414) (lf 113809185431691) (lf 113809185431691)) (node (lf 138001394393243) (lf 1126007668109508616) (lf 138001394393243) (lf 138001394393243)) (node (lf 9076770979996205891734) (lf 1071972170370531354) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1056889)) (node (node (lf 120407194837147) (lf 1117009266760155220) (lf 120407194837147) (lf 120407194837147)) (node (lf 2105529) (lf 1107962482066243596) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 1107993268392067110) (lf 8523604059) (lf 8523604059)) (lf 3326247)) (node (node (lf 22542605918217) (lf 639588115115261964) (lf 22542605918217) (lf 22542605918217)) (node (lf 14631420108) (lf 891790796242862094) (lf 14631420108) (lf 14631420108)) (node (lf 138554572898476) (lf 1099009164116394052) (lf 138554572898476) (lf 138554572898476)) (lf 3375457)) (node (node (lf 11879686289) (lf 7231754255613330292744) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 891795194289471510) (lf 16174948497) (lf 16174948497)) (lf 140204310192311) (lf 1116982327450206224))))))
set_option maxRecDepth 524288 in
private def p29433 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eec3a247778f921dda3a6c7c90e991c7e3e4871e8eeb1f543ba47858f261e9a369c7930da51ad63d786b48d5f1f0c35747838f821e8a3c0c7c10f1914ce3c285328eff1e0c29947298f0214ca393c77f0a650bb639482ec8d3b1c9c17640038d3a000a347c68f000504c60a8813082670544099413582a204d204cc155013104de0a881369d5b1a0c75e45d98d0a1762720c6871c813a8e14c8eac9cf705547514e5b8d0239ea725c49b1cb516c634485b09b871a046e146238d0e188a33cc6830cf1188634386208c3f1a1c30f461d8d0e18720b6c15702d905ae0ab816a82e3055c0b846778d0619da33ac6830ce919ce34186728ce31a0c33846558d0a19523c5c2af1c951c0e3dd87028e570bb4299878b0e553b7e08d810c8ddb1bb437a4e0f9c1e058a391c72305d91cb6176872d0e553b7609c808a9cef04e473b4ec1813a02220efc03d1d8107760ee82f303bd1c3e3ea870e9db737243774ed9817204226f7cdef13911af63be86bc9daf11541944ed58c1a17c23b8c7590f3a1dc2769c4c707091ec63c987b09da338140bc46ed8f821bb40b14ecf9b8a1cc2766c3870af126664e189c904722662765c1790d33000c34c86fc9d9300d473a4ec7889e3b0a762c13901a53b0e194873b80061cec3e1868e9d8304e40474dd79c1605e235cc07d0006375c35c4ebf83fe02b275ec5130cf11b861ff8207015d0b9609a86e10faa1afc36b809705ca045a75dc3f509ca151a2cdc6810b353ae60f385988bb3176427686549d6f0a7c3234eb5892a145c1f785469d67157c2b08026871f0c1c1f0838e8d8314cc36081368693123418383489d6315dc18f411982aa012426f81189d5f054c14d804702313ab633e84d90b921922755c5b70872105a754c01f01113a9e37f81768d8b1b14396874a9d4b1e7c361c7890d853a8e0f983eb012d1a9e14f815309c21a9a322c1530c893a861aa831a8c8b138414f86448dbf1e2436f4e9f8b66152a375c5b71b8d1aa635486ea9d37154412e8e1c8d471a8c74d46458c8a045274dc76b08511a9e74d86458dbe1a9c3e786448db31b6408b459d83ce167274ec0cf01c93a6e14f81189d3300fc00346c19d2a1dfa352c6a50d813a5e3ca8e958faa1b82749c0850b191eb63e187ac9d231d8420446958d2a000a38ec71d043505be0ab816e9d1f02e42ed4e8d88820c7a745c36906351b6e0a986da9d1308cc70f479b8d4a1e6a02ac055000d3a1e3de87478f3a1d1a742c7450f761e62382c6a90e093a0e01d80068d431a843a6838c9d0301040034e7f864e0c4c73ecdd50e7139ee0f983eb0b391f1e3e487c69c1f383c0bb47358efa1cd238ec71d0f761f2a73cc1c90af539de01e810e9ceb10343b0c0030ec21e4c34a4e09803a1bd4356c7c10d591bfe37f8e09064d39ce11c8de89ce311bc1994e6f8d0614742a34e5b87ea396a736c6d90231040608080068207040c00341bd851e06f2724c5331c9210aa72cc4e91cb139ae1688e649cd30b443044e678d061a242c64e6583ee07623e9c7d30faa1f12731c2a505920c0a730c2d1048d397e17e82f103b139762da854a9cb70c5c1b84e598a22151a72bc3ef0a2239442a383771cab126c18f4e53847a09045784e5189c6139418f47258e4a0bb2722ce4505d9393e0ab819880c700e40314e4d8b7218023c5c6a90f151ee635187b88db314cc36c87c90f01392e2798061025139263c087698f921da23c3c6a70f0e14ca386c5050bda1aae299877f0d561f4c71141bd89ae06f202cc059000d06f60de838f0e1a1d4e3c487529c8f068c07b4e458e46390e3ea87d28d8f1f0c363471b8f921c6a720c4a10c411d7e07d875f0da31ebc3684e3f8aca188a0b4c1fd055205a40e446db8232087436d8e3d8f761c7271dc5b90a9538e615482269c6f0aa40fe83029c6b055c0034e3385920a0a717ce2f017525c64b886c69c6309b4717c49f01c938b625180e48def25c437b4e2b8e7a38a63d786b88cbb19ec282865c9c4f197c3044e258cf6142432e4e238cf61972710c7c90db1387e3408e1d8b360bb43cd879d0e4d1b2e21b84168d2f030436586970df605da3b6c7d50ed9386e3ca87558faa1d5270cc5b91c2f055c2a54e15844a05c2385c2ed0e4a1a8438581bc9c271bec708c7930d95381670283248e831df43a046938d26000a707cddd0de93836384869b80061a6634d86988d3f1a7c37f4e0b8dfe0ca4704c69f0e851a46348873b06511ade3e186b69c0f11bc0694de99bd205e2702c7410efa1bf2701c44d1c030ca46ffc40d1bfb1cec4b8c7c30eb91cbe18a868d8e5e1a34345c68b000525be00981668a7f279c4f786870d06150c29f8443139a1094204896f0bce25c2379c69f0de537ee34486851be137e61cd831e9bef37543ad4dcd800637340b34df5841a37ac20547638efa1d8a6f9c7930ec137c61cc85789bdf08ec4f84ded881a083c6f5c7630efa1c5a6f4c6f70d221c4c1074de79b8a1c4a6f2c20b1bc71c4c34886f702ed378611d820e9bbf1c446eec7c10dd9376e10b820c8d671f043594dd9886e02ea38ac7930e29375e3d786929bab1f043974dd384f6083a01bc037013a02326e8c1651b9f000c6e6c6ed0f821a2a6e5c037000d37263e1873a8e0f1ebc3834dc788de10626e2c7c30ded370e1f381f10aa6166a6e0c32b06dd) (ReplayFast.packedGroup 6 0x3f8e28f85210b213f860fe82a305113f6e7ed83149fbf1d942044fdd8066000a7edcdf708153cae0bf81751e561bd27ecc2ad0ae2176418f44f189e219527ebc33b0ab60c943a0878e9fab10dc18f831d082a105c1b3850f1d693f4e28d81489fa3032419486cf8d9e1d0a7e7c4931f9b145c1814fcb8cbe18027e4c4c507053a4e749858a9f8f00fc1c145f58bea152a79dc5fb1e753f1624b86209f87124c207847c8ee709bc3b94725856e094c3924fc18f8e191a089c04902253efe28c82d50bfe19d27dec39907013eee10380b08d0706142ae868302ed3ee625286229e6313147984fb787520c6a7dac59f1f623ece16c858a9f63167c2c74faf89ca13ac20b4fad886602ec13480e49ebb167c2be4f0980760e7c1c042f585ea3d7277ac2f51de93b9e17a8ee69d770bd478444bb85ea12ea13fc2f504fd3ad617a8eba9cc70bd475a4e5785ea395a72cc2f51cb11df617a877c8a8f0bd4731430385ea151a144c2f506050a1e14382ef05113eae1c383ab07013ea6015869a9f4f173c20587630f513e966f5820c9f470eac1924fa182f605ba7cfc50d058e1aaa7cec2c70cb51cae28682c70e553e6e2a48635020e18da7ccc7cf0dbf1b7c08a4f97822e39ec36ec6a50db93e562cd879b0f793d560c281749e6f08e41054edd9e6e3ae2766c03d1db9399e35b807a8d8b1b141a54e0d80260c426fdc425062537be6e7837093e70e1c4f8c4a706fd27be019807a93cf046c05d49cd807e023a4e4c0131c19270e02084c7070526c608d810a931310e420a46d98bca388a14dc1530536013436c47918476375a399c01306291a260c081748d0f37dc20446838d3e1e42180c17b1ea90bee777832885eb0bec344868306020bd40ed858b07960762342c17b06e10bfe70b81c885f70bfc34486850a9615e41d082fa8a7f396c7528e7a86e3004c0b142ff9cce1a1434485790af637ec4e683a1131200441b889c9036a0e1c17f82f5138627c4124853f13ce16f44f9453f939a1a1c342853f083610944f785e3044a08444d8453f8806273418a873313e637cc2da853e938716e44f949b19d3626c24ccc379000d0dc67338371138608a434386831bde266423b86069cf31e544f4ce430cb5277e004869a85f71a24342830105f6055c73c454580760e841c0437186e2277a2a1c7590fb50dc66fd86890d0e1a142a2854306020bec2b3857b0af215a41b883a1032607224efcdfb1d9a399c34486850af20e844e689df13d226247c9c33b005e00447924f9186760c447c7ce7d06493b3634486851d993e362c4867884cb09943104f8b89de0a940944f8985ae05327c3c49b09260cb27c2c5bd0992105a7c1c73b0649156630685589f030cd42b54f7f85a23bfa7bec08f01163dee0fc80b09ef31d8c2064f77889a0ca27bac2930c923dce3e387249ee308ec0bb4f6f99da3db60e88b949ed70b341414f69848205da208c445083610427b3c4c91e4d3d960da8ef69ec70a0c31e4f61847a083a7afc4c90c793d7615481f506053d6e306855c9c2b055c70a4f598476082a7abc17b02e93d56108816e9e4708ec0bb817b1e453d4e0c9816e9ea31ec437d4f239e4605ba7a7c49908f13c862288f209e9b11341934e459c8a196a7a5c21f02dd3d260c9835f0ad53d1e2048335088a0cc27a2c00d14813d0e1b4831c9e8308f46e94f3f8e2a1a5279ec63b0c6e0b547564f3b84ca187a79cc3bb06af0d5c1974f379e321bc2127c3550661092e12782f104953cd613d8de09e6711141934f318b7a105a797c433082d28a611d8a289e5b15ac2b3826f0c3d065e0cb861e897712cc25d85469e57377475c4f2999ee07445cf4f278b7a1062792c68d06213c8e108820a9e4309040644f1f86aa0c7278ec34f065d3c6e1a9832e9d7305fc75c4f1980161a6a78bc1d11e2b09040bc4f138d8e0322788c6e905d938de71b87b29e1f07440bc4f0d8eb214ca785c35306613c2618e831b092613ac2a34f07892e187a782c4a708193c0e009800b14ad3c0610b820a9dff098c1244efd866a106c18e4efb8be215540bb4ef986760c9a71fc5f10bde19ec1608e3f0cb53bde0bd816c9deb09fc7734ef386360c7c19a841b1de30c9c777cdfd08113bb670886949dd71a6c38b820a9dd304e40444ee58f36166a13fc27f1dc93b9e2da863d0c76199c32683029dcb0a041814ee38cca162a770c7830e213b7e108820c9da70cf41934ebd830e3ae600581629d6f085c74dc20b1cdb377c0b34e61884a102271fc7870fb938de3b184088fab1a3c3e4cdc9064d1f0e0ab8e5c8f8300e476f47bb8cae17ba3d7c79b0a650b960a982e48f4f07c474d47a382a639b20dec1ed03791b6e14b86da8f3b0984730479380823b4a3c6c6811d710d261f08348871f135c1c747898cfa3ada2cec6810b391df61338e368ee71a1c71f46138cfe184a308c67f0c21045e0a98116822b054c08a411382a6044a32dc67b0cb5196633d8658812b055404a460f8cfe183a321c67d0c85026e0aa809a812f055404b45978d02165a2cac6810b29192633e86488c8319f432046478cfa191a2ccc6810b311d263c487728e431e243a446e98f121ba2001c72100051c6639087188d9f1c8436746d58efa1b52366c77d0d991ac63be86b08eb31e743ac47518f3a1d423b7c7bb0edd1dae3dd876a8e8b)) (q (ReplayFast.packedGroup 6 0x3c01781bb1b9944d60c090608ddb06043768688a267109480a5131805a000a6fed1071bfa4052897c12d01913bbe22784251dde441a896c02f0d35377e6ef820ca1ef062438287a09fdb10947f64f37805a1a6a6f3cf371bce43da03cc6b700f144ae11c8f0ea2530744739512788aa0322892c4cb07093e3e19e8f8ea14b0cec3a18737064a3eac852512398e609ec69c50f7830243da890c27b206937ae6f5840c9e273c4c389469187561a4288fc09100f5447632f858ca23705ec7b850f7847205da343c6870e653fc63a187651e0937fe2278dff220d3e3e7c78ff094970cec52550cba1ee058a655ccab030a324a6f6c187219503be3ae8ded0d8e03bc0644e7d867a109473e5119867a0c9288bc33b1f1e429288ac33d21a1444e0fc8288806f072c01b5111889e0ca2348c44f0d224052887c68d2155443631f8634a2170b5c0a54fdb870a0e0425383871fb544263b090149cfb0c4c73e9107889e0c9a882c5350a7611ea881c03b21860c0c1da8380a203111486750ff8402081c03350fd870a0e0428784e5099943ee1e090c28d631ac437850f98542089a3c1c0130f053e9680a827b1f491cae0a8872aa1ef3b6c19250f59bd61022879c33d1e4943c61b58026a1df0b2414450c3872a430a7e6c38520963f32876c2d50b2143ae16b8590a1d314540a450e7806a09ec79f820ca1cb01941578066a1c7049405d50e18b42163a86fc1f9015d437616c8676838f071c0e082888f0737746ea878302ca0c4c2aa85cc9dc33b842e750db89c613ac1c14f519ea23b5286cc3c30665421e10b8f58885f10bc20a475b894e421a203c75b080d435e1e190d5870a40041c050d380760edc1ca83809e0b0ca41d58f05070943467c783128eb71d6c6ea8732a15f0cec8574fc9898a3f247d783849bdf060400990d1034a06bc6f750d183021a2437e86f50d3637740d581628e2337743888dda8def1bdc20450cf86be0cc2866c6c701893cde10b8f36a19705942e3855ca19300d413d8f3f1bb5431e38b84a70e6a0e0c862c3870e65430e1cf8302a1833fa41c250bf81ca38b485ec499065942ee1e18544a1730f0c81250b7894e42d27efc44f20ae3f7a85ac387070542ce1c390b1866a3c92395c67b0e55406e006901a8f5f1a043d74e1d82aa38727cfc1511f3d0a6e26f829a8f4f19fc3d341bd87c606f284ac2b721290a3e0aa828ea04705548114725851a1c927f3c34f1fcd40168028380a13f07cc84f5061801e4182089c4df0225191633e8644a0f30fac83c502d89c240b20cfc441063906760cf82fd03393f0e2878fc29c4f16e47134fcb8b723f2a82ec2d320b940fe16d903ea0430b6c810477389421dca7dcc2711f713cee24b8f3a9f770ffc7dd5007859e401a857c425215b3d342268eeea15700341a38312a1530fcc0564ea187323a82853c59f0ad1429619d8e0ca1470bcc17e8246a143135c1c6509f87d6025c7529078a13b1154193509b8922153c308509983ea076284bc1c502d9425614682530d390a3e14781eb0e59424e18a90570e6d42463cd85988bfb17f42a5508f88ee0cc2846c5bd0a9538760f983eb1c39422e26a86408f5f0fac3d78e5a8d431a8439450898c8627a43e2508780760e0a842c44d1de5420e312858aa103167c2a5907f0c4a15e283fc59f0b1941f62dd846d083141ee1e58384a0f307cc2cc507780760e841c146d78eea1b5a36ec6dd013541d626a84aea0e7064c0b650718c2a159a837c6150ad11e462268790a0db1b7c176506b8e52388408a4fc19f821ca27cec50d1f391e262708788a0d31cb43d08598a0cf1dfc832c76f08ad418e352869ca03f407c18150618376058a4a0c15302aa05444908021128126fe287847a92fb054c0aa802f009d25ee4df897d030225ea4dfc17f030e26fa4d9c9cb042e26ca82fc4e902514176068851b029502c60ff80b0a0b700c4001505987320e0a82bc0350005415619883ef0665414e09680c0a0a30ac4827c1f5039141362dc863ca0970e0c1f68384a09316d4325863aa08f0fc42d84fd98afa3f642c050458b6e385a821c437063d3fc60068ff0a083106c05d503f8a4219d27e7c35106393ebe1f685bd1f5e16f47938fcf082d40f6217845f082540ee28883828d231a443ae50398cbe162a81bc4511bd940d622782391bd939b60008e6d041940ce30a85dca06304540998e950dad40be28682c7026940b614f8648a057045c36e8096a0533cfc107500b87e6402a80dc3470c1a0c4c80d855ca04f07140b8502586be0cba241c2d70a42161433c447f890614dc23f502387ca135c3bf50218a42053a80fc49b09260cc280ec1c3037e0a226fbc4091bee0c4a2ecc2ad0bb1406e39a878ea03300fc1e283809d633fdc2d883ff004d178e75885e2a02f0f2c1c05015889e1022809c51107a9404608d8108a01f0b6c290814ca01b1714602500b83f20214056500986760c42803c5130c6619d27c6c2d91f19401618f83830636126c28884e320070fbc1815001865e0ccc7f4c50f1fd13ffe13182469ffb05c4133816c9ff7087c0c7c18f02dd3fe6049801c9fef0fec2d84ff59a7a0cf46984ff38a3a19da7f8c33d06213e3628e8f8c9fdf144428b84189fdb0cec1894feb898a3c9a7f4c4951d6917d62fa82649fcf0e5c1a883029fcb0b4c068851b029d) (ReplayFast.packedGroup 6 0xc2c0e8896d14450cb60068013017a092c2a6832d23720894650432d84720034009801101ce02f42018cd919860c34185815712da282c54b803b044a0f0c3e1816f21fa0cb41368e2c873f02f4125840308fe2c8c228823d116639741cf4a098eb60c3c50491bb233634ac72e800521ae348a7d0c12d10593ae66e78eb894130c3c504823d08a246048cd8a4fa06e00fc5bf4999a33634323adc30f13321094527875b0022004c00690f5084a336465091d715fd336611c827b041e1c5c3b191df0812440454b4cc395da00ec86b8cda8eb7293c4cc830f084a43d4212919b006a09ec849838720322e240968cc30ebe1d6c57f4cc3a2624532527c999084a0c3c52780110026003487a8b23998a2a1c0c98fa0949f2664212830f21ea28268cd8d0a93330c3c59190331986003400880bd049642dc527815713323a0c57e499982ae08f4006801123060c34185896d234228224b6d02506be26644b64a4f949e42e466c50338026330e8dd903296470c3c05e824b080611fc6ce8d0908a208f445990c1198646ac00891a11645430611e84510026465c8c0802d1762372c59150b799be475c59e5033a336349a7d3d19b1a510e7e8d98cc6861f0e7c1874ee78eca1cdc85b439f873e38ec8a28ee71f4e16e40099173083645d410890e69dcf3b9c7d3cfa7000a435a7d3c00502ae3e9c00886d315d53e9e8cd8c9c9dcf00140098ee7084a435c8cd8d209dcf004c8a691711dcd3de600290c09dcf416c8cd9093070e47421cfc5b901ce02f4201839f0c2a39740028fa70cbe3f2c30190a31dce124c4df847b078e0e12773c5b90c2a197c30182291f9611148ba91af04220ab412f820b1c663b9c7bc87169f4f0e7c3e18cc1073e3e9c20d864b235d3e9e1cf80bd080618542dc864b235e40cc1088fa70452180c3028661092611ea7d3c01304163a6c38b81b50e6a43142c0439f873e197c2dc80bd1c76055c00291ad084a02f48d68fa7192e08e413d91db041e2b9c38b8763229e102a7d3c217218e09cc31e8637094e18fc7d3517184f6431e10b8df5218e376a8a5c7650e6e452a1cfce3b02ae365c8b18cc0861f47640738403061e3a7c0ab8005073e0f0c8b8439f998e467c686430f861e0f0c81291dd084a0e7a8eec40301ce47548ef876504f647728efc3c30812111419951dd8e32083c11c8b8b14ca003482d439f9a522a74006919a861f367c2128d0d04f608e48ed820f164e1c5c869803b0e6a1d8c20584a707060e141c3839f078e0c3c18a873306060cd40068cc70c3215b40c98a88a3b700440169028a35b330c00991aca3ab00fc1e290fd23a94766692919b0022004c59d8cdd23af00ec71a51d5878a0cca8e9c03f218140ce2d99032a3a3342480c8b86a39f192c2c051cd84763c3a8e5c59f0acd472619d8f4d0e7e1d0c38a8f238d3e3c8a6f0c44d1bc13e066e48dc5064a3e040ba51c7870a18c42c54ef1884a3bc28e2c2f3050537de0098df6a38708e40bc81ad041d4706227823d1e260c2c8d88dff220e1c5c39f8f61237f384407980c89e27113c11e919701de03d40788f131ec103be22780ef081946f680a875d0d8e113c11e80c4a37700d48cb50f584f645fa81bcd0b04f6114411e90372302129c5bf907b1a0d3e865929097198937866f084090eba1d946e287191eb208441048fa09bc3113487a8de08183054406051b99942298c7a98d1ca36f113420451b587963ec28d9c2251ea62a228d8c7410ec6441c1859014a263004489851af8b6618542ed51ad983246ae8cd8d08a06f08f481b51a98326425a8d3c64b0af125c64b88408a34b0bcc75651a38b3e15aa8c5c1b1035e37a20c7c5dd031e462a7c0c17b1f01468681390971bcb08440bd8de4a33f004c8cd519d85b619e28cdc03504f640a28cccb7304f645228cbc451047a1a5473a8e110e2a03240798f60a32b3cfc7b0516d8c9645b4824518d84f646328c9c64b0bc146467e9814907820cca8c7c62b0b01463611d9148a3171274310518388a2102411c918289cf139c2bc518984da03927a3c4251e8d1db63b68458a30f08f48b45185847208f468a4f79894e3de28c0c031025a460434a40fb806204b407d8694a28f451c30046f79e2a114437b51838eba1d946e2871902ee0c047ac4f3780223cda8c0ce11019138de2128e36a21f0034887517f88a243d47b0517d8b6645d28bdc5651c8145e6711813722ef1aa43ef51758c2a177a8b9d057229945c687e8332a2df18543004fa19f4205da8b6c63522d70b3c33c516997b608e462c516780222cc2765c2391d95459616c85891fe540a611c90289d0f1844743834aa2c7004c8645161870e38321e7c3cf077a0c0a8afc4cb20ed1e0e2128013042e1e0a8aec4cb0705456e0d48166a2b3101406147838f061a2a8abc6fd02ed45567ee914c8da743ec25f84b5220503ee36980fa9c6f114411e8e371da943ee1c290fb0705454e0ec858ea2a30b440ec514f894e41da3afc75f081542de85b8314a29b1d9439b8f479e8e0c4a8a5c733216f42dc205512984f644a28a4c1d11bd1451e30282d51fe545161ad84610661430680c83c5065e43041995143840e08140135141859a052a89fc755076144f6789820e8e1f0324079820e83a71c3c0e9513b8676441a39dc73b220d44e60178035159d449e0969126a26f))) (q (q (ReplayFast.packedGroup 6 0x3f5e7d491569ddb0a947194e9d9dda03023a9c2631d3901160c080130676445c7eb832521a21d0c26b869f02ea3e0c02283e3071a1d4c3cf878c9f3f0b0c09a4efb84be43ba119c7ad1b8a3724226823b1df63d320c1cf35006a3cfa01bc1d100660024049869b0d2600dc37e87091c523c3c0ba81b313de01dc1158233030609ec13a850b05da1ba40994e1d88723e7c2db841522fa143c70e8480a067407c1ea4edfa1b63b7a660cbe519b611546604fa7851a3e9a80cc3ff0b61405627a8128a01313cc0944fa784b21c8a7d2c51f010605227d0c20701593e7e2db84169dc70b440fd8288879b0f347714f798b3e3c4e2be857905623c1627686549dbf124c7e64e7389c6124c71bc50f0605326e64d831c9c3b12942ef44f7824a13da6f2c567040a393a6e9c2d30491330e8258e6f070926c600289b099370c7c7f48416966710946fb4aeb821214540864ae783a2344207ac0f502ae3a0c57380f502ae1c3c008800115d63a045694aeba3621bf438b91c295cf03d40ab8e8315ce03d438791d3002208e40008157000e01045518f0f15be1bf43e1876315b610948ef4ae781ea055c741870f00220004573804115b12b9e71a80f58e1e004c0088001166603d42278ff10d3e1c648e140f58e1e004c008800101ea2bac5738c3d22be331a575cb3321ad03d63878013198200043878011002600345758a4d1886038407a4b33807601045654a4f884a3b9a520c22502dd1ebe0148fda8eb70f2c7ed470f8472462c01b40f5807203d2380c1550f5d1b6e3408e1c8d4f19ec7cf455d8cfa1a9a25bc3dd0b390e7e020915c846b0104892422d84e6043a07ac0f5098243ea0e9c4a3217903ee134822681ef07440198eca81eb43ec25b910281e313041c24037a05206b47654001806e113c07d815901e20cec89d8dfd1bfe3bbc39c873d0e7e1d0c210841d2382129c6ea87810da21c1c708871522621c3c1168239046a03d4000827b041a084436d816f01ee05ec09681710ab615740da860f03661edc0f381d281eb000c8048029216903c607d8e3501e200dc07a827b007600fc57c8b8300220e7c7ef40fb806e00d407d833b227637fc39d873f0e86129c00880130e2a1a7c8e1907715c103ee13d8035006e113c07880f51936004c0018fdf0e861d941cf875b170500de01b91d70e0100de07880fb002200dc3808157000e29045278b010f862bf471b8e3b15fd293e01b80fb0e02055c003803f002208e45279129157209ec3e1820f156a1c5c212876323bd293e8948ab294832be411c827b041e2ccc38986c721b200fc222912f15611c0607d8013006e0044520803b23a61c0411c90d723312906570912923a62a923afc1711bca05b201bc0fb002600440008a4f006e2bd464b81571b962dfc096827b0f863424212914f0ebd00de07d8011002600dc01f8a40806f03ec0088013001a00dc520d129148100de71a8ae7148e330413d83cb006e39ca527c0fb0026330c01f8a4e998734348948bb4949f38d46634a41955a2db45048b7e93330a8c141496d8c9618d23c1c33522c11a461a381871ff103ee07d919b0d2200d48cb87831712348c82d827b0eca0e7c8ef4783806a00fc86b91971a451a468cd80fb1a16114411e9181149d03ee8cd878301f625b471d89991716416c3b28d251d3e1a448ef4999807e38d4651496d82ae25b23c1c0fb2336325c0ab8e3b13310e7e01886951c2204b41cf40fb94821e0c71d80052336435c01a8f79000a09ec5c2812d20b603ec34a914b080a384406147839482466c0788d05006a1e0c684827b0b72192c683865f198618d45bf84a701f5330e71d80050b720f2c1c28381207212fc25a83f70606185c21e864b0bb529062018a411332466c13d8cc3171603ec2538d2507863a7c66cc0050709330e07391d4948343247d34a09847246824b6c00523361c0686b8c9c861f00d434d87171ba509de1d5837e81e3153418780f501e21c04504800d0a9a03d413b819312da298a504c013194225b68e091bc8e0303c42a6830f01ea3c4c01a8fdf04f61a6c20d84250e2e349c1068d2b042218562da919281eb03d4077427782de084413d870081e30c3c07882770c2a1c6e0ab8e9e8c2b16cc2a680f5002609ec30a841b22ea0844380c20d23621c5a30ac6150b660c8405e8403202a1d946518719041e083411482110c0a180c2ef8661087a11ea13bc54d061e03c407a800d002609dc52081571c76299213bc54d061e03c407a827702ae064c71d816f04223e94348c4251a5109de0098011089e327c5708425226600ec3ae86c7018604ac0968b67013a1a4404540f5801a004c227823923621bf438b817902ee083c10581e304ee09640c587010e36087489990cd0eb903c6187896d0b6600d47ef827b0d36106c38b8edf22e903be2278239141203bc07a80f12279282611c844f0d2a39d48df902892db0c3c4b684251fbd25b601a80030e861d9422786951c221d6c8cd8b87025a030a3adc03f1e090e7e8ac80fa865b1094001914c861f0c3c05e824b0eb628240088013001a0e7c196823d12da039c05e8cc30b6a1f0c2a58f7923223e845b34cc399462c8e8eb8b0092db08f4009801101ce02f44b68e5d0f863de48c8882d025a466485d8aa492db039c143827b0806039c8ea823d001a45fc6f488a9061a) (ReplayFast.packedGroup 6 0x5b418d85750ad525060df820502d924fe01e81411ef924f638b8f60927707443e44939a1620cba49bc33b1e4924d61c3872e926700fc80b493188a239d2497c1850f9124b60078dcc92570c5482d873692530eac3c9492784f606ca00ec01d12471ab4345492182fe1f2e70481768e570a5439546ff8dfe05e23e4c69902e91ec639f87b11da9059600981648f3b04dc37487dd1f391dd63e487128e8f0e6418d4721801605fc6e847059bb6002c79f4703800a152a376c64b0c6d1b462c381da8d93042c14146838c1a1a0a362c1d10dd91aee0e881748bff10ec21f83028beb09bc298c1fd034114be19d8e7e8a5b05bc7f081708a53127420a44ef893210ba1a5c49901a50ba618f836e85c712546e0424d85e2157c3108e9f0c45087624984ed0605069e3028674831718a481f41898922005c2aa86c5013105ae269810182d61ca2029c10100a50296191834a80a7054c029815102aa248400f893b014a20144a085310a5208743ab81a703161794171818904990b8e402806d07660932132c3230765062e0a8815300a602940aa8921100a062c126c24d1285062e10e87570fb2014c0a9815102aa248400f893b014a250403685310a5e0ba41718529002a062c3de86111292388c1d9894b0bf206220c5c7470696062c1918e23128a17fc4a5421d82a2054c0298015014a25040aa8921003e24ec298852f05d21ee43a28265128608740c5894b0bca17e44a485550c2109960a98151100a0554490824d80fe001a0d3c805034d08763a287b900a6054c0a881551242007c49d80a5128201b413185310a5e0ba41718529002a062c2f28e230fb61d641d98323128a08742fd86111291062e0c4834b0a9a15544a484a504c906261918945019e092a052c05302a605540a88015014a04044908941003e3e8449d89470aa609344a190a9201607fc49f893d03121c0c3cc8dc283130bac1748189031607440dd897e849b154c0a881530a6214bc277894b1b860b54131879f0e420d2c1918945019e17fc12644ef8aa6130629882eb05c614a473c859a82d71ddc25740a5814a05ac16980cb0a3e053a0d3c54d0aaa252425285f482d7014c0a98151100a3a0a052c0a502a60544029815502d604044a28499014e069a10ec54d0aaa25242fd8fc4834f05440a9894500763c2471b838482d724847f28922814b1114199805302a605540a88101124225044a180a50646263c0b59151127d05ae0e889b882470b4c03b410383121c143df405380a6040616980c784c601de065824680b30abc0e4405384c603540b5805300ee046c08e805904c6027405a80b301c2151c0208123021e0fe472c808f015901de173852d016605440aa892b018e24e405a89330b920ba403b8159034d01de059815102aa24ac0638939016a24cc2e487e301aa014c08e811b0206040403b8927037b07f40e441038a5a0ba4173815502a22494081892702b6069e06086488207098c0d340c781660354029811d0236098c0aa8151043a031c4938103004a05bc0d3c1c902d70bcc123410382aa054410e80c7124e02d449980b301aa014c08e811b0a6214bc00a892f02060c740b78775007a1e742bb8929037a24c2081c1c9040207f42bb8937124a370c49885530f3e0c1c390834c818f05540a8821d0fc6014c0808077836a055405a8151126602cc49587e301aa014c114892d0346069c494879d124a05ac0ad89950eea040c01e8935131601dc35d8e11018e11142028413135d087605a80b300a6047c08d80590082098c07080d502460fe418184c1021e05761648246813b0b4488940598082016202bc1ff0391014e02b805300b30544059830d0eea0abc0ff805b003e05bc0e440538166015c0298059013a1dd202cc26300b204a406a82ef048d016602b84ef09e6049c02c8123836a054400f802102d60c64091815d043a0c1c4198006843b20dc003415d9062001a091c987037626b2060c7cb1c7a087202cc52f0a5a0ba4173815502a204a405980b509e613d44958933126224e42e48ea30f9638f43b5821d0856056c1838925004a24ba02bc03f00a70544114805700b2007c01080d5016602d40b586c90052014c060895512b2048c18c8957060e261c4cb89ad001e3a72091c3f900ba0be405640c182a203040dd89810246254c0ae8e9c8247058474e40c182a605540a8899f1316265409180c08d93054402b8059061a007c059816b01aa098c003882b104a428c0ad8547133e26ac13d821a861b209c003421b905e001a02cc05902aa054402b89270452035405980b5061a39ac49481a3125a0a94094821b09e624c2186c15102aa24ac4938153124a05ac0ad899f1316265401a905302471b2471486d11c8e01da02cc15502a21f8c09180591261048e0a8815502463bb4496421b82aa05444998387004a24bc18c81bd860e26340e889b48247015c1c380670052010c0aa8151124e098c11481a3125239ac49280d5016602d4091892b02d624cc771815b126e26540de830d1d39015e1578ebf0436015c3bac15502a21f8c003421b82aa054482f8129016602d449a84f5125624cc49c821b1c6624b210dc5c90a5a0ba417385290c921f143e587751c7a086c13d90749d7f0abc02d8ebf0a7a04a281bc1f903b1402615282829d7f016c75f405d80ba40227d0c3ff1f41)) (q (ReplayFast.packedGroup 6 0x2b4a341c3470d054776085915d0219476e2c791b10b151a0e11d8682a3b30be417e822682cb06040b247358e821cd41928fab06213b7e76f8416a3ab028404551d18666415473751c3805a002434a502b85b640aa8bbc50522ed452e282914aa3833a5409951bf8196053a757c20504c20a2236eceaf008e1b727bac67d05763dd28dec3e922e509961ed8264820715440818996a1ef370c00b855321ed46ee286807522f13a5e13681989c3712dc03a82c31d2d0ece1ee84b71c360eca8dcc2bf0a1604da8d9c355065d46c616c8674a35b10c418f4ea58af241442be47038e06435a4cace5b1d4a26528d5c26f051126262db898887c719ec1f186aaa34308142b18ff6a33f157c720405d856601721b2c365063946662e986228f4701243d151978fba196a8c9c6190605464630d8302a3070aec09a517d88de104a8bbc5e71c4545d62e9861ea24b0bdc892517380de079404c4f7d891e3df28b8c15107be01c48b85067880a13ec83351718a161b028b0c271094a03928aec2cd029d4566065902b8a42052a16fc2e105be40aa8abc4eb07ea0c0a8a7c4a504e2187a8a5c5ed1c453c1e1388f06a28b0f8c2cc42658a06099289ec5f71e0d26561f58994a2771264181512f8aca1dcc31085b30bc11c2e0ad870aa25316ec2348418a24b0be415682b102e2066288bc623033a06840fe8e14a22b0a841658288a00b167c2c54e579f7a416472b874687370e6c80249f9801a00444fc50dba09611bc86b83c50782104c86d9032a00717b44434daf8942400a536ca2d14d9354688981811b5e085c6a851139a42085c6764a29a22628a45185113945a0904539510388e60cca880c00521f714541c250f58b0a076a74bce97026d43be1fc8380a1db16942b550e79a32061c64e50e38b4a163a866c5a50b15431e1fb8380a1832ffc2268c00a17b144c1c250b9980e2f9c10b8c30945b08f411c8a62944b055c5128a2c92f3055c85c8979144b28940c08a26a173055c6558ceb17be2fce0c38bf299d705fc67550b787ea0e0285ac8d307fa1fd2675c18504763352655ccab02fe061c6754a6d82ae29b2525c18114ae0cec52c4a47948e292c5224a6d94da290a858c545039142a6429884f0646215a849c5190c6942461fc85789feb3fd41a183471a5929b652a818114d941ee0748bd4a0e7211c0ad8862a0df204c40d8323102d414e2878384a02f2fbc5fc844d17e1402e432805b101d3f9613c850d04f63c9679281329f8b1a040f887229f4b141c286890c9eff121424f84a5116222e47bec5c704b6183a79fc2c91dfd2636002828705962632792d1771c4539462a48e50885f15242174f0981b20c0a776c0fb0662118c1e74ebf84c60b541244e9d91660c8c4554e7d8bfe0c7273cc6270af1394624d849508290eee07d8331065e145c1dd83029c8f00140698e3d04c6023c12490ed179138f67bf80d29c53152420a850f082d384e0ab8be7000a06d40dd8067158d382e23383029bcb05fc00587c8914b246c48085c71149370600288c901d6086a64dc3f507ee159a52ec157033a128c1368de4940b216c42e854f109d26e60fe8e4e935f23cc19188da93570a9c14244f5a07e0b6c238814a81f7001486d80fb09ea03ec05d84f302ae15e42c08201135601624d6c157196609ec62449ab81f6438a4cfc5831fe513d627a80ba903b055c0fe881c9223055c40ec2a303911dfe136800500d201940fe801f1c9d0f660fe857a87630f641d8476b83ea076a3a7c21711291a8e0e8817f108d03ee1ce80fa86930c8c1a44125962209ec56f40fb824a03ec2c0465380de202a07dc157055a194c07d44f790320c1c40a44cf804a393a171c047009221aa092c2e30ca60492171c15704d238e2092c2a9133e049425382e309ee26a2171c2a90a7614d40ab82e321860722171c74f0aea267c092877f0a7614d486181fd03ea07fc0a98549094e105c2e084cf074e157448089171002223c42f868107d61a8c485881d05c62374013856b002e154c50242e38a7a1dac171481d911e2004002858f11ea02340398ab28ed7245c29d85350a9a41bc29f847900e60cac47a474f8aea13cc09284a70b820aa429d853502ae430c02b81c903c226aa092c76b024a13cc272881c824b0aa42a4899f0bb617043bf84cf000a0c7c4d4812500ca206440a8579135e1d3c409476b855215244cf85db0b821dfc2678005022226b4488890109ca394447489a900ca15e44d788dd0e9f1234183838f08561dac3a749af8a7a14ec010855f06e926a60ab89a8935b15743bfc2a90086055c0e4820105fa089c329839d0af11a8e27d8405090e1a8c3bf49ab903a20843f0881f07d6422c84887cc935315e410081c8933f001486d416b89fa0f640b5497b8b0618d24bcca5d152608ec53640538a9a055c029897b135206144bc499784ba1544308499583e602624acc43712b1263e19990550a220c0a4c6c10b054a0a124c5c1791c2603224c3c3ed13030d8418d497f8a2e0c6c1f68eba886b16dc21a895880ab055c839819300aa0d7e1af80268107147c04183f31f4a053417980d5015d256664d841492af382c0ba48d191a2152a4aad0d3096a0c0a4a9c00d2229252e0068e7c928f0f041e1830309da251a4a4c399063d251e2bc858104023fda297c0110a5d251601f907a9287) (ReplayFast.packedGroup 6 0x13dc1ed848d245115760a9855d1202237447a88e91c8a247a772c6150b560aa42da864b0bb609ac1ef82010512186c1678a4b0abe16447fb461b8c9616d431b86410cc6199c772861b0b524922772c5b10a821882525c2d9059618da523c64b0c2a16ac15483df0aea397400289a90166019247dca4b148d053628a82cd020e0532334c51922d5185e0f8859a87bf16d42a5864b0af216d42ed86170c3646bc923925b0c2a16ac3348ee50a9a0aa413585c1000a487c2b583f5060613e432082f51f6223ec0468f3d07be23d440088bb111e01cc0b98b8491f7055c02f80568c8318ec289863687bf19043e6879b07be1fd472d88f087bf19043e6879b01660f7c0f8877c87bf207c48387fd11fa054c1ef92368efb0f742cd4641a116190481688fb24aa2062334c61b0a9a192c2bc826b0b6a17043be854b02d2010c02f90c300c219a431b82f524be157440587e1102e497440f525f91ea245c400888f24bb01cc29f52478b6a491a92dc3ed1d4639bc90b4ee58b6a192c2ed86170c363b942a5921f8c9615e407d856b07ea3fa490f83029dcb185c2a685b50c9617042a5885310ae217c42a885b07ba140c91b864105d63b943e643b386460eca492c15102aa249279ecf3d24b30b2412442f585960bd230bc64b0b6a176c30b870aa4af0b6c0475255820a1e2a30bc64b0af216d42ed861724a946460f99190a4ab0e4c1ce8303097e198490b5253903e41bc40985531b2548de2439236a4a301bc5df524f9046202c8dd88168c83136432052378cfa136491b524d840216c2922c50d22f148de39491c58f8e19028d2c155091248da8c8c25502e643da8b6d1910b6138de2728e3686df12841b74b7b88a2090445946ab96aa2dec5a2800116f916ae8e7864b0af60fdc2da85db0c2a09ac2a580fb234a485c82482cf05420a242d585a30d560c0c30b916c8d5714dc35551a58b6a152c07d91cf0c9615ec1fb85db0c2a469431b82a1249a471430d9244a49b130c925c4a5060547161fb828306ee47141658590a34b16d48e7864b0af60fdc2ed861504d6144c181861b0c2e469433385a304460a228d2d1a50b61479e2f691e70cb94926181924781f6152a922c4bf060547168e285b0a4872f7432f8bd8897b12f41814937802224da920c4c506fd48fe13d8ee1842e3b846ed4e55873239543a3523d807e435a91dc5bb083101ae18f831b07de17fa011cfb70752409c0e2909706c60d9c1748023017201aa885c225017541060fb82d103b5375684b83a91f6e07148d0857c9287064c1b4894280c7046c03146b387820ed42ff91e31fce0c7a18ac08b22160232028c6b31baa014418a8111208148e63ec876f08b119762f6865ca46f0fa43944977864601c45d9495186fe0e0402084cc8fa71f4c323494f8b921912350c5050d4125364a8894d09b2136c4a7494d92a22534270897692a3135c26e84df12a148d60aa8786a1ff174c27684428d571984332862105fa16c2350c67b0d5516ce2d981570d42175615685d48d4316cc13880fb0a9212943109199060602ec91a86a10a36048c30446a184e2129431091990c461a8407d8303078e00142b883808d4303ec18180bb246a0acc27c85e502ae48cc2b98549000a16c417981e103f6081c2b8864b063e43fc1429015021e396428783330c120ba412380bd20e61a844308853104a46ec4235073914e226c41591bb10f11a8601383330a92055c12c9073196e21a446f88d50fe2234443f867b058a1a82839d07302b6209c43b886d23770b0c8dd5235856603ec00286610cd6144c290866f050a16c42b8810f21fe04a2919c205033539161ed867b0a120e3a65bccb7148e0d1c19e8cbe996f291465b81851929259633d8e448e17129413886208d43055426b83e500960e3c350848712ca0a5438546a180960f940aa86a0871f135c24685330ea20e3a918cc9f14c2061c68d522f8ba2439c52f45d182fe060454845b38ba2152c2d98fb88cbb0b0432e51e7a3ce115a2e8c2710c3a17442a5522d8cf60af44f48fa6a4570c1c914c5050cf60b042f689cf0d551c3633d870c8bab09ac2ea8226a44f0b1c7115225870212fc6d75223892a125c8e552218a72150423d521f8a32485a90ec3910605486e25f85fea433144428a808ea42f16d44b6521586fe39cc19951f38b7647ca909c3b51e3917d61128e15148217d42ef521186761f52907c46708620c0a36ec1eb0db948361f783fd0115482e1dc838092b316f44ac520987564462894c4bd22513c8601d839a9243002c490497188a225c4790424f849e25fc197520781f60cc482a920589460c0a86fc3f321bd1b1e0a8844f0d1e030e36380c2a40740e42c881fb22a1480623b90d8a3ff088414451fd86763d328fdc3f90af947e6120898aa3ef06340b650b183ea42c28fac5151f1101e6015809300f21a3a8f9c46d0832407e20a833320aa1444271901e8e4b0a3410487250e3e09f28f8c1e9052a0bb28f7c2cb1fc11b4e01d86d29df70a8477d4ea38a220fb418140c18b9203047514e118942187a2e6c5eb0b99031670880c4a3db00ec7e451eb87523a2a78dc2ef05f207621a9cf0b1e360d4c4bf50df810a437a74dc217001e06ec74d51e984be09241778226a3cf1dbc3ec51e584e2090c30251e386360c741f685fea3c33e2406951df8076)))) (q (q (q (ReplayFast.packedGroup 6 0xecc1f891930b650ece0298e4d01f61524304827100ba02f412382c90c7a14446d7817b018215ac1d9854106dd0ece72680fb0a92130c31e405d80a600141d98e4d01820f7c02e808907e601b40ab85d504e2152430485e501f60f9c215904d09871444925442b9f4a054416482830512039c0ff8cb70262229c448891910ee1ba412c82c30d0247c21f3c3f30b66081c30c828906060b24288904c87bf44741f8859f0b650ece7d280531c9a152430485e501f6001419083311b5e144431e82c90506039c0858cb7121a224416181330dca1dbc22c8487012b02d4481405d9c9a0304029805d02f609c407d8005012a0e0c1ef92250a8215ac1b7c623233209aa1a4c31b11d6237c48182ed860e13da04acfa502a2014c0ab8e4d018217542a486090bca0ddc31e82c90506039c65b88a71122246412c82c30d0204cc37491f10aee21da02ec3f10b66157c198857107bd014e002838502ae393406085d50a9218242f280050c5e014c15a82ef05e609141688591011e017410d8839108620d441588290a0a388c3ed879b012a20940f1922d132207444e0409584e2055c0cd854d0ac212dc41e405d8b2209c40ab8fa500ba393c0cd80150a9a15942b08095244e1f643ed87dd0e8a1e6c37482ed1106234c47883e70b390bb6176888710fe12241ed80a485db10ac25b88ca812b3e9448688f71122237c48c8075076501767d281510b22055c2ea836f121a233c47b88a710c22244146825903c601d44c98fa70e5a0bb474a874b0d86460c07380e91046417c8b080b50086005448180951006008402e88df069223aa1b7c15102ae19ec91387dd1c861ba41b784c100ea10ac5b98b85172a2254426821502fa084c39144c190f2211c26181f103d2222c2b98862885701d48c1827b17290dbe461889b10a6220c0f18fa680a7030431781571c9a175413885490c12179412380bd06de014c0a88fa50856130433d82c7244e1f7472186e9026e01b490181dd249e41cc159828903c2130c8dd88c31f4e214a261c87d1f4e211a260c8cf114e208c43082bb051a0acc12c84c30ae63b8c26044c391ee054481c89191f8a3a5409b806d00ea0774448442b80a6030472682710856233c41182b3051207f40fb84c190ee068c448442b9f4a15243048271048e02f42f28157058e489c3ed87dd0f361ba409b806d1cd6493c15982891d5e03540f08203033a15342cb87fd00e223c2029c1571c9a03042ea82710a9218242f28005043620e4421880510560af428282b31c460a247218053104a07f40fb8827034620a2029c1e10cf60af47d3815500a613043f1820710790dbe2a486091c9a09c412380bd018218bc0ab85d50bca0014088815309860dbc33d85270a0a10ac284821b057a388c72184db017514262f282c7244e03a43ee88c30dd246ec09b887d00da480c0ee44db894a09c42e99199016e1dcc2af882b104a20f40f88fa68857179405e85270a0a130c1998005196e086c14882bd1c461f5c71080d5022a137c26d88331c9620da1b7c5e5018218bc2a486091c9a09c412380bd09861294199890d1086233c47b850705760a44074836f0a5640c21b7c62f119e03a415d82910a9218247268271048e02f4486850702661b8c373879b0ed20dbc47584df20610dbe72682710a920fd4328828903c214242e0916f0ba60dbc481830509b610aa284c2710c4615342af877d1231130e261890d1086233c47b88df0a0e0aec0748323091204cc22c876f0dc9130e2848527098622fc29288308a4f20e4463852581d232da261c0050912130c10d8835057a0c8c91c8e228987122465b922701d21f64461876f06461162060ce4d04e2152430485e501f618dc31a82c9048e02f425288171d460ccc0608525098614243e9852711ba242c42088f509120c8c91c92268fa7201440d850920de204c91384892471149608290088a1314942844527818203ec2a486351c9a182431b82c9094a205c75183330bca138426187d30a13149c2828509148e235a3e9ce4d0a9218dc31a8609059209c412384a5102e03ec75183330986138414f8153018219ec05e85e50eda1f4c913476d907220d46e08830898709c42a483f51d6a130c141899905421db4311836f062e17823b6c55f0af5030607d85490c6a393430482710c6e0b2412384a5102e3a8c19980bd0bca2434421891f11ee141c0a8867d0eda0a0c4cc82f905160a841528877114e208c2708dc111be0fd426784bb10c209640ad80c112060c5c221916f06dd3706244832307b61c9a3b6c67d01f63a8c47b84c3020a3ad4181882311be0f5c270848906461c9e3b68726996f3e941638f2494f70fcc0134a4791de20d447b84890d4d205e72682710a9218dc30482c9102e16024a6c7e900e2220a480c15721f123a6246848911f120861df8302902f0a8c0e389a88c37137426f88208c2b370407680e9107516ae340867f122913de0ab8cb709ee061c0bf8cf889ef055c47d8a7a87bf001481d83d484d716d432586150bb609ac2d582a907be0804144861b059e485c27b851107e2152c07d924a8abb196c7ce8505107113de1ef86150b5608042da864b0bb609ac15482890c363bec7728a4707fe067c1679217149615d42e0854b0b220bfc07d90190086016c8b691af129a143c2ae88131032205c411880f1036) (ReplayFast.packedGroup 6 0x132c029815f082a320462c84a7012a3e940028b6323a631e410991830dd21f7491388bd049638f404783cb1915084e4679035196d057e04a8fa500a6152414e815f0c6e084c45e88b3244e1f643ee87df1c861ee437488a9016e224c14682c70cf6054413d902f00da0854128826d1cbe1cb40e784c0842b02dc449849f000a055c8ba80b511720424245825b188e085c30742138a92057c31e84a70c6e0a7420d809500a6092c05e8e3d04c6127c1249175056a084c10a83e784f60a06467887d03a2491210ac63f02ae328491f864b1a4d084e7d2815102ae32dc099890d1122233c48e86e51d2a19fc24587b90ede115c20587650e32082c146825b0e46183c0e682171941057e02982ad04e60a7404a8fa502a2014c12588bd0cf60b1c91387dd0fbe1ba416280b71126057c817914900da055c6508c5904260854140872d03c2073c0ec887a82bf0a74029824b016e224c0ab815f1942085c6938439088234540008cfe82bf02540968053049622f41638fa502a200d46f481cb039a057a1d9c213042a25920afc24b041e40a43898dc502ee00140ab825902be25945bb828b052e0a5404488652016015a162cfa5049622f491387dd0dd20b1c5fc8cb7026e039c03681d1023221ea14ec09502a2014c0ab8229057e034c162890d017e2fe411583b307ce039c2568877053a42e405b88a6853b055c5f381b7133a1704325891f053a3dcc32144ad97f200140ab82a313320bc417982cb039222440b981d110c22d3c7608e4e87cf09cc486841b1f4a2f6c0998f670dc61b9461087c70f720f9c2e084db0ba612b448e44db8a9218d448f8105205a208a1f3c15717ce152461890b91bea3b84253910c87670014467820904f60ecc45342c588363e942a48157244e1f5c3ec8e210f720f9c5fc8be7196e0b141158fe50c6e231c31f923f1862174c46684ad8916183a1f3c41b02ae02fc11c8ca1016e227c10b82151a4e10e422080b5230a33fc40d80010d0e137c08a42c584e63e9491387dd0dd21f7c33d82bf02a2055c5fc8be7196e04dc11580e7006a01b40e880b7023221e485c82150e5a11040db8c11139206ca08cc2cb1e360a0a04ac0531086025441b82c5095a136c41c824b105a0b048a587df0bda19ec0ab849f016e20ac284823907ce328468582170856485c08c4509849620b4129815713362fe45f382150e5a07340db817d1052209c412826d23dd0f9e41c824b105a17b40ab8239089e32841f382170872046226dc839049620b42f68c07093e130c6a1844f1fd60f9a261c0fb20aa0ccc1e08302895b20e44218053058a092c41682c122961f7c2f68095106e19ec2a4800502ae18dc10d80b710560a341298209139633c4658872d03c206dc0be8827104a15cc74b801f107a07cc3f1442b81f6263a1d9ced917b50b1604a8837108619ec41c850500a6152400280bd1c7a034c414822904c6127c16292590c6e18f410d9175094e20fc2f3848b22ee1f643ef87b90ede115c1d981a31ab6209c2b9858c8767055c20587650e32082c12d828d0c1e26cc10b872d039a328204ac8431072014c2a4841b082a0ecc04a863d1076101479f83e79072034c41685ed1a9a0f8e68a823918410ece421883900a6152431b8841076609c492c80d3105a0b042f6914b0fae1f1c1f185c10b92240441543e39082106c2a481190bc240b405988048767210420d88390a92176c41f85c30bce0464156cf3f01a504666af8d27049630c411c882c812b20e442180050c5e086c15e8095107e179c8bb87d90f723df441582ad02ae09a4325822681831c2c8679160812b014c02ec64b229d014e2a480050bca182472682710182014c02e88391086141433d8095106e121c08c862f04360af471187dd094a144407d8ea3060620cc1eb83f309ae48d43f14119890e210c28285490c7a20ec15382c905061344202824701ce12b405e90650ef1025602e88431072141402980c11c9a152430485e5000a025431e82a705920a0c05a810a812b12740ab85d5105603ec002862f0a223a8c10d830310660af414683f31c461f8c3eb8e21023202d4402405d80a6393407d805d094a0ecc2f285490c12393413880c100a601741688247094a0f9c1f180bd000a18f4153828301ce042c65b809487cf0b4412380bd01f615241eb83030a2218f41538283013a3b8c0738cb712320fac40143e38a921824726827100ba0b4412380bd02a203042f283e30c7a0a9c1418ee301ce32dc48689131232121c268868120cd0f8e726805d094a014c07d83b38a220c0c1b7c3b70772077202ec0531c9a030413885490c1203ec02e82ef0c9a0a9c123863d0a2212947dc8daf06060fc42b580d5224901767d280c11c9a09c42a486090bca001402e862f05920a0c12380e7021602f465b891311220b0c09986e30eee12bc268809480bb017472680c100a63e940a882710bca03ec2a481570c7a14446d784a506063a8c1eb83f107e60c6c7f590ff07660dbc2a6857d03fa07244dc8043002a0f8c91387d70fb61d34352879b07ce428444291730fed0f9e472859d11010f8e48c88df11d6240c340838e86df3934060827106dd0f7e24388e911ad0ece7d28151109a218442b884f10aa216c42882bb0912135c1f1405d80a6030472682710a92182407d805d017a091c164863d0a22)) (q (ReplayFast.packedGroup 6 0x21c210ac2cf1ffd073605980b50bc1068e48485c5113d03e607380eb05060a9440d409585123c6c443405d883609aa029c54902ae014c04a81511f4a03e402e81a3121a073412588b3047608f42f4890904e2085444f85d50c6e18d41398901094e175c20a8bf11bd6083210ac90d049622cc2f48909047a055c11d8bdf0a92084410b8bf713122fc4325863512161784253827d083611042068bef17da1d742038df70f5a137419b83391c7d073604a81a3121a0b1c02e8fa500a602f4069826324b2085446341a9919e179c46641a380ba03e404a8fa500a6073412583e7053a068c0d482c70bda453c2e0822f0c5e174c45a88b1090e101426889e90ece10a2117c24b07ce0a740d485ed045e453c7d288bb0b820a641639088845f17b416383e7053a09c47d28157112624042ea85d70b8222ec458822f0fae196a117c4d9238906a612583e7053a09c42a48157117a08ec11e81a9114e24042ea85d70c6a105413e90168353055c5ef821717ee26240609016834703e402981cd04960f9c14e805d0a92055c31b85d5034622f44678209114d068e07c8053039a092c1f3829d0a9218f413e81570c6e175402e80951f4a054433d82c70bda22a444981a3045e06a4432422f84e2055c82880430c9615dc30f8e11115a127445583e1071e22c20d1c24b02ae21ec0d188650ae6163445b81e7076633020e6c0530a92034c13192590c6e192c0e6421584f608bc09941cd80a6034c131824905e60ad492c8e3d017a017407c80951f4a05440ab914f23d2112406a8199042a19ec2f388cd111a217413d81cc842b05444678891123a218413d867f039b078c8e08fa680bb03e404a8fa502a2014c0ab823f042a11341408e3d01a6098c92c824905e6017421591e91fd603540e64449914e179c45141cd99d2055c654819914d607340bf8860839b179c466888d10ba228c0e6922c8857014c07c823f042a0a04069826324b21524376405d8a92017431b4281889a11542a4824b18020f9c20a829d093a09c44c4861e842b08fc07c80530a920854125828106620f9c14e827104fa25b470843e78bce17ac45e429d923a17b445c4281849615245ff828108a222f469d85e7082a22e405b870b1c3a453a10ac23f01f2014c2a48e3d01a6098c92c86370c7a085414e88910bce0174446429d99ce03ec0e88d3f171e16441e983bf1e110a065ff824119cd09f619884a1085508fe48680f900a603ec2a48157047e09f471e80d3110e098c92c82490c6e18f446382ef05e612fc18181a310e215cc0e4858d0a8a0ee47b7427d921a092c45985e9121209c430f826b04a317042e985d7016a242c44f881b04a60a6438e902c847f036412588b30bd21294484422f8dd2465a0afc005241a235c477832907da0fcc3a1831b11c6022434f8309039638f45fe8f1519c903e604a8fa500a603e4678815f01a6301c12880bf045e243491387d90f7209f42618d43047e00d40968b9905020a72162c3ff0b150a7607d8005053a3b0c1d583850702022c25f83f906050a760ab8cb10026003c69b8fb7161d0a060ab8cb1000a0cd43ea80131cae34da11fc05301f20254128815f01a6301c05f8fa5121a489c3eb877718c608fc14e88f8847f057c07c805301a6301c04a8251017e3e9448692270fba1ba4817806d19e207444438e5f045e318c11f8151000a02dc05a889f0212206c14b827f03c2259213ec485093e128c2528331063a235c4848d431a6e0cec308425181f2014c0af80d3180e22cc1288c631ece35342278d430662128c261425180a6025407c815f01a6301c1288fa5117a489c3ec87b911661524073812d173209f440780eb116a18bc10a88bb1a86138422784490d4e35341eb84ef097509f607d8005054a02cc094828311260bc41658f7f1d820392128c8b30a9218f445482151a86113c6a68f67082a318c0748213816a203a0afc05301f233c404a8549049602f471e826324b2092431e82b502be00d414080e9017a055c6588cf11f4a084c91387dd0dd204dc0e88de501aa29ca109ce3d19e2224441181d11ab6391c5cc80d9077e39620afc24b04c6092415a9259017a3e940028c63196e04cc08488cf0dc602cc38f88a7051a09f207cc09500a6057c1098251055a09cc2a484151f4a092c16288bd116222cc91387dd0dd203e481783e7089e101445a82152292342a1f3d1491a2903e67d2824b117a489c3eb87c711660b1445882730a92105409680f91a2a2eec6f48da707c7072c187c3cb0b2103e601a8273080a083c45a87170c5e1b5445d878901f109462a4815f082a025402980fb0452034c1f1825104720c3c000812d19fe2e2418f831d07ea128c18184bf0792148a187c0951f4a014c0af822901a6094405f890d244e1f5c3bb88f922d20a76265890509a212ba128c549082a0f8c1289169196e132c4868903080a244a128c1570539084e0af809500a6055c109822901a609448b4825b053b2f9c14e90c904d630c214ec00f00262b1c6fc8c1084b702fc13d88c684a31524265863c842b0cc4251842a8427152431e815f012a014c2658213000a055c10a827b1152233c12582c7017a38f41f38ca10026395c67f421582ae311c007801315ba37e463842138a9218f4265809500a60c3c62c821301ee074465b8bdb1c7a2242109c5490c7a) (ReplayFast.packedGroup 6 0x12ec4428883098313646e044bb82a20b0c70d88ed0fea136403786c0895f210448d88dd11ea245c447854f1c3512b600282810701121e245848711fd124628385031069112605a81088853150429c80fb0a92001405b85dd08860e4403583808463014c2f282311d7e034a118cfeb04610a061f683f10af108c62f2824b022a415404a8053000a055c1508299105a0a04118844d085222bc224808b011e0fe41ff8457813e3a92224cb4903a201c443d87ed05b240da214c24b000a3e341f9887b011207445a442318542092c0028c15046222ac19188af1f1a0fcc43d808903a22d2a118c82d000a48341fe83ef04622d2a140c82d022a415404a800502ae2dec22a8cbd1a760ecc6b28391063648341fe83ef175608c63f68071115d045604a80530a92055c08a80d305020cc411884a509de127c302831d0542101c2148b7b08aa32f46b283b31a7510a62a484ef05420a64455849f063a12942148c15181a0cf40708a2a885322c42a4844d080a302c45a84250c4e176c60c44078a92129430284ef06620a8424f831d02ae101c6038c1b1842304421480e114ba28a42b68ceb08570cf44274429915622c41918307080a22bc45683771169101e24f831d0a9213bc2038d8f1ada03d46a14407893e0c742a484ef02ae113c6668d4d1aea0ece009870e8543405c1508d0b089e3452118c05301f6001411842a188a21154681429984760904860428180a603ec00284a3046109f6610823b1801068e00281a284630c0c2898cc28347076c0ee81f90115057e51281a302bd04561318114834705fc5f9415f82ae28945ef818517c5045602982d501f6091c12486611e11025602980fb012a034c16a8263049219847848053012a034c16a82630492197c08a883905aa09242f285f91212057c44382c307ae19fc0a8800502ae08c414481990516215c12e82150d3a1cb435287bf047e09f448381a321360a0490688d684fb40647fb87f911ae005c8b9423f8ada0fec2b44231910e08c411f885704fa0a042d785688503055c12881d121cd09460ab8251030a061c5b3427d800a028c044427583a23462128c15716e205fc5c1423f85f2055c75781fd033a326c2be423185f2221c82a8229107200140ab823102f63abc101819d0ff202242b3806f066a284c7538a18846316b40d1c8571212241c2b485511521057e1eb8229000a072c0ee904103b607e40fd806d241a022c42b81e10ff2241c46b83ab04ba062424880171bae040a09ac0050461045606a809481f304d40ed40b983ba221a04ac83902a2014c07d8549000a055c04a88c7034603e433086630cbe091c4598605017212948b091d106060f5c0af82390412096c44f82750baa02dc059863b1216105447c81091036129c33e84d918a2313c08a8e011bfe388428588e90e51057e0af8cec84630284044415f800a057c0ed888702e6074442b8ea91729057e00280a9026a221c0448f6c826b02a400281dd03ee483401340b980a603e432f8c03012a231c13d8095118e055c2a480f90346014c33182470c0a22cc104889f0baa242c32f8839000a2fd411580b90212490a05cc15102ae0aac1138289017217040f088f909b23dd207cc1a3012a231c029800502ae092c4598135121203e4313823f02be082444f827b045e04241558227017209aa0afc095026a242402980f90c4e08fc463890b052619f413e84a7049622cc0d18839057605440ab8c0717c22fac5ff823104a2039c074881b0502057c74a872303c206dc0be887110ae1e2c0cd85610af10a0603681d1110e0b647c681d903f223bc03887f882bf00d4603824b116620e407d8549168e46e44778ec31c06057c7378529180109462658bd4847f231c4858293049622cc41c8549229e170411f825111f2178426c80b30c92206c3e780e90dbd08fe41c824b1166231c0028239047a082412d8c59113e073e059810881f3092c45988c710720014482810f01f20a0411f4135849622cc0d18095118e20e40298005039e04d43138905021e03e4140c0f3230d04d6305824b1166231c2a4890b0502227c2ee82090b8a04d2140c90b1072092c459860b118e152400280b7050223e42ed81091036170c074918718c1073e30581a3012a231c41c8053000a08fc3138299039e0a04084907b1035073e485860b0a92073c44f4299849622cc4638839000a082444f82810212206c074822e850315240ab82ab1d1e089a11fc24b1166231c41c8005120a043c07c80f3045f2f4c11d8bda842b078c0f8888721ea241a0e7c5dd2019068e1388909012a231c029854904c609a44598605113e082407c8627121617742e28c05026b33bc1208d5e81f3231c41c8005120a043c0798c6317aa0904625409580a618a4485809501f209c413481a281f3014c314890b012a17043198549083203ec480889f0b92171447c8909093a110c7dc9161229e3a2c330921c812b20e402982cf0c66241407c85010c52242c26a8135121209c412388b3057e073c44f829904a602520e7c005054202cc36441359072014c1678633120a03e428086291216135410a88b3057e095c117809505320a7c44f80b31035025633e81510c921f143e88e950e5a04d40f0806d039e0252117c67d02a209a4136889f10ae0a6432487c50fa23a54396813503c607a403688872132))) (q (q (ReplayFast.packedGroup 6 0x22c426b83070a66114c6b344838916055c0ec8f1b213207dc432884b04ba265c30985c1044e224c0ad8cc9089a32fa147c48b04ae17ac5e18d1d0c2207443de879b1cb6166c3f481e103b108de2d5801f2042055c4598909046e215c12ac0d5033908de12b890707ae15440f8859b046e163c44383ef07e605cc46b90f70ff108de3cb87c70f42007c80782db03b242640fc88710ff208dc46382b7051d08de00f862901fa242c3c4881a842b1504310801f05b6092429c919d20aa0f5c0ab806d077e028c0cd8289051610a4241808104aa22cc4848857120e1fe412b82150aa2148c0aa823684ab0f5c0ab84db0a4e22e448a87ff04aa07c40aa84e10a5608de70f8995046e32aa295c0050a55138600284e10a57154c85b88da89c3055c270452787ae157c29388af0a5623c22afc25d0fda1ff42f5855103e227ac68e8e891aa9149e1eb852507ea149c45588d90a5717ac291452783de0c8c0c4452382ae148a292c0050701148e2a884e19a3a33540bf899489b716ac1eb884b10ba214c42d87e5091617ac281815509c20fd442884db10be0ec4313885887630ec42698f0c89c3213c50283231b29130e00a899488530efc002808d07fe163a051c3bf000a0754051808c8463055c11c8cb1030235520f2cd43089e353209ac0bd02ae2dec22a8299197a36240c0884a822b241c3fc890b1cb6206c3cb87c72059040e2d281570ad2159c1b5819881f30fd42bc40538b820a2c2a681570ad6066400a822300a6025448b89951001025681684e11f31014e408880d101e41bc1048d42803f014c04a81150a8241541188429020609c407c824b0c42187c2619161002a04d41b5856b003e06540f282d91f1a0e920f2c4af03ca199c871828907da12ea26ec87b017e20a2261cc1b098612bc5a784c1105213741f883ff129913765fc815717ce13741d583ed07de0fcc4c38f811c2615ac60886ef0d0913762c78c2c898714e400282d91f1a19e41d290b721d90e96002815703ee06648ea81d881f3040c1388429022a014c331865f01f20b0c1d284dd098514260fb81da89bb0fb40028e792095136e26e86811f81130e0d184af098620d444180730fea01bc5a6407382ae01ca261c1a3095e055c5a6807100e7080c00f819880e301c441480730fc50e9608a8429020600148b084c3074a009a038c07500e21fa2261c42902060454029866305864584138854107fa0fe4054856b0512188c25dc64d0af112de0ab8bf517ca05fc51742c3800a0fc4863429384e2055c149413587fe09c40ab81cf1d6648ca07cc053020617e432f866304e210a408a9055012a055c8b0801501f204d41618025003e0794149c5612465079625b882910621f8c41e81e5106a0c8c0398bae83cb079400283ed1066412c31386331082086c26e82930c8e1f343cd9144896f0f5c00281510a0e02fc43d88b711561fb4340848900de46f435f86a50eaa14cc13288af07da22b482584dd0c4e22ea161c135002a0f5c25681cf058602fc43d88b70976009c45583f30912154c45780a51d0a12da25dc0050749121e0c08b7285870014416882902e60b0c1d2c3ef216d0b0e41e88310ad6154c13a8b82839f0ffc1fd8026820710a40298549098612ec0e784290462045482a8541012a014c125810304da039400a8025003e0b0c05f88ab0fda0e941f88977115d0e9645588b902ae159c45b819b0a9e07dc68e8bc303a221ea161c487105a20fc41882570586159c41e854f074a3472161c3d702ae0fc491988350a9a0c8c7434103849608fc25684db002a0b0c416883f04ae122c284882902e6078c0818d1d107a15541fd88308a13095c16c81dd03b216140f0883d0aa2040c1d2c2391aa90b0e00a823f017e22e424583a5058621ec16c81dd03b23e342c281f9115e22dc3f6855100e22652161c25d002a14e40e581e305860a2c284867905e63ac445b8551020607445e145098cce0a242d380a90b1e0fbc01342c383c60b0c12e867f02a20f5c34e872d0d4a1efc8b989970fda0ffc45b43a582a214e40ab82f105fa0bdc1348e5f0cf2224c1d2887a89b7092c256823f0a8214e40ab80e505e20bf417b82691cbe19e426d8151017e21ec45c8893074b0b0c1d2886502b632840e88b76874b0f5c2a482ff074a16842bc88b70c521e9c14688a889b7055c416882914da05cc26ccca1030e347225dc429022a14e4029800502ae12bc16c84bb077e1614045845787f2115a256c84b017e20920e7c4290462045429c8053000a055c0e7920d095e0b6425d8fcb077e16140458567014230a40af819d1409073e2148231022a014c0ab81cf05b207740ec8fcb0b1207dc0fc8be717f22d3c11f8c290302209442980710fc9073e25684290462001426c824b180e130443d887d041209ec43c81cf17b5136621480530a92130e3318fff0c0913065fc81d1169d12ee2a4867903b6428c30244af800a02241f9808e895b045400280530c66412a214c1150852001482544918ed615f2243c48b0912236a214c05301a60b5413182490bf2197c05e8231022a02543138feb085212b424385410a720f5c75a83ed07ee0fe40d184910b5612bc26c8151098612ec47f84c111e5136641b87e309b205543b644bb82a2130c25d88fd098223c2261c8d510fe234c3f884d9058645c225dc1510a9e) (ReplayFast.packedGroup 6 0x57c12e83ab07da0fbc18d85671b0236c4009833b008a0604865415f9a46055c66d82d703ba1dac11b806d0ad236c40c087e510b6281442283f502be214212ec005011a097212fc2d31dfd097682a80051792366469181d1110e220c19190b710fd095612a829d1211062e002818a84ab0f9c48685e9116508de16b8508812b025448a855311b502562a8855511b1014e00f82db012a014c8ac41ed82ae29342e88a5e821b01642be405380a6007c00280ff209501de002823680a707b416180530cbe007c16d800500ee09543b583a30af20c6c313862907de0434046900e84ab01dc16183a30af908de3138629021906260cd81fd0af9013609a804d101101de04a801f05b601dc7b3915880ef025400f82db0a8203ec0c4844300ee02ea0c4c053012a17e400f82db0a92001411b85dd0c4e062211bc095003e0b6c03bc25f00ed07b60f68627058642420f6c2c307f215e404a801f05b600140c4c629021a456209ac189008e04d20c4c7e10096205204ac005012a189c825416b90b6212c42688490d02425207cc31f0fe61fc417687f6812b1524029860504e2197c00f82db012a03e48078189000a05ac0c5c3f907e60e020b5c0fb000a062c033812905f2076c0b5418b81f600141f6808d03b60be41ca81288313007c07c900f00a6197c16d80050ed60abc14481ff02d70ee404640f98a9203fc0c440958a92014c30282c30cbe007c07c8094826b1fcc026c2e3009a1f9a07cc17b04e20b6c82a8541000a0a042bc857b07ea0fe43b5856b011a188c929900f0b82039c32289171002237445d9191111d025616180f905020b0c848801f05b6014c32f82c3026a0014046900f01ce007c00282db00a6197c1618135011a408406a8094814b122405241358ed615ea04ac54900a6181413882c3003e0b6c2a0813505120f64138856b100e217c311829f012904d613882f90516393c2b5880710be188c04ac5c10129028e2a491e4813307ec0ed4053803e14e48ce85a1003e014c04c806d02d5026602982710132245409a82f705fa1524051887505fe010c84f40a380a609c404c8915026a057c47380a307ea396c46d826d1b8628120afc04b213d0266029813502be1e7c3618099031601b412a8539003e467421483bf070e055413885ab05ee0bf41eb823704ba010c73d88f103da140c1d8425d870e055c752425585ee0bf40ab89071cf6010c02581c910e108de0ab848b091e241c47c8e7b0086012402580b5039220220c5c01f00a605ae06b90208133057c09a8053003e14e48ce82f705fa1524051809910d6239417f85790086062c313909f00da1f0480740998f3e1b0c3ca875507ae0fb41fa858f1cbe01b404c826d046e215a04cc2f705fa055c0f780970132010c00b81c910d1028e3cf86c30f2a1d5409a801f0a724674029827105ee41541eb80fb0a92055c0da81eb02d60fb41fa8c9b0b1e397c03680970132010c0238015033a15ec313841904aa028c09c8129100e005c409425591ae005c42b40a38496055c0ce80a3046f214c132884e831303f431d415f826a057c83c890682bf04d400f8539233a014c17b82fd0a821524245815f031208dc17f90c320f2239211bc87310d6396c1fa854f10d106260f5907907ae23941f683f50b1e23c446c8e5f064601b40c4826d10b5057e09a805304e216ac17b82fd02be0e1c83c81ed9cf2243a0afc38702aa0f5c27d84d30a661d440af816b836a15f20afc4d307ae152483c887305fe010c1c6413580a609c42d5801f05b614e48ce811505ee0bf42a083d70a921fe43fe87ff091604d43f382ff218615e43f986270ff613ec269815f0f3e45143c6859505d61fa42a78e5f1f1a42d403683b082bf09c43ff848b0b560f5c3c382e704c609b411f855f0fc904d63fe83d7036a07b42be859907da0fd43ca858f0fea1fc43aa8e5f00da099208ac3ff04a9028e150815f026a08c445c8523116d014e29c801f233a0b6c0b585a509b6014c815900f01460a24326857902ae0fd42b580d50331014e29c801f233a05ac26d85c105b6169412a854d049241540738f6704ba0fb41fa858f0ad607dc144827f1dea0764145864d01fe01b409c81150542014c14c823684bb14e400f919d02d6136c16d85a504ba149c25d82888a4f07d40fe90e307de43b212ec539003e467412e816a89c316942b4856703ee0fbc87144db8b4a150430f8f2d0ad2040c1f781f70b1d09762d2857c84ab0fcc24180810b1d08de40780951175085615b872482d7007c29c919d0b42007c16d8249042a40848078f6701ce15043108539233a41541eb85ab046e120c12e88b7122a1ff412b85eb0916055412a8f8d03b2426447881f710e6140c42d84db11b20fd4472816b0536243c07f881e89b7122c19180170aaa3a1a12ac5410c4224542c7888b07de236412a885b02e6155468e425582ae095212ec4830a821884124815704ba22e43ff84db0b1e22341f683ef0afa236c8c8885d03fa066a26dc7ff1f1a076484c81f710ba15f41fa88db135e009c2a980171505120e1f990370b1d09762a0862102ae09742a8848304aa2812241c3ef07ea163c147d0990af909762a086210b5609241eb8157051e1fb40aa8e5b0f321e6c3dc84830b1e0fb41f7831b115a22ac26d825d04aa212a26dc48b01f6184c30885c10886)) (q (ReplayFast.packedGroup 6 0x213442c850101e63e7a09acf9d10c1037e06f80fb06b20b0c18140df86b2037c04c40e98ad203ec07e8e6302bd037e86185788133011407d8549000a02642ba857706b204d407480df06060a04045858f14964262074c15703fe015c14e8059055203a209ac01f026a126414e4135826a02642bb8359008a007c07d8549000a0a5c1bb86350c760b3c33c876b01120bfa09ac0990aee152440e8169026a18ea14bc005008a022c0ee80990aee0a5c2ba801f0a9215ac07e8271092e188c310826b0bee175c09a8634852f007c24a829685ff0fb41ea8461060504d600f8157013215dc1ac82ff077a01641798135008a0abc02b81f503fa15d47f480fc877b02642bb85490c6a495431b4359803e1524287909285ff03a404c80fb05730e4c181429d813215dc07d854903fe0fe4488864106050a5e00f80fb0a920fd47f49093060503a600f84930175026607d8549013215cc10089a912220bbc3208637052e03a41ff8fbb01c20c0a14bc5850ed503a62a486370c82011400f80fb000a02241c082810b060c0c1ea84610cf102660ab8045003e11142a480050af2469c75282b101320bfc04482f305fa07f407485370a2e143c28c858f0c7a093c1418335021602d4714831f052e01c603888350fea01bc4414297978e2e8c5b98b33176d03a600f80fb2276055c8d385490af20ac417f91d903fa078417980451d4a001404c808901f60f5c2a0839f133204a414e8359077a0f6407482970fc61ff43f5815105761a042404297808a01c400f80fb02aa0ae415d806f101621e44458883052e096473186db0aa621fa15cc045003e20f44158681042a1d4c41640e981d2055423b883d105220ac34082b909030964146906881d31f8c07487e088ef03a432943d9905e1fbc037887c877b055c2bc82b101f604a4179899901320ef41ec8aa516d209ec40887ef009223021ecc15723b20f64128817f0a4e2e121ecca15144209ec3a743bd82ae2d54507817f16a50d6641287e5108e214442d8849109a201c037828d01d2137c0248f96853b001400f80fb004e398c1c0427f80e22efc2438b8482bf055c44d815f1aa23342091c1570245093e2b5862301f906261288a1c81fb15ac013815701fa02549178cd081fb15ac0028089104a1f944238a0524a1020e2a080d506b211ea03bc0990af101160418045003e146c07d800500ee037e24c801e8107011404184cb008a007c28d80fb19b20fcc89d409982ae0ac402b4077a1de0c0a029c3ff23f50116029801f0a3603ec2a4800502ae0a740668499060603f412780df008a11ec24086030cbe0b6c8158f85013209fc04683ed00ee09b40c44077803e12642a48005004e039405a82fd05ee019403b82ff0b0109fe068823705fa009c0724099800a0fc404c40df81fa007c24c80cd00a6146c2a480df2042180c23e424f81fa007c28d80fb09320c0c066829d000a159c11f83f10b4a0cbc11b847b011a037a07ec01f0a3603ec24c8303019a001407e8fd307720c5207ec157003e033414e8499077a0f642ea9161004e09c407d854901fa02ec2e99199032a09fc31e84c9137e093c22143d99f360f621dec51b05b60ef41f3c5f709010f6600f851b0a9240ac8a08636877b146c07d8303077601148ce8477029d026604c808c876322e42aa88aa85cf079c0f987e8853b001407d801f1cc6146c24a90b7060504d62fb867881bf007c28d8549029240848ae8f5e81a30b5c0ed4053803e03441698ffe808b0ef4197401f81f6011406f8303094a0b9c09a804501f6037c1818053003e3f2c6e983b101b20384815829c8763011407d80df24090e5681590eb02950e36217830285db055c727819d040a159a173c0df008a03ec18180d905cd0bae1a1884e85cf3fac1738549003e04d481580df228218f4253814b05a6182402280fb06060bac0718c8b1a46366461691211b4d0bae6ad8c031a922dec67642e7803e04d406f91d302910a7612a82e2826b011407d80df0606036402280fb01be0c0c251804501f6037c1818053003e129414e8dd301c20b8c07182db02690b8e2528a5d0ada101c48488b311ae215c4bc85550462347214ec0530a92393433182470c090a3e0708a5c84bb0a8414c81ed958e08e458741e584720792071c5e5094a097c12a40df803e001428f90fa80a7011400f80fb00a6037c251825c81bf014c022801f03da037c138826d0ada098c17e82f101f60a3c0718302851f152430281570a42050412a81d91fc648bc66d41ed80a6011400f80fb03da0976181851f046907b6136885704c6212c138885d0bd60374203405385ee0bc4022801f01f63dac029830301ba052a0a6c1571fea32ac42741358cf2408407fc3cb0469014e2a485150a4218f2022c045000a0fc41ff8539003e16b42d0805305e2076c04680d7029d014e02980450b52007c1f883ff0b4203fc3258fb90a92180412f82550ca216b414482d704b903fe2a48637059a03fa091d22f03da32740c28cd081ff152400286370c6a041c0a68f6b011a0be40ed40458726014c02282710a82152407f8609234e187a026c135009a21aa07fc04504e2048c00f40fd8a9203fc07e863c808b014c00f80450b1a162c1df82d707da0a3a022c053003e1524300825f04aa062c022415f91e615444784045a0aa055c66d8d991a46) (ReplayFast.packedGroup 6 0x436424a846d08ce0ae41bf84b10c4e0c0a15cc39d0571189e1fd91da824f0f0c91e812706fe12fc25a832f21b2125418183fb0b1e162c3338627213215fa2cbc597001e0024522459795ca002c4ff43cda31a29aa172cb8d03a233920e9c269217d049e09383c3065e4364800849507ea074c2cb41ff81aa11f20e9c3cd04fe14642d185710c7209a488a41278786198c17782f905ca02ec0e982a50566049c0ff832f20020fd431c8665060507fe1e181d3247a0dfc25f832f03fe0c0a172c3c31f0e0cbc86c82e524820dfc90a84e3069e1a02172c32f062e0b92331c66307860cbc3429213062e4852342c66307863e1c86c82e524820dfc271868189c2110a2f4c00b0bd119e68c68c6885cb0cbc7c3900105ca13ac2338519242e110a331c3c3046a02ec0e986d30252417c279837e8bfb0f0c7d890050b3e197c2fe91b10e0618942bc8393073a0cbc330c35b060517f61e1900521ae436400285fc8cbf071c86c46599866109461146539e9e034a326c1fd2355192601f8933128a0f2c27281df011e05142664647825a07444c5464580622a9a321c24108aa1ec477c42c58e6e37ea0c3c7811bba0d1c0c382c5203519061da863a8c7b10942288e908c770e4c1c04635888a3be2319d09d04821b3c893462f83a23d52314c0130b35188e19e8ef08c272cdc30986230dfa1bec3a0871506520eac11a8ad71e6a2c22311d1cd161118860208fc88c2f11347f84613888a11347f58b28819304b422780c88c23007c71d44278082132c0874339884e0ce418945cb8cfa19fc2e5460f9bbe25ba2f4c1bb1d71175e0bf859a8297146c066814a8ba3126471b45c989121c322d9c847000d16be197922084cf099c88a403d807a023a23bc26108ed16ae2f08581083643122d3c3a1126500e601c90108b3b0d1c7fc459b806624ea2ccd04b0706165e1ce83028b2b04b44b8456587920c0a2b0d0a322a1157e01a802f15a515561e383028a5706c40d58e6c8a4f08ec0c08de31e010a5e11c82968a4702dc10f8e2d063914265d181d119f513d6258830289c3007c72e44db955e06ec5b7447783ee0662118c241046108be23b822e89930b1c9224023a3d6008a25dc159245d123e28291e6890f00348794079801201e2241c26f222d120629c893e88ef02f48c344619fb205c20f7c41b03dd040e270810287bf148427a43d5897e2552126c4a1049901161638044877f106c1ef43bd85a646fa1ddc2d322b107ee0fd86d086b3004c4fc434980260c4a17fc4e51d450b9624d915685bf148416d8677003e38ec8ce42c5801637b2161c2df05c90aa67048174853b00bc0014297847a33fa14ac6090c064414910851b092e0c0a128c1b90e5906260ab884510d2062412888fa84ff145c28c859083df07bc45285c31145017e07d800506060a0c13f805e85070efc162813484ff0b2c73241ff87f6454a0f7c5c91149071e28b85190b15057e431829510f1037e432815b1125026601381cf0142120a02fc58d07e21642022c50d026d007e07d801f00be026428b804501be44ea074c15703ee066417881da81bf0fc42be4099803e017c28b80fb07da44ea04bc15716e5018624a83fd0605017e002801f0a4a0e1424c83931c6d0116022801f01f61524002809900c207fc02d805f1cc612541fe83030a1e14641ac863d02160ac414182cb011e0084057405f8132018402f8097014e007c07d800509320c0c28b8380812f026403080df21be025c04f805b003e15240ab80e90ed60bc416582d91496192c31e8e391ce602ea074c0df00c2437c04b8099013e007c07d80e90ae60d6489d40e98132018404f801f01f63a4c28c913a812f025c0ee40df813201840ff8045003e11140af86e1015e037c074856b07e6163c0b5c16b0246211a0b5c12310a601d4412415f808a007c07cc0fb000a12bc04785172275037e02f831b03fe06d40ab86e1015e0fcc197858f01bd03a60ab819d137209c42b340df943e2dcc5c28ba3175e05fc1b88edb1da5018600f849900c1025604a8a04812f152484c8a4b0cce15cc2c540618132011400f80fb0a92001406f857300c2025c09a80e921320b647da82cb0a2e255431e40e9803e03ec2c7858d223a398c7378f2d07da469a04bc01f01be15cc03080fb012e398c2b3864b1e7609c489e80990a2e0c0c0e383b9008a007c07d800503ba0b743178fcc812f151404c406182ae01840fe808384da066a030c0df0ae6007c07d8157012e03e403082f10c96188c71c815f008a007c00281570116077413f80e880c303e404b80df05620264022801f0a9200140918027010605ac0308fe902163d8a0b5c0f9012e05ac2924083803e03ec2a480050a32189c18183f500ca020c05a841682d7007c07d815f9cc6009c09140f981be15cc022801f01f6001407c8135213216343138fcc826b022c1e9882081f3025c06f85730132010c022801f01f6152415a82f10cce16342c5864b0aee0b2c1688e630a2e188c31e8603004e0eec04a830308f20f5c20780f9069207bc09a87db0d4a1e6c04d8617002e236209acf9d0cb220fc2f4882c812f037c2b98099008601140ab89250fca216c0f9809703ea192c2bb8851228a427c3cd806d2132397c8a882cb1c7205aa04bc85b07d607cc0228825108e01bc04b86bf1c863a5409a86290c4e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36c1c3831d18f231c42438a3c82670edc62a801f050e074436b887c81db03b4079807500a2007c07d854903ba45941b78587078e0c0c24c84a3094a159c3008e3d0ac208bc45c8255116e22ac2a78c8681db03cc03a83ab003e03ec2a485c700660f64207848f105203b427782510d020c0c1bb83f107de0ed418d888110fe045c8918309067632247c0868e81db014413c801f135a103c00285d104560e0c342888910c614042bb878b111e202c83a80ed0ef6003c35480f702650f6600f828701f621f41ec81d107e6315411583c70d0223241818c510932127c29f45c781e6007c5b2453f918e1014462448f83a22d92207c01f18b503ce36f805104f601d400f828701f61524079840309de1a04181837707de0dbc1db831b118222fc43e8509060e231420788c70912123c028827b003e0a1c03a80fb0dbe152407984ef06060fbc45f868106ee23041db831b06de21f42848307118a103c463848907e2232c1f987ef000a086c1ec85070b8e18542a6853f07161c0230ac9891f71171e45f88cb119a159c2a78bbe81e71b7c028827b003e0a1c07d8549099a17444648303090a126424f84a5118e23144668405091e185440880b301e6177c2e38daa891f1b7c028827b003e0a1c8078149077a233c05e848e8dbf014413d8075003e0a1c28b85110a3e094446388c90c2a20441e381dd10fa0d4420280b5118908ae288822a8ba3007c07d80050a72133482540f3912a20ac07988a084a315247f74075800a0e141c08075003e09442e8822b066612e42898515022e096c36a86da84b7014400f82870a92182406986d30dbe22cc117825b10711b7e028801f089e18ee13d8c82861b00144388865017e0c32128c0050c7506de2c786d680eb00141c0838500ea0e4c1154075803e0a1c4618005070a06dc43e85130a2a164410d80750d9108ae00f80fb0a9213342778302836f00141c2838103ba08ac2c581b707ee1742115c01f01f6152428984cd09de0ae20dbc01f050e231c002838523ea086c0a881571e3642c443380510a92233c36a867b058e22a430480d3017e17b432e8bf917ce1f7c0db822b04a11b6e2c886d780a2007c13d8c8c8dab077478d8e5f1dc6162a247c48f11511b4e028827b003e2f72368c01f185d1b3e00f8d248d93007c5e546c19d3a22ba35fc42f07710e361fc838c8d4f001490c4463800a0e0423183b71edd14a629483028d4b2204442830710fd1a764418887064621fa342c01f037641dc09246818a92001476f84188737007c4d64051803e055c6598051001e004c5888d39000a0e6a028c01f00a22c4434085450a2241da340c01f0d02014458880fb099a41da340c01f00a22c4400283a10d0210b46ae46818a9213ba028c01f18ca014469c86850636007c340803519e6055c6598edd14ea0da46ab86879b9e44d2342c01f00a20e6469c4051803e3194342838702ae007c6598681006a1a2c6e6821100a11a1600f8cf302ae32cc3408c65006a3b7453a80fb000a0e0c1c08511099a3cdc00f868119e6055c65980050de2058c89a817b1aae35748d1836d08591a060ab81bb196519861a18e051ea9197e0e28f5c8bfb0acc80a456586fe15561db855489ab0fec3a343b9877215921e1c03f1cad0c6618c83c2897b0ffc0464467886213d4181846d083110b61c08383076e13d21a8cae7176d0c66216835106310f0e90985fd07820f0a18bc33108ce0fd418b8351097a104a233c4e509d6104a14fc7450ead045e63d827b1a8903b614f84d501da41d436b81168657197c233845d09d20ed4195920f0631197e233845d09d217f690984f506fd0d3e1a785fd06310d8e1b183028c8f090432345fd87da3c72274c397243909de253827689c70e741c98e371f9912ce00f908c896316f42598f2e88eb25241cc92131ce60dfc195874688e7010472b406b873201ac2a2446d8a1e145c1bf4463807e482a1e1d1ad06050dd61d1836306350d562688100852b408414a427fa0aa198419841d386aa067a093c3c3018a0ccc2318475065e480432f83fb060617f41ce9215129203541ba40c5a176049c1e1923d018a074c1c2837f00820cbc86c8495088a11b460982b908e609fc0e58d8718e62ea409691f91a0111b61e1839906fd074e25380c503fe049c1e1923d08da436422281d3236631cc2068ba918261d74061c12d0185074e093846d03fe100c86c850f099a138c27483c303a602ea23ec011001a27d2062c0c508db010486b40c583fe100c09383c3247a436422290fd065e0cd424a800508da00a42588bdd16ca3f7434a87650e6e398464780c5189238341c3837f1d3e143c23e40c59cc2323c38d8c9118ca08f406244b188da049c0088ade88db049c0ff846d00222b240008b1088db07fc1e1846d21b20dfc25384451d9111b601a83c3070e24e20ffc3c303fe0e1401d84b108da049c8b383c303fe0dfc1c2832f09620cd41c3804108da049c91e83110e6e320c82d8bbc83ff12c42368305024e0f0c86b8041065e43642878495099a14f42fe837503fe049c86b8041096211b401d9201166200446a78c831846466c68b465f824e0f0c2c7858b0cbe46c2331c67503b21642313c011159113d625c84f4896311b42588399024e35da258c46d024e0f0c1bf90d90a1e254427189491aed11b609383c3065e) (ReplayFast.packedGroup 6 0x1b5a074c0171fc61b5a022c017008a1b5a050c00507e212f2022c075000a04cc03a8429003e03ec2a48fe30606127424b8415045d005e03a801f050e03ec2a48005014203a4022814b0cd619b400b8429060603cc4658583011e40ac23284a5034d03ce0508075002e164c1e5858e802f03a4050814b0cda19ac00f8287008a01d403680fb0a9200142c4858503aa232c0d481a704e204dc252808106061fbc0f0884d002e154c85b88be802f007c1438045014201d40ea80e9029619b433585490352069c1388585119604dc04087ef00da078442680fb094a0c0c0ab8e5b132a1e7c00b86c3117e39ec1fa80f283c3055c0cd8e4f0a9a130a09bc01f050e02840a58589118606a4463850301d219ac2a480450cda069c454807500da03ec002821b057e02fc09b86e70eb2099445f84a1241a0c0a0d4c01f050e02840a585891186161446583dd01d219ac02288a90bca01d403680fb000a17dc46682570352086c045850b00c222fc84d913f0f6d06a600f814b0142162400283df21f9052e00f8287008a03a405080750a92233c30481a910fa075c0a5801f050e233c0d4887d008a152407486030c12125c050807501f6001409a8283010a0c0c23490fc808b03a42f280a100ea01b400f8287000a0b4c17081e3119a07847df905d119e086c0d4850d10fa388c0eb804483c703a400f82870bf2097c46741e185a603a4050801f050e1524305860103c245942c1887d03ce232a0f0c0e90142152430586010cda0b4c03a801f050e00140f080f9048e023c1308585109a07c446541e1803e0a1c46180e90142152430586010cd6231c24582d30bca01d403680fb000a02f41218315117e0784187920d240907860f0815710fa163c0f1884d0ac6066a187c0a100ea007c14385850102232c0f987ee85a7007c14382d3119e0eec18743158a060c8c132877108b10c3e00f828701d20b4c46785f9119a3efc463848b00ea0284336866b01f6098c123830f08523c22187c0e90bca028403a801f050e00142c485851186022c465807307ba21344cb85511f290b4e07485e5014201d4036801f050e15240028657035221f40eb825f0c02417410d850d058e388c022c7dd0dd2011405e8ffe84bf028403a801f050e06a443e81d701d21794036800504e217ec12388c7017a141412f814504360b1c8bc425f8cae028403a80fb0a92001412f8419082a12741dc838109ea0fdc2c5425f80ea028400f80fb045f13344a241a98cae02841f1807481d3028403a801f01d240fc18780e904be007c14380e900ea021c4618081207e233c03680fb000a22a40d48315045e0c0c25188bf05a6231c32e854304c90b4e06680e8845f007c074903f00ea021c050858b0457001486341a9a20203a6050801f050e001407488cf0352162485e91b083530014050807502670f2c04740e9800a007c143821b00ea01b428682c701d204cc454824b017a1e72099c005003e0a1c10d82c70a1a01d40368051047a1e72074c005003e0a1c10d82c70a1a01d403680511c461f743748045017a092c45482391a55028603a801f050e028446380e9026608ac1178671119e06a407688a901a617b461641a9803e0a1c115822f0ce2233c05088c705a606a42f682711ba622a2169c22b003e36f2117c22b026603a400f82870142231c03a822f11520b4c46785ed071a051461a438d803e0284099822f01d20c260698c2e85a7007c00285210ce60b64047422b8266028403a8549000a08ac11786090a4219bc0d1808e845f01d4076814501f108ae09980a100ea15241178609045603b2117c01f000a19dc86e92568267028403a801f01f61524099822f228e18248b2851d1fe60b6c257924a845f08bc03a80fb094a0ee2117c01f050e233403a80fb045e03641dc427982ae336a117c01f050e02844638133115217ac0748c2c82670284099822b819603e2099c0e9003e0a1c05088c700ea01b4002821b0a0e04cc7f988cf058e011437487dd0db23bfa099c01f050e028446380050436141c074807500da0ad416a8137119e1ba43ee855c81f3092c2a4902b05a61804138824681db0014099808e81d3007c143805101d208e4454807501f6001407c80ed070a133428a86a702670b440d140ed817a007c143805101d208e4454824b014201d407d854901da0ee207cc0bd003e0a1c02880e9047222a412580a100ea03ec2a4841501f20ee424e914681f3152420c84b900ea03ec002822a81d302f400f82870142231c03a80fb000a03a407c813304570e041c683148267152405e80f900ea03ec27783b881f301d4050801f050e231c07491d301f6152400282a1099a17441c2830301db12948a340e9a3a6152400283c9070a12e428a85130d4e0a8473481a28143007c14380ed10fa028428b851b03460b444548519119e001410d82c709f201d403680510cb634943ee82390dd20112050c01f050e03b443e807501f6126418180f907fe0ff405080e9109a15ac09140f981f201d40028315019a022a07cc0fb09320ee403a40f380863a92076c075039603b482e80f881db1b3c00f82871152072c03a8051000a08e40b986d1109a033413680730111038e028801f0c7501d6076900f0a9201d428f8149019a0ef430492071f1203cc07d80050b8e00cc099822b06060e0c24f84a301c6)) (q (ReplayFast.packedGroup 6 0x2042f682c1080e040c2e488be820703e41048103016602d444e410384da039400a83e5020602dc0b4886f0dba2062081c5050cf60f9444b880d09120a443d140f98bda007c6b14059810e01d404280dd010209b4039801701ce03ec3fc88b3121a238c46381550cf60b0402c88f9093e02dc181889f016a0fc4129828d1036241c26f80e983e641b202cc7f911ae238c18d801701ce055c18380e910e207f40b481c900b20ac444f881b129e242a074c01f00962c6a06ec08104da01d4042801f01f615240ab824b2146014412386010336021c17784a5052641c418180ad8caa0a02040c075010a03ec071808100a2098c04380dc8103020403a8549010a1824071801701f6458438580270ad60fcc8a183030a22147c4d880ac810301d42a480850c12038c19880fb02ae15b412a80e901ca0114043830323c60fc40408095029a35ec66a8d1d076630a2074c08500ea038c00b801f01f6001401383f30606144428f808702160a94142811b05e602b61dc80ac81c71524252860104960954041c0e105c501d60428017000a1474041809905de0b5416d82cf021202cc07184a5093e147400f8017000a043c07d854906ee181403a85df0caa15e2071c0850a3a020c04c82f101f603761818a7b01c9026600f85490cee02647ff81a6813303ec252916101320c0a041c51d010a007c07d854904da020c73784a501ba091c0d340dd8a3a007c2a4815705e60b540cd860500ea159a041c0dd002e00140ab83f107da020c17982db021200e4086408384da037400f91650a3a021400b8549000a091c0d386770852053c224808281bb09b400f82cf1fc2267c14282a70af5033e07d854904a214a2043c017000a144428f810e810b03ec28b913b0a820212041c3ed07e2005c0ab8083023a046c0de857c810b03ec28b8303002e00141da8fcd098e11ea041c1570176175414040818ada007c030884b07622a52030ca2900c2295203ac5830ce101865148a2d144d01460ae8045803e0bc417b8284802f007c07d805100ea005c0998045039601841d580810da608e404184451bae045c24c83ce8107020c0998051002e0204369823900ea011403083ab0396007c07d8331022e375c22786bf01c5020e0998051002e02043698239008a01d403083ab0396007c07d833501050206022807500c2021c1d581cb0266005c00f80fb01020cd473180d30452020e2518ed1079e045a040c075008a018404283ab01d2072c0998017003e3bb408b8081088a255c0bd817f004e020a040c08100ea01140308085010e007c8b280fb0a9200140698e3d0c020b4425281fb060604d41f684908103005c00f807500c23bb408b8045010a021c1d581cb02660f4c28b80d305a241040fd80270ad6020c33080dc80c303e408180cf000a01d40308103028a022c07c8017003e0204197811701d204cc1318073215205fc06a80828207011407c82d11ffd03e60998017003e0204197811700c2014400280f90da608e482986c081f3007c0308075000a0514069846b21f9020603080e90266005c03a8051003e001419a8081030205fc06e808306d24094891811701f208e436981450042022a07cc13301d2004c02281cb000a05e439a86fc8103020402281f701e709b4267408180c204cc00b807500da01444298081104a0aec0798229047208ec8dc86d30dd2034c3ee85191c4a2182079c00500ea0184040808b01220cd407481331242008404140818266005c03a8051028a146c36980f90472212a030c00500c2040c1c040618266018406e80e9030202040228075026e075c00b801f065e213c08b833b068642a489180f30105040e07d83f5240903ce04c8eba81d30e6c00b40dd802e014400f827b1911020e00b8051003e09ec51f408180c2011403a813703aa055c0414061808a01d409b81d703aa072c0998017003e03ec030817b01020c0c8668f39022e05d437e874101ba09c41d28e4f01aa0e5206ec5a5003e1524081856704c20cd479981a6810301840228075026e075c040859f003e162c2b386190ce9020600f854902ae12842b1836d092a162c23b81a680c3007c07d800500c209c411f856d06063944266838480c3011403a813703ae075407d800502ae0a24030808101ba0c0c2d290ed07ea439475240dd894612942b64061808a01d409b81d701f6001404580dd06060184124861903c103761fe90ec80c312940228017003e03ec2b4856d0b0a0d6c0308e5104b6045a022c017008a052c0db4045802e01d400f80fb014203a418180f30da606a4022842f0c91011600b814b000a01d4046820701e61b4c07d80a101d20c0c022901901ba0786251856c81bb037403941a9800a01d40a5801701e61b4c04780fb014203a4181801f08ca40fc36d414b80ea0f2c09bc6d7002d03ce03a80e9002e007c09b83ab01e6474c08b4137817a005c03a8005011e0e5436b40f381f601d405080e90606005c2a480f3089e13bc07140f38266014411c8fd1025603ca099c01700a209ec20740f380ea028402280e9000a023c04480f301f644ea079c01f0a9203cc2c191470ce103ce07d83030a9213bc2a4860101f60c0c00b8075003e03cc1e8811704b6036412540f381f6007c26682070606005c80c827f022e096c83b824b01b63eea074c075002e0014074808f07a6) (ReplayFast.packedGroup 6 0xbac52f406185020c0a025c1ef00962272026c04d01b2009202cc123152235e42158d92809b01340128017003e03ec2a48059027604f418183f107da0fcc18d80cd01960cc40d3860504aa01d41368025009a03ec00b8059027a0c0c1f883f307da0c6c06683310a92032c302813b003e069c12a806100eb159c0ab8095004e335468e8d7b1b2a2a4c0bf842a80b3009406b8017000a0164084811d01f601640438303000a005c084801f0a9202cc05a85df01590186026802501aa0bb202cc04d003e03ec0ab80590a2e0c0c1f883ed07e6159c030819b00df0bcc17c828480c3005c00f854900c20a940598105016a0a144c685df059e16341274061803e0014032857d0546017e48882f305090166012801f01f6152406982c924b20a1430082a7050239ba026c025002e03ec2a48e6307de128c73783030c0204f41568086809707bc45285c511fd012600f8dbe804b03ec012804900a2021c1f79204804b03ec0248e630a92009430486050a3a36ba012c04909460134025804907de03ec731801f000a39bc18182550a22147c128808704e2467c4c6858d004a114426e8e2d004202241a8402581f601241f78e6f1cc6013412a8271233e0c0c043851f003e14444c6858d1c820944012804b096e307c867844d182d0136012804b00920fbc07d8e63003e01341388daf233e033c288851f0a3a021c4c6858d185e007c002801702160a9414282f30166030413c89b100be244406f404d804a012c07d80491cc6055c02c804d0a6e3944037805f04fe0d7411884d900c101be0ab8bf917ce02040c0836d1851013607d804907de0c0c043801f000a147c00b851102160a9414282f3131a0164025854902ae02cc4d880b50bbe244402684dd217221e2026c025009603ec0248e6302ae01340b980bf061a32840ad882a80b3012c02483ef002e007c07d800500b201d418185110a3e094404388b5021626344168021022221ec04487ed021a01bc2028bba8103055c5fc8be702fe28c202cc04907de03ec2518e2d06060114043402580920fbc07d8059109601d41818087008a009471640758946012202cc04907de03ec02c851f2409017e0f282a080b3012c07d80491cc6007c03a805922ca0214040805f0959020600f8c3480b3007c00285b309ba016444685eb186901d602580fb0092398c00b801f000a01d4288851d010e042c152828505e60204026808584aa17b402c8860810303cc256407580920fbc07d9204809b13041e58c2c809701241f780fb1cc6012c48684a31cdd012e07d80491cc622cc00f85490cae1824025807510ae013412a82711b5e467c28f8087131a221c2c6817317ea08f4676404d81f60124731804c80eb152407d80491cc6195c304805904aa013202fc4a3004a462202cc27122f501362a486570c1222cc00f8d631a5608e461a404b81f601241f785112409012600b80e7010a01d4040826d00e6037402480e9103a016402688d70ff22434471887107ca19ec02580f90a22041c082883910363e9426f829b05861214036806f00be02e207cc26d00e61fe4471804b0cf60f940aa890509fe134c1c788f91c6202d400a86dd1035013640e85490c1209b40398331009a22f447588df100621dc1f08489009603e420c825c81f3005c0738107020a210c4118507017e260c14d404d903a1524304826d00e6005c07c85ed0206041402681ed15fd040e002838281f3141433d801701ce22ac3f688ad10ca12241f0815500960a6c1c7810c80b3020402480e9103a01d42a4808501ba182413680730662005c00f80fb000a055c1f6805906060bfc28f82510216263415280b3016a022414282f3033641fc07c810302261fb445a882d10f622c40378405176d044e15085ed03ca30b2081c2a1117a210c4488299017e130207cc8d70ff222cc48688f9113e2414438883907d223a412984d103d61caa074c01701f603a41f6805906060bfc28f89b080b3016404040e9810203e400b40498102005c074804901f3046c3bf40e9810e020407d83ed06060166252828e809301d42a4808501ba1824040826d00e60cc418d80590092106c1df841501d2135c08180f90fe21fb41f0922a82070a8445e88df05320c1c69b8239182103e61df8103115222fc16080f8820705541df83e509ae19ec28287870fba0af407c865d115503e6282867b20461d141f2815509ae1524304830701f2095435040f9a2c21c2c00a854d069903a603a8549010a0374304833108361054150808701f622b447585ed080e0c0c1dc836f1102130411c84628093016418d808700ea152404280dd0c1202041368073066203ec02488d1115a1fcc46088e111d60fa42f682c102aa127c05b830311320fc41048253051a239469b8d4303e60cec70f404980b20204136807300ea005c07380490fe2200c3f787f709120f8433d8505016e02d43f587e1051a054c26f906a8093021c06e8075002e039c07d815501f222f448188cf093e02dc05a82b70606229c41183f10412094c146804909be24644c280e881f3016403a8549010a0374304801f0206137c08681131022186c40c80f90bb208244064113816602d4462889d041203e2086c2131161040e02c85050cf6037400b80e7020622ac45891a5016a3884089880e820701641f2815500ea152404280dd0c12))) (q (q (ReplayFast.packedGroup 6 0x1401290b70041015e0108539004a007c2a486090cee04542c7909900ae0fd42be4057804a0084026c3930801012e01280cd002e04ec0658139004214e400f854903b2012c30490e10ced012e00b813b0272076406a81571d2e0334065801f207e015c0258b85002e04e406580cd01aa055c74b813b03b2007c81f80570096009419980331a46297c6838c9d04aa002c06b914f05122624111811d1a2202ec226841b1d21012e025804d03a2016e448900310f501360ab8a970d46336a025c157143e2f245b98b9502fe08ec4254049804a00f60e8869c80730084054819521e1008607d80b9007a1524024802122c2180430282d51ffd00860248025007a008400b801f01f60014051804b01b20c0c05580d30072043c04185130daa01c42c88bca809703ec784806f01d200f402480a30156034c04385470175012601e801701f6012424f8303009604f4069826324b202d4032404b893e02d4072804500c90126012803d0666008402f8017003e15240ab804d049645842ed804901ca38b429b82e314ba0c7412a80990ada40fc8d882ef05e60b3c01c8227015e0724025807103122ad40dd8b748093152402f804d22c2176c125803d05e2011413480ad00960954024404d81f601342518060809b03ec02682f305f20bf404a8f08809b0c74010805f002e03ec2a481571d2e02bc02d804d094a453c18185e1027a021a02dc03d0042009402b8e3d01a63afc2c84057804a005c00f813d0276198a028c025003e163c2c5903f1c7901362b68025007a0ccc010801f03ba16c407e8075207e032c12a403d81f612640304021804a005c00f80fb000a008424c83030a36143c01e898d021d0086012801701f60014199805109460c0c0a0804d007a00840fc848100ae3b1471e80a3013a021c01c811b01760a8c725806880af005c07280450071014602f801701f61524002805100b609c4252830309f201940a0804d021e01cc2898057039a453a02bc025002e00f402b806d0a92179430482d1013a091c14582ab017a037c33e80f90206037441884c911bd016e0288025002e03ec2a4800500b61814300826305aa091c73b813903be3b342898109013a0c0c09080db0105016e0128017000a031c02d813f011d016e06382d105b2016a063c051015a3bfc02dc25500b502b600b801f000a40fc33a8513021d016e02f80171d8a02b42a480c71212016c05b85db11f2170c024405b921215242ee805a818f005c76280fb080e0182056c025066623d448588dd1176246c19185eb01c101462a480ad018e014430280f301f6038c03040f3804a005c00f903f200e263401e40c7815a009400b801f01f6152409c81df1c7a263430085131e1102b6037804500da017c012801701ce007c07d84a5060613e40568141052600f416581a30b0a4454142828b0546031c0289259017a179406f867d01f2040c06e88971062237c42780f310d1040e012801701ce23dc41a889b10a603cc43640f9802e039c41c890d113e21c442b80f382a204c4163825903d23c4206fc02511ea237448580dd89120c52063c0250a921824802870a80df007c03740ad804a005c00f80050282022c01e82cb131a068c2898e92815702b40129103002e152405540ada252005a055c13d02860504123829480b7227c2e2804880af055c157805b00ad020e012801701563dec01e4065802e0014575405f802e007c07d800500ca02b406f805f01060c0c33a80dd0212152424c80c70c09037607d80ad00be020c1818065003e15241598655093e02cc2ef40c190aa213c18388508107148428980dc80bf017c07d80830a3644ea02fc05f01e603ec060830281e7020c00b80fb027a3c22074c0fb00be127c18140e19836342c11c8d42810702b403280fb00be0c0c24c85490c023bfc06982550946020a06fc01f1355037600b801f000a042c08782b30509033e43281bb156502b607d8017015a0b6c0a1813b06061264060c4a301c502b607d801f05de195403280ad0173038403040ad802e03ec2a48005015a0c0c24c849f0946177c06c80b301c60b3c08440ad85e60bc400b8549000a14dc07280870bbe02d4084810b0a1e0b240694087802e0014059810902163bec0434095802e04f400f8005050a092408780878a1e034a040c0711795019607d84a500c30c0c02fc025002e0014078404d804a005c002814101150096012804d01f6398c0438dae804b01342528025002e007c07d800500c2145c066830307e20fb41f9808100ca0424140857d054e017a040c017023a013407d84a500c2145c18183ed07e20094066897f02ae15f405c80951d4a072406a84af03fa15ac38585f7211e1634042808103a2016204ac11b002d021e04380ad054a0302030c02501aa013425280fb02ae033c04a85d501660184060c025002e001406040cf809a1294012801701f6001405a80b90606030609e8511021502e61f683f1009a007c14085d31e25025602684a5004a005c07d800502ae279c05d811d015a0c0c1f883ed07e602547528ee8815b009400b801f027a021c06982c905090256026801713ce09c40ab83f107da15f475289b906620fb41f8856b010a0c7404a81d1076e0166284812300b2287c1a3884e812b0cc41f883b70101021618e800510fe16cc35284f6810315ac0918d191a0e) (ReplayFast.packedGroup 6 0x214035807c812310947ed406b8076138401c9077074212fc315806b0b0215e40da859f1b2e34fc10b8eb702ce08ec3798a4f1ad902163088084811f028c6a0408589c200e40478085007e167c1e591c6811f138403e809100e20e1c1cc808f173a35b48c68d2c811f027c0518425014a023a038c59f1d4a01c2052c71920b6421c5d940a39b3a46345d8409f813e2c146a18d410c7a17a45ff80d514d102768c68b04812b025404e40a18ec2102a04fc0e70abd025601a8095175a2ecc2938bb0812b1a6c38b80951e6a365204ecd3d012a2e3a04ccd47160e01445c840958302166a048cd3f1b3246345d740859a7e2c846cc8d9704763a6a03ec07d0966021409391d3176e18446d3918d1a9102166c58085175625141e580390c624012042c6111b1e463469d407d812a01f409391d3010a2edc0c081d100a21a2459586fd0dea00ec35e8ddd0742151479083ab1ae627bc1b88091036a019a042d1d3024e060426280851fd647b483e844501322f245a68ab30482003c0dd8e0e813709048c0409980a22ce43238ac480fb025425986111b1e01f40398baa80fb00d44eb89d9030207440288689163a1bf437a85451e42138435e8ddd0f020eac6b28d8d00fa01ec1b881650ab2061c09781f307d6026c0dc821920c5025e2188564812b02542598d88812b049c8e98da3177e13140428c251fd604b483e84451b6209d48fc408f8e6e1cca045c44d1ce9021e3068e3e810b16f401e40838412269c4d28214804b0eac19a8024810308f4775407f866a37ea03bcedd14750016002824c80eb00147404073800a3a62038c005210101be0028dca80db106c212826b188901a621b8f1e80cb468c0cb91ca80c706d48d187831eb901860c08ad6800f0014003404588de011202fc2251c2a11042f1405b889a3b4a02ccefd1e99015e2128de080ab08ec775869b04221bf488d816e80a7064c81280551e920d7c03f8fa0809b1134311404b8b7600e2024c33d0691011e2db8038808b16dc80f86ea808742ac7678f54807b11bc80f8dc6807300142a54025a396401430587ba80430014741401f86ce0d8a00bce9f000b055c002802500420f5c29c8541007a005c00a804b07ea0fdc1fc832f004e09b400f806d011a022c0fb82370336162c8e5854d008d007e00b802100960fd41fc802707ee007c022803d0a72009401c82f303ee053c44587e900e2427a01cc0210a72012c2a090c30072005c1fa83f9004e09b41fb8045004a055c0cd82890392153464d82b51f6a15ec0ee85d500ae222a01cc0170042012c1fa83f9004e09b40ab82ef05f23c6c0cd854d0099007e010801f007216a40294039802e008400f836b007201642a68015007a150429c83d7004a00141fb83f91936010c036808d011603442c5804787ce01244ca87f10fea011c3fc4049802e00841b5854d002a0f5c01288d911e2241c023c265053e0292021c02107ee005c00f8039004a012400b8021003e0fe41fb80390a9a010c022815711161fa402682b505de07244318047101602cc02bc87902be01143f4815505ce005c00a80210a720f5c01289951c3e01c412983bd10f50136012802107ee0fe402287e91116005c00a803d0a72053c0388994803f005c01e80210a72009400f800502ae013402983f507f2009c136819b05e607dc046858f029e0202029c053008601140ab8ea51101014e0128005070e0e02024c1dd1f66076200bc021002e16840244017803e008429c80250092163c2c591b1007a150400b854902ae03948b082fd05ee098c3028053039215f41fa87930b5d014e86980208093015c0ab819d008a00f40108541004a001402481230b66077404580d105fa0392024c18b004101160108025000a072c02280a1011a027c0294045808a012402b4059804200941ab4057807a00842a080e522c209b411f40498042015c1ff8049039d015e0228057008a00841b5856b009305ec01281cb00420114871803d003e0124038812b0da2349401281cb004201148718f6f04721a5a024c0250396008402290e30d9101160e58025008a01342c78048809b00840ab81cf04da48ca024cf6f008a072c01e80210a72009400b815700960fd41fc802704da066c17990a303fa053c0318071012e2d345c28239019d01160108025000a42dc0e5804500b2055c0ce803d0042150429c804b07f203948b082f1029e03f2022c05902ae067401e80210a8214e400b801f0a9200141fd83ff07ee0c6c072916105e20114131814f0cee043c30180491f86013202cc021004a438202bc02107fa055c2b58567040609c40cc80a700a7014c01083f900ed01460dd800f0d8900f606a803c809b0094002808b06360cbc091808501821422025c0250a4900f601e80250042150400284e3070100f60108025000a42dc01e802504560082024c02500e200140458333024601642d9403d807a034c0108025009201442c78245009640dc026404b804a163c010801702ae115c7664049807a034c1318025003e03b40ee8bcb004a01c4039856b02d500f60108025002e007c09c80cb0276033419980d500960bf42d68057207e01440ee805f0092348c5e4803d1b3101260ee801702ae095402d870b1ede15ac03989b900c601245c28b730476033a024c0250666007c03080491a49018600f8d9a80bf)) (q (ReplayFast.packedGroup 6 0x6cc1048dcc818b003c00580d513ed01de03a807700e20344067807700e2004c3878bd7018a2f62067c077019e036c69680c51a65036e11a83ab0082132c00980dd018a08d4265804107562c2c0dd80db172903765c78b050376036e0178fa903a20334384812b045a06ca067c077019d034663380c518d9033e0388c5d018a317a03bc0b900e2001c020807715a6049c56c40778156049c06a8076815702ac10b84e118ed033601981d10d7101de0dd802f00ed031e633812718d902e603880b3800e0104057cc5d024e317a055d13715a501c62018073004201c405580c700a202bc5528009142203545a1844f016502be03880cd00a209ec8c69149047218445768be7001202ba038c021019a031c0778051019e1a6c37e8717030602e4066827b041e014405586bb0c222f9c66d807119d602be06a8a50815700840668051015602bc8c6861101a102be5b58011154902ae066827b00a2033c06380030d36060c3a18717041e08a405780ab16d62dcc5bb80db16e102ae34d870900061cdc3a181d1036606d430880aa81b718d471340ab99722bb40558cd4815f033c0018737030602e42cd817b015e01fe3088cdb09c2468c03f8cde81a332e40088aec818f033402880c7231a0344093861119b5035e0c2859c81a3184466240cf805a00c4552407d867601f449b40cd80e60262065c00d0115031e5b6812716e502660108098814b39541ba80a48183061404982a8817318445bb40b5889a02ce1cc8ef2815f184465c40ab802224dc8fe8fed070e473c66f409980a232a40558035013201445b48ae3194a1844658844d013a191c0018be10012035452140ab813201446548ae322621d943088cb1089a46dc730841b04d632ba053c37507323954052c0b3063d02660288099024e329a04cc0511959022e19e848700fb3eac7c1405180420142037c23b1dd501ae057838480a301cc037806b00fa01440458099156206040528959155d029655480b90c222ada04cc035001e1a6c00786f1226a2e4c05290c9002e2f02045c03517422aac89a800f1b9d014603e803500de01ac04580b503a2014405381810d121be437d87070e2a074401a8de50b3603344fe80990b7a3f52053c0ab0b72029a028c1bb00a2003c0e88fa90e1206cc13d89591a8d02d601a80b516062c548c6827b098a2c648a4923b047211c455f408b80fa00d4037806b0116074406080c70d121bec34f8715013a184406540cd84f606cc0b0820c81972c3c13d84e11bb62cf2063c611015503060e8800f00a206ec7d480030e121d0c3b281b304f601643088d5481733dc434f809c811700d404580b583a2003c02881bb1f5234c43848926814f029c59440b3887e17fc056c4bf0ac902ae3098b34814f131436540a384ee102a04ec7650e86016602c91b680fb01bc03e80a3013a01c4559409d80de01f400780a30c2201c404e40a395562e34007818321922e9c00b8ba480fb01f430881d1006a3794051809f13fa463450540a383a200d46f2807d001e06ec7d48709036609ec04f807114dd01f6037808b00d601bc01a807d0376003c0e88fa90e1206cc13d84b31a5d01f603e808b960646343088b1880fb07446f2800f03763ea42cd86930e1205ec35a81b312fa09ec533807d0c2234da038c39900e101f600187430d361ecc226808b1d223d3476184ab09520cd424683db1c7e182c013406f815601ac01a807d00de029c05a80a2814f00d400980b9014e004c05640a795160144501407d806a02ac009806b00fa029c05980b98152286a059c06b015601f4053803501470cf400984871f06028c05940a78c22029c05ac17f0c51029e01a8013014e0f3454640b389b63b7450d40af870e0eac39784111d8502b601a80a8815718440378035002601ac05580ad01533fac7988445083602a2056cb9103062eea055c035002601ac053806f03a200d4009869b0dfa3c3c05580d504f902ae7658f151a9902a676180a30e5d029e7f58f31088a106c761892b01470eac1c3924080df00d4009806b0d36000c37887090e2e1cdc03e80a3014e16e40548181226a3fb40378ab481532e4c558827b20c206ec10781730365029e01a801300061d0c34d86f1014a44d48fe8ab6814b2e4c0c18bc28147184403e806b006a004c00187650d361c2437e86bb03a20604051844d236e4634730841b04d6354a051cd55166a09ec0dd81b280fb01f430884e1006a004c04e8071070e1cbc2128bcd03062e5a04ecbc903062e5203ec03500d6004c00187650d361bf401c85b90d7605ec03e80712166468a03ec013014a432421291b71ab5009e0138fa10add01ae010806b024e474c03e8013001e002c04e80a31d42281a051c035014502760938353013901f603591d3006a01f409384e1014e2f1c8648b94814f02948648b0b0bd229ba03ec06b1d4201f403590570e6e1d9409384e1014e35fc8648d32814f13848e981271e8e2f1c052c4e10c2236e48c68d58813b004c04e40a38a1235e434486fd0d3602760078b1680df004c01a869b0006374437887370422058c0da864b0b5501ae035800f00260274037803f1cae2c4a04ec02100d6003c556809d0c222c9204fc3991d15025610b872080d701cc035408f8e22059a042c217125901ae042806b0c22170404a408589c21844047406b8c22) (ReplayFast.packedGroup 6 0x1ea0acc0090126399c3474155889a3a420a9c03f07720e120a8c3991d19052664b814780a2331a0a2cc9300a232ca096c2b90859049664e805119b9048e01f83b902170ae41c040f79fae0c0477540ef8e323c8a05ed18504fa2fc2057c01300222b8204dc00d0245020610b8d1a80d33ec48d89004808b0044347403d9d4a13c42bd4031a3a6049c018803d08de3fac5e5403d807a00c4093815116bd00f6022803d00d203ba01ec031024e2e540188127170a2d345e58127174647b45598011233500c60ae803d0062057c0408153098e0104085403d8062057c04d85bb007a055204dc09b02be049c6ae409b813611bc0af80e7050e049c0ee803108060c8413d80af1a4607448a489610452381c81f89630a0a116c3a487dd0cb902be8c681588137057c0938031181230b48c68bf4810305445ee4031a3e6057c01881271b7900c6190812702be02f40a881450062020405780f718b50206008802115bd00c6093803101021a6c37e809b1e2e33b204dc0310295020609680810642049c0af80bd02a20514008809b021f0084588409b817a092c0a88287047a026c0b28125207e05240a3896712d614dc17885e71312187c4b4409b807609ec4ae814921d20f041c2408182be049c05e81511fa611141908045028a092c8eb809b18ca02f40a8804523ae049c0af824b064205142228fd3013600cc56f80110d361bf4040821102de05ec7b48c5a813704b40b28011021e026c6764165850e0494729895c828b142405e824b03ba0a1c0a29123207e3f4c4b1895f0bda25820a8c127008205420a2c1dd0a1217946998145018d05863da8ed482bf16f470b8045808a0576195831906620ccc1e08fe682b732ec0088aee82b3049c6924157824e360a0aac127185d054e0938c8c808b049c0224151898e270c86a904b07824774279903306061174209414fa31a361a022c4b3008a35720a6ce110ad101160a6804517ca11bc82a8e71000e0f041be917d086640ca022c14d096601d40108c2f191a2cec022827b001e06ec0478dba829b12cc8f98075000e00a466e8d831b7a3234009814b84f64652099c1370265051614b812d12b5050e64a800f15e50506091800915a104fe08e8a5700122bca08dcf03023503be077852302e104f623e8aab0012285a09dc011158d04e65138009157904de006801113f904d652a800915e104ce5338009160503be82180ef0f16148c6ec4131826229fc0088a0c826300240068b1a825f16dc21c85f4824728dc00889f68243048453e801114150486004800d1631047e51a800915990476006801113f5046e7a28c94822f2bbc0048a52822b05bc298817082273d942cd4111a3fe05c2077cea1086e410c0778fcf069e382c18b410f847a4602029c053000d03be29d80ee80c300ac03040d78022035a086c3991e25042e86d8e708213004434841079fee1d1a082c3990b01040e1ac859681fb07dc13340fb82b2014207cc3ef128d03ce137912e81df047c7d640ed801e00bc343406f8a5601ba074c6111835038607081af03563caa072c26b239e106c49a40638006018a071c26b0c96106c49a857881c33b740d28de4811f085c04740df889a113c60840dd875a0ebc246835481b7072c3c840d184763d448e640cf92b2363a062c03301731a648e640ad8d323c5204cd0490cd2485a042ce112345018e6e68dd10e6e018a03ecc031ed2356a031c17b00c501668d1864d23950146259805100b2026403e85a7199501f602c8051018a014402c8ae900fa292400480ad017101f602c8051010a332404c803f15d200bc0678cbd00fa0f0c65a407d802201f2067d23d1995021602c8051010a031661f805100b2026407f8cca810b014402c8099018a021465a40c58172014402c8ae9002202b60c180ac8173014402c8ca881530614154409980b20144054809900a201645b7918d015b184466640ab8022484204cc05100b20264054c075187d018600480930686061400e405180e6008403a805900a202a40304083801e033a030c0ad00c225645ac40618b7a13140e8808315a2106420b8fc907321114195849323be490423383ab130e01844ab40a980ea014402c80ab002602b405c8aa3005e02a205cc013006602a2056cad501062d72055c4b318ea07fc63f407f83fe2eda038cd3b03fe3522036cfeb2482117c23582b880b30084039805900e201b403f8acb013f0e641cf407f80ea01b402c807100fe00245198399063e1d1c72a843f003e02b4621407f80e201645a9802f0d361bf461c91cd0c22311a036c07500b201c45a98c3b00b201c45658011013e3f742cd87650e6e05ec03691b7188e01fc00b8c411fda311204fc07500b201c461e81271885021601f8f431d1613ac21d83b909d212fc1c240778de6429202cc07300ea021403b8071154602ac01981d11bca27dc04f8ad70d121bf43a087630c22016456e40ab80e202145688013154600cc34d86fd1e1e184456e823b159d021603a80ab00e2003c0dd802f019e13840428b60815701d40388b570107003c017869b0e121bf40dd81d10b363c3c0d9817d010644da03bc077017201c423980ab018a0344007800b157627dc1a981d315ae379c56d40d181a22aec07b8aa2818b0314055812715b20346055812716be033e01781bb1f52074437e870902f2)))) (q (q (q (ReplayFast.packedGroup 6 0x322c59c8011226206dc3b283231cc1007e0028d73000a007c8c680ef0c2e0104636401f800a360200ec00d00222a148d48b20800b0014259801d00a2001200ec0050176008c00f80dd078600147908b051a7a2e3c69f80a70e8e29a419a8185003903760028f21003e008c1a981eb1a762c1429a815312862e3c53480330012000c3b281a91a7d033e3088d42803f007c00280bb8d66484c4a483990bfe12fc1bf409593d62a4c5e189ed02262cd200fc3c3019e025405d801f0009033e05d8095000a008c06e84730e8e0e6472a855f019e0c7c1b9816708360fbc3b281cc812b02ec0118005020e067c4a181e90a6e02541e18399097e15940b5823b0ebe276c4ee8a8516422ebc0da8036819f033c5d5918d18e905a60b4900482d7278c4f08bb3150e2c94089c009022600da0b3c0ef00062a1c0048b2482a714dc0a9402380e6008a094c24112e503ce0bd82a8816f08e4787807d81921bf2011c473000a03ec05c807d0642008c00280fb017201f405b80dd8752071484b8ffd0afa08140d040b7800a01f407d80b9012b37541d4865e80fb001407d80b9012a01f405b801f814e00e40ee801f097e3fec1cc818906fe194431686250a3e035412582dd02d6250414440b7800a03ec05c807d07320c7c05b8166817738640024095800a03ec70c80b880fb001407d80b9128605240f586110a6a14dc25f8747066a0e6472b837f063e11b42b280290756147428f83250e7a1cfc3a187070e2a1a7c03e80b702e205bc80e817b012901f60a482731f1602ec71980d31c5e084410680dd036a3bdc03e40dd9eda06ca05dc2ef0442056a04ac17702ea08a40e582dc81070bdc0948269017500160dc800480bf3ec428e907e800b041c041805f03c203cc1cc8e5507861d1c18f84611e2606fc26a81fb06060f1c2b2846d0a2600140dd40838322041c1cc8e55078611cc3a3831f1d1a3c4c06e859309aa17fc236808303f60dcc1e385650b460354289800503f236b46a78bbd231a320a002c59122a20764002860681070e6474683c31cae00a47908191037a3a2c6ae8dbb179602540418a06807b3c6c827803c83f706247fb82f90ca907e61cc831f08361d1c19a847303f206042ad878f0ec606a20fccbc51b6e32242ca8c2a83ef01cc51140f381e6017c1cc8747037a0c7c19a841b1b3630bc6fe8da881e703cc02f83991caa1d1c18f8f1309aa03541b9419f87462602079c05f07321d1c0de831f1e26468405b816e80bf110470a819f14823a34112805f0aee03ca0f5c1eb06360c7c1b085fe83c30e640cace8d01b906461e180b882cf05bc0a1c26d0229007e0a1831b063e10fc00f4143872e0e4400f8e7c812f00c404b41418016065200ec0090039026e0a08305013502be057814282b714b40a4c1911e95045e2728075099903e624d80f880c7004c03140f3894203ca05cc117017201445b3411796f202e605c80b5192e049c64e40b980a202e2083c3a7087e0c7a06ec127129211d40868f0b020e062417c8f048173337405a8127198d02d60a480b51932014466740b5816a1384651805101ba045c65980b920ee151425383ab1c06338a05cc03302b602e46714117802e02d206ec151016b052408b81e1016a045c06e8033192a327c21286111942113417d8e91075615140b340b5822e052405a81e180a2326205ac0dd03c202d465041e18c22045a06ec051022d032622787410d9a1d8c88891070192102406e840c822f05246678ca3028a045c0108125006632ec670815b000602e439b8ce31fda335c0b9c1ef0071045e0a48ccf1e42045c1cc8ef3089e03545f441178066045c0f040198d161ab404980190646006a00cc02b00121a2c356809302b205cc00c41ef8d361bf40f783ab200a3ec42f981cb03e73d5c85341ef8d1e167c7c183351f02472c0e585f320fd07b61e3859f214e468c2508daf0572139c2cc415d80564464049815c83d70e441cb81e98bfe0d9418141bd873206f20a4c125009600c40a484b31946338c659918d239a312437e84c70f2601043a083ab078e3b5c096903d17d1079e019844d0d8e3f7406187b50cf619fc2f740c3889a1a3c061844f1d2224c43ea8ec30842107419b83af0201021e1a080871c9107961b984d51e2506266f884d50311078e22a87751ec100963a187b50049078634a8df3024a06a672a81a8812f0dd404b41df8042066a0e9c03b07aa0e0c1c283c72185025e04b81d2813b000c04e40a380063e0c3b280a2812f1d1c72a839905d213d404b41d392b210d43a38e550732062417484ed0caa043417c810683530e6418f841b0351073e00187650e861d1c1cc8335063e106c20584a71f460dfa0e6c9f1081506f67bc831e837716fc01c4025889a3ddc0128f4c821304243588ebc83730e6482141659e6205947f541b78d1a37ea0bec17d04d506be51c833d18d106766bd86171ae1003e015800f03390076015801c8317106c212818a8353102c21f84a70ac9069e2588564803b024c00e41a39fba293a0cec9230211066e009800f1635065e19d8c2a832b373c75e418b84d635020a9c4bf02a50626082924d1be101de03b8ebc830f000c30b417d883601220a6c14d0ad505ae80e857c82d30eac0ac4167815e32520acc02b02b10596222841b1cfd057e11a839f07560e1c7c7415d9c56) (ReplayFast.packedGroup 6 0x3c3c0bd816f0422049c6ac8d5b084a1734730404380e6014c00e804d23ae01fc0c58b8f1a7a2c140e880330022010c53480cf015a03545ff407fa3ae01fc00b80da80ff01fc5c98b9706761844778844d173101fe00281d10066184403f833b016e02f45868d5f089a02aa05eceef1de2113406a8c06816f0cec09980b7161a030453840b7867610947788043089a29ca03fcd5316123554212801102a90136029801d0292475c308804d03162e3c5828d4303a21bdc5ff80d51a7e29a42cf8039022205a2026c4e10c22052402680d5032601fc054d1a31c22429a03fcb951ab6271c4e28b0b180600cc00880c2809b13843088149000a04cc026859f0072044483f90050396037406482d70756109c7c091390d1d01366ac8a6f009a356a029c053003a00140938d3280a701cc00e8611000a34b469b82e5171a11348eb8d3300a63fec03f80db1a62187469a860d01aa2ff4125847f025101fe0028b8d004a035434f8f1717f9014e5818d2d14ce04cc0298ff5012602a4698405382663f740128d32803b0084039801d1c32014c05b807f006601d40938da7047603f48c68ad4816f00140938d72813700440068a0280a7007402980bd0042049c07a8073016e386403a80c70022026a063caa11576463456340bd803a014c8e9800500ea049c1908509181e08e46f4827b018d02de019802f1541026e34d86fd185a47345a64095806600bc55540538042007402980d500ea049c03980051c32025405e8b3880a70074029809b01aa004403a812700e6001c0148e19016e02f6062818316bd02de008868b0d5a2a5c5e480d71b61026e029801d01aa001403981270a1201d400380291c32025434d86fd02f208ec6bd8ba70c5e29f204ac09b0242463409e4053803a014c00280b7012a1844039812700ea138407480bd084a45347ee8ab281d3026c090918d08f902560298007005200443088073024e138405e8425229a02547ee8a1e817b36e40628bc6816f386403a8053016e31c404d8073018a2d6205bc073024e142413d8de90476360202bc00d125d007600e800500ae184406d80bd1aca363c6c48d8d0d0602dc54080d5182902f600e861101b6015c00280bd01d203d460d823b23ae01cc5608b4901df00bc07e40e99ace35ac6b68c0b047611440b040bd803a184406d8057017a03a403991d701aa05ac11d918b01de1a0c00680c5176103be50c80fd140103a66ca823b00e62eb48eb803301fa2c7a05ec0051ada00140398b9d23ae031458980d5001229da05bc70f1412004458e40958012000a02bc01d0c22036c02b8095016e0cec07480bd0ebe462c0e280ef022611540f181ad0dfd044e60f8ac3126e03f41c38933169503be5978153184103a604a80b7067601cc8eb80e9047603540778683001a06143e58b2d01262ee2077ca03143600448e6918d0dfa056c51c40e980e62cbc5dd8011005e07443e4818501aa2a3205bcda523ae2ca4008818300ea31f204ac0051aea00140398b9f00ea19e202bc01d0c22036c05b809500ae472407a8c3123ae04ec06f405781ea30a402b8c26812b007406d8095239201cc8eb80e9179a2cf403080d5153503a600280df01aa048206fc42506763fb486880e90e6d025603980df23ae025206fcde1003e10940208bc1231a321204ac0d5012902de00e861101b600140b3807323ae044c06f80ef13a2273c5d380b7182103be11d80ef0466007c3da871300823b5479a8c6e822701cc0a18211022608cc3898f588227001458c8ba700c2044a0a1c16f01aa050a0b3c0051af603bc039819d174201048c68c6a82c303bc0b0415b80821cd20a9c0110e1d03a61d587af0005036e2da8a41044a192c13585dd087a063c241407b8022166a022c02f0022000a011c01122590076270801d0046011400e81490c2200e42cf91d70222401483f83ab0396037406482d7084e01ec63a8bab231a363a03dc00500f603d406d80e9155a2d6c008818281d308ec2af918d01fa2b4a06dcbb301d22c9406a8159150d01ee5ce8d6d231a319a022c01d0046011403d801d0292001430880390b3e475c088900520fe0eac0e580dd01923e0416b871301b608ec79a8ed1066a109c8d18193035d036e5dd8b2f002205743878a8d01aa3082022c01d004601ec00e81490c2200e42cf91d70222401483f83ab076e0f1c0e580dd01923e043c882d70eba1e9421380db179a2cf4019804481b70524212840b094e18e431f864f0bfa173c18182111ea6036471740c9a03a47dc0ec407b803a001406480231e522e7c01986111aea47348c686fd18d21af40208235073e0eac0f683a100f6064c58a809314f1032606480238292008c333901d02da05c40c691fe8193052430880390b3e475c088858d200a0eac06d8005174e2c640e880c9047230440ac811381aa29f2088c6670c4a40742bd40c9800a2e9c0198b19139e274478780f70dfa048406480d51821008e011907e81fb004407b40dd82920b2c0ad80fd05ea05b2011c14903ae075480e8110803b01cc00e401f81de185a00ec0050c22007c5d78d691b320074062401f8c22001400f8ba3176e2f246f08425178d007e308801f0046369c8c6807518fd008e01981d101ea008c11d8de1089a031418586fe804718446dc8c2d084a008c4a980d5152d008e1d582350a8a)) (q (ReplayFast.packedGroup 6 0x9c1cc8023014a299484280c8814b0e6418d831f066a106c6fe80a7012d02661cc812714b202946864023804e008c04c81b90966340204cccf71a2e029c52d4023804e01f404c8d1714b601cc0678d0f1a2e13846898ce922c602e470c80231a29033e270861119d2345413d8065066a078c06a8bf080cb472c2528064813312cc5328073009634ac6798099016b004c0088b230171026613d8035232a025e06a8bfa80fb049c68684b31a0501761cc8e8b012d009e0398a5f004e017467d4027804e344475083990636341c18f8335083637f404c405d80ba004c00880b923ae2bea02ecd25004e34440358b851fba1d9439b805d06260cd403e809981aa2fd203ec445089e0cc4683406b8836109403e405d9cc2017420440279a4a00c44ac8621098a16f46838cfb18aa41dc57d801100d62e147938417088a106c2978d190c2202640b28d21066a3c1c0138193016a4324676406b9a4a256467d84c520ee2bec008862118aa00d40188d070b7a00fc0358fc68193184453140c7800a360a061c18102fe2a52060c0fb0026002c05ec00514fd02de1e3804101e102ae00c81468047183419d89bd1376001c014803b15ee008c055893707160e243c7844708a614cc2ab8f5b0f3607c48a240b384f63d8406a8bec815b2be48578afe8137006466980fb1b6902160428bef12b23c8455e802f17e20e645fa81cf014a04e2042c12717e901fe1c19013070101f61358d2080bb0174690402b80fa2d540158acc80fb00b4322407b879607542c74071884a00fc3ad40618b3e488c0e3847880af0cd4856405580e62ae2026c035005e2b42022cfb11f6a032417e81d880870e6472a81bd0e8e079418f403780720f2c4a291b5200a072c28991b10be607ca00ec3cb00d1006600c801d000a34e400c8073008500668eb804d003200c400e8d4500e6013403a8019008a00dc7fd801d1aba012c0298d57067601546048b9b18ca18cc6b1404da3ae013401b80190062007406a8c1d02a62c9a026d1d70032013402a807300ae018400c804d003a01c4387801115722d0459b8b3f08aa0342038c019003a30ac19d8b51186a074411d918d1da224a45ee4061806e3fec029801d185e2f2c11c80ef1675015e025801880ab035401b404d9d56131c022403780e600da022ce151d5601340e1905e806f00dc00e80051a7200dc021c019003a0014025807518e6053c5d44037808a00dc00e8b9b003a00cc6ab804314e9011601b8019006200746a2801d006e2e6c0a480370032007400281d11aba012c8eb8a7502622c448228044806f006401b812f00ea007402a8057178a2f3c511804b0d062f4202bc1d100664634030805700962a7a030c04b1b6d01566448c8f147e012c3418c90806f01d400c80371c2a3aac02682af0042417a01bc075003200c400e8037009631ec5da918d1b4100de0a48019003a001402591d7026200dc5b2818317a100de0e88055231a166c01b8dbc80ab2b7c51f8c8d008b024c19e80f3015100de0bd80a8803f087c136816e8033007c038801f003a00640938da88033007c00c801d1a9d006600c801f003a0354611870f0022475c598401980e6007c00e8d9123ae007c00e8bbd003e026c00e8a8f067a0744019869b0faa1bf4598801902f1007e00e8005008a015469c803701aa0074002801f02ae01f46b74037803a001469c91d71c2a06d400e8005006e007e01f8157003e005c6c3401f803e35ba01bcb1b13a627545d4803714fd0156022801d00aa018406a80731aba049c00b91d7162230245cd8d631a8a00440f34061844a409c0398a4102f6007409b8d5d162229d45cd8127012607446a2833d055101560228a4102f6007407a805501aa01cc8eb8ac900f62d4202ac045004201cc520817b003a0014098859b1572005c017805517a1011600e8005008a055c6c191d71a7235bc0308c1304721c3c3af8131037e070c7fd828900fa24cc4a283cb03ae045c28a89cc80fb304c11c89d513a62ea403e807e80c300740028b1b005e01cc06a8ba9026229fc03080c51afa05cc6c3407f982644ac5d44045803a0114039807f1aba35845cd91d7024e00cc5888d45002203546048761226501fe039801d01ea0354617865916a230cc8eb812700662b2403f8c1d00221cdc6f08dfb186a05cc0cb8c1c80ff189c7ee4045803a01fc6ae8d6114ea049c8eb800d1a8a0114588407f803a0014039807f23ae01cc09880ad010a2a5454c80df024e2a22042c42501ea02140938db3179600cc88740ad884a01cc07a80ad010a28340fb8a89153200bc062803903de2a7a056c12722aa2f2a042c085176a2ae4022c33d008a0b12042c42500663f74062872f0eca1cdc3d58e61081637ec2e5848909f6134c1a2833d13ca1c9a03fcdbb179e2a7409391d7006600346cf8b3f067a03dc00c87d480e300740028d76809b10e4885404383a2015a00ec4b3008600740388073008600746a491d7172207443088d4d000a34bc583804d14d63fec03f8d4701b6352c32180d5180101fe30884e100a7167c0c980850ad101360028d2f00220cf40ae809307560aa40bd818502de05b46a3821f1f6a4072021c04300a600740398e1909c20c8403f80b3009a049c6ac8a6f1ab610942ca80d5180501fe0938b94809b003401a86950f0a37cc3478dc50b36) (ReplayFast.packedGroup 6 0x3c0df8011002a00ac01d813f0052049c308868f0d2a372438a801f203a199c01b811504220084021822905a2082c2c88ce52412339a021c12701a6126423c81c70aea11b2010d01d0cce00e416b82cd004216442b9837d0c7100de093803f00ea167c02280610b1a0f1c8a891e0801f004400a8013005600ec09f803f005206d403a80b9001e00dc2cf84e10d1637740b18ebd195648c48648c52806f37342709112801f00ac01f80b900220054009803b027e00a40da8075001e072417782f71e360664021803718aa33b413d860f01c6444a01bc075024e44742c6858f049214748078652801f00ec01f8029036a004c00882f305f20bf40fa81fd001e2d546268acd18aa042488e8c5309c20532007c011002a004c09f81b5008600dc007812715f5010e0088cfb223a050427080a919f1003e0098011006e049c5c2800f01c63464308814c806f06d400880e30d36415c37887371d7a00dc0358425223a02a468d403780220d2402483351a0e0164682402b80ea3f2402981bf03fa07d410081c1036a395c17e80130022005408d805f0056315402a8cfa80570bf4009812700f6447427080b9015200dc015801100862bd4682810916fd017e00980111932344467b8127223a138468180a900ee343a029c05300ba03640e9405d9f9201d400991d700220054790811b18aa33ec6888055a0ae01ac77340539c6a014a026c01119f6022c68340378022005409f804d19ea00dc67b405383920a8c15882f705de004400a819900ba12fc25a805302461504058805503b60234044837700be411c2bc405f8c220b7c31b84a30b6a453c2b6405592660f2c2ba91c70071014e25a84bf002601d40088015003a00ac02986411e11014e05c84bf036a00446e6869b0de2058c75e805300aa184475686370b6a05342ba85a900fd014e009801100a613840408caa80bb0e141c1904b0c720e7406c8e6e80ab004400a84ba80a7167c8d1856903da1284085405181c20042023c0410026027c8af80248087032c008403d824e475c00880150032395c09f80e70c2213840138057010e025401bc18719fd009e310801102be340c5bf81a31a1100963108011002a04fc67d8d1100d62bec14e8ee6804304442c6401d9cae040a009c01900a10046008801900a200840128013003a29fc21a8a9c803b01740238d8480270044010801d00260094039804b008e35845e780c51b7d00760188019003900960108031002200640128027003b337405c80ab0b4e24cc00e8aef070e3e4c66b40278026009c01b8073179500de01b83ab0f2632348648d5c806f00cc0188d9b0d361bf47878229019a3b0c0958445017e0c22013c0130b8200c400c80270096007401b8069075600f401981b10356023c5cd403d8b3e004c3478063042e2e6c6a281d11f0100de00e859f0972017c83b803c803b012c4a284b90039009e0098def00e62f140e880330d1e1adc01391371b9a2cdc0da803b0a8a0e8403383ab223d009e10b8d56804b008400880bd0032017465d81df00ba00940258d86804b017400c8cbb1a72085c03740218022006402180270042064465d4021804e031c0138005006e049c5d48d771ade0084019819b16363f740768d7d007200940f78d86806f169c1e1819b163603b40178d7d0d361bf401b40278032009c66e8d5d00261c3c06a8c2e804f006402a805300ca009c6a740658072004c0938073004e35145cd8fdd006600940f78d62804f01cc009870f004e085c06a8b511866031400b8c3480ab01cc05c405380a6355c076810e80a7004c010805300aa03b40398bc480a7166c0628181166e36dc89b8017042e026a021c01100322a6452980c114ea02f40218a95018603b42cd8a0d0b4e288a021c01914a603040138217153a005c54f80c503ed009e29580628047049c0214011804e008c008806500a5021e310809f19ed019603a84b318a1014e0938a651a2e343462d805d00821e4c26389c3016e340409683ab07960e1c05a8f911a3e167c911836d0ace127420940118046009c00880531a0211cc62d4053804e008c008805314ae027c51a4053804e049c011801100a6015e67a809f189d014e0138023002201d40528c4c8023015c18281270042019400880af15ea2c043e18e191ff62bf402980ac80cb021c62d8b01005e01040938d0d00ca061c038c0171a5501960938d0d1a5201940388b8a810f049c2708087189e342402080ff03462dfa043c4e1010e01c407f8c56810f019403a8b5480cb019403a8c5680cb3f7439b876500661a6c3d484250346172c73083391bf60284397804108960cdc26989a10201015e1828a65146a138402080ff22be2984509813f0345008e0138023010e0c1402b8065023a475c08d40658046021c013805714ca13845308425024e29640388a1320b61d948db80c880af015c04b800119e5015e0038057013200fc00884e100ca2e1c82d87430c22349c01291fd1a35019601f8011084a3f7c03280d5168901962128403024e416c3b2840901aa1844150405781321384003803b15fa109430880ad15fe015c0324099824e03545f7800119cd021e0138023013201cc52b812719ea34043088cff089a33945be89b5136e02cc38987170e3237243d68763004a0c9c194840d236e33e419f83af0952021a04cc0270132))) (q (q (ReplayFast.packedGroup 5 0xbc0098aa7159a03fc57d4013800e457c2a28c5507962d52007c0071a4a00cc00785a71715003e003802f1601001e0288011002a006405c81250b4e00fc1e58fbd0206001c38780190289001e00c800500262fa2002c011002a003c0038399063e395418d802100520dcc01581bd000a3492015c151000d00a61cc853d0a7213541f7810d086a2542010c0070732003c0ca4007800e00ec01f800f002200840938bcb005600a405c85d71a4900a60078021024e00646924021806e00a4003803f004100a60088015000e00ec01b8103001e34040078007007e00ec014802c806f003c003803f007600a40088015003204fc680802d96022e2c686801f8022024c19e801f0d1d008602880b8801f003c0098075008631540168029007e00ec5c28afb008a0eac1bc91cf1a4200840268d1100623cc420d8036809b33ec008800901261094349815900f2028435a80eb034a013a010c0110012004c4ac831b063e344419a841b01760082022c0110026010c016803b15f60024014800f00da34440228cfb07320c7c2be837f09aa486a022c01301ca348421280a113e61cba006ccfb00220034026402d9f92010c0078075008a041402e80530022004c67d800d18aa344457d802d0116341c03583c51dce416c5c240538022004c67d800d1a2201ac7ed40458026344400880150c96348402285451f7a04fc0488cfa808b004c3258d2118aa34440088015008a41dc1c19059027e2bec1c38cfb005a121c5278d0720b60f145c24045808a00e2021c043001e014c8c7803880a7160432780d90ac9010e007807500b200fc1bc837b0072016c2b8804300aa18e2021c399001e010c02c837900ea00fc1bd86110742014c1ce8667201e199415c834b0106092202dd0830af501661ce80d90aaa0e1425f80d90571015608c859080a713841bf839d093e110a022c377231d010e26285bd00da3c9c20b8faf078e0edc10e897b0afd003e009800f006225642628f311fd611ac036841b08be0ae41d581a7006f004467d89531a0d00ae008800d00122c5a007c02b007600a40098011001e0e643a3831f066a106c00d8d1115f6002401080a106a6129c07c837e8043028c683401b87320c7c72a8039020e15942aa84bf0c6217fc26a858a801f00ac01d803f0026004400a813f001e2bdc67b8b810126344403e833d00420c441c380370e721ab400d4037802200ac01f911907560dfc25f84b501b20c0c2d0858f0b160b6484c402180220cf40498731003f1abc00d400f80220054009802b007604fc014800f003e33ec3478dc90f8638646908021065a341a010c01119f6016c691401f8026) (ReplayFast.packedGroup 4 0x3d848bf89670e261c5431687ad238625d42f885c315f90066003801115f631544ef800b84f624f2004c00323ae001c0028011024e349457d8e190012002c62a8bf519da052c691400b824e001c6928041013e0092001c0070006049c6928047000e000c0938c55000e000c0938d25006234440028bf519da000405d8cfa8007001c002801100062fbc6738c9700161a6c38b8013189e09ec8648f611a12005c6854013800e343468380e7008203fc02b84e1004d000e0018013003200740208011000e032c72b8d00803b001c62d40198022001c00c8c3700161a6c37884e118ae085c8ad87048033001c0028011002a010404f8621046a457c0af801d19ee0eac7638bec8027001c03a8c4a80070044003800500062fac6798c9300161a3c6e484e119de004c6729119090e252c1d58387248233a2009c007003633b2001c011000e00140098bdf04f6002c5fd8705000602145fb873702fa2fb2009c007002609ec651800700223c6438b87051ec201c4694401384f600440038013024a002c38280031a421cdc135841b0092442467d89591a21004e00d8011000e005408d869b0d1e1c5c6e48f61041e08a4009833d2232000424387d507560e1c22292411c4e4612009c0070022005408d8c9519fe432400b8cfc801f003c0038033006a)) (q (ReplayFast.packedGroup 3 0x1844010400ba3ae001c00580191a22012c691400b8022475c00380150c22006c09f80250d36313c0058d0a804b00440038015027e1a6c38b8021189a3d0467f40218d1e3724003800500220cf424391190faa0e1c1d592410541007e00384b319d1000600780090006475c0038011002a007c0008ce7026a184439d8cf1067a0274672401f800a001c008801517de02145f68abd0272022c00f803f0d55000630880050806003c0048003000e092c150847f004231646918001003633fa010c01123ae001c00a803909c2008462789a11346047c62b8e751d221cec7638423083e13f41ed8100804308f4008800704f6) (ReplayFast.packedGroup 2 0xf000600240008011002a475c00380411cae04fc009800d0196340402080ff0079000600780090006475c0038005002200540008d2519e600746868b0117f609ec4ef87171ec234ac00b804b1a52008c68b894b1a01000600780090006475c003800500220054000801f00162fbc0428bed0272))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29433 : (runProg 6 (evenMask 217) (s29433,get4 s29433 0) p29433).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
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
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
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
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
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
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h73 h74 h76 h83 h85 h89 h101 h114 h115 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u80 := (R u112 (R u96 (R u76 Z822 76) 96) 112)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s29433 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4042,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1242 96),Z6722,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2079,(R Z7346 u89 89),Z2079,Z2079⟩,(R Z3046 u115 115)⟩,⟨⟨Z334,Z4386,Z334,Z334⟩,⟨Z1508,Z6849,Z1508,Z1508⟩,⟨Z2240,Z7472,Z2240,Z2240⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z652,Z4666,Z652,Z652⟩,⟨(R u96 Z1656 96),(R (R Z6970 u61 61) u83 83),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2405 48),(R (R Z7596 u61 61) u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3509⟩,⟨⟨Z993,Z6037,Z993,Z993⟩,⟨(R (R u101 (R Z1920 u97 97) 101) u117 117),(R Z7100 u83 83),(R (R u101 (R Z1920 u97 97) 101) u117 117),(R (R u101 (R Z1920 u97 97) 101) u117 117)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z7764 u55 55),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z3759⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4182,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u74 Z1350 74),Z6745,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2141,Z7381,Z2141,Z2141⟩,Z3103⟩,⟨⟨Z386,Z4450,Z386,Z386⟩,⟨(R u96 Z1546 96),Z6885,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2285 112),(R Z7499 u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3331⟩,⟨⟨Z705,Z4751,Z705,Z705⟩,⟨Z1765,(R Z7005 u55 55),Z1765,Z1765⟩,⟨(R u112 Z2437 112),(R (R Z7627 u55 55) u83 83),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3613⟩,⟨⟨(R Z1040 u83 83),(R Z6297 u83 83),(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u118 (R u101 Z1960 101) 118),Z7131,(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨(R u118 Z2869 118),(R Z7796 u61 61),(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z3832⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4246,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1380,(R Z6793 u83 83),Z1380,Z1380⟩,⟨(R u74 Z2182 74),Z7405,(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R (R Z3179 u54 54) u61 61)⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u12 12),Z4518,(R (R (R Z533 u3 3) u9 9) u12 12),(R (R (R Z533 u3 3) u9 9) u12 12)⟩,⟨(R u32 Z1579 32),Z6923,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u101 Z2336 101),(R Z7535 u55 55),(R u101 Z2336 101),(R u101 Z2336 101)⟩,Z3395⟩,⟨⟨Z765,Z5063,Z765,Z765⟩,⟨Z1826,(R Z7036 u61 61),Z1826,Z1826⟩,⟨(R u112 Z2481 112),(R Z7702 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3649⟩,⟨⟨(R u118 Z1137 118),(R (R Z6433 u55 55) u83 83),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u101 Z2014 101),Z7160,(R u101 Z2014 101),(R u101 Z2014 101)⟩,Z2946,Z3866⟩⟩,⟨⟨⟨Z293,Z4310,Z293,Z293⟩,⟨(R u96 Z1444 96),(R Z6815 u83 83),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2223,(R Z7441 u89 89),Z2223,Z2223⟩,Z3249⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z4594,(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨(R u32 Z1629 32),(R Z6946 u83 83),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2364 48),(R Z7565 u61 61),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3460⟩,⟨⟨Z900,Z5536,Z900,Z900⟩,⟨Z1856,Z7079,Z1856,Z1856⟩,⟨Z2672,(R (R Z7731 u61 61) u89 89),Z2672,Z2672⟩,Z3703⟩,⟨⟨Z1201,Z6593,Z1201,Z1201⟩,⟨(R u48 Z2041 48),(R Z7309 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z2997 u114 114),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4130,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1255,Z6728,Z1255,Z1255⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7352 u61 61) u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R Z3051 u115 115)⟩,⟨⟨(R Z347 u67 67),Z4402,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6855 u61 61),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2247 48),(R Z7478 u61 61),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z665 u73 73),Z4682,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1725,(R Z6986 u89 89),Z1725,Z1725⟩,⟨(R u48 Z2409 48),(R Z7602 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3524⟩,⟨⟨Z1014,(R Z6088 u55 55),Z1014,Z1014⟩,⟨Z1937,(R Z7105 u83 83),Z1937,Z1937⟩,⟨Z2833,Z7776,Z2833,Z2833⟩,Z3763⟩⟩,⟨⟨⟨Z194,Z4198,Z194,Z194⟩,⟨Z1360,(R Z6768 u89 89),Z1360,Z1360⟩,⟨(R Z2159 u10 10),Z7386,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3135⟩,⟨⟨Z398,Z4470,Z398,Z398⟩,⟨(R u96 Z1556 96),(R Z6890 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2302,(R Z7515 u89 89),Z2302,Z2302⟩,Z3339⟩,⟨⟨(R Z721 u80 80),Z4770,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7016,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2460 48),(R (R Z7631 u61 61) u83 83),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3618⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),(R Z6349 u83 83),(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨(R u118 Z1969 118),(R Z7136 u61 61),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2878 118),(R (R Z7829 u55 55) u61 61),(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z3848⟩⟩,⟨⟨⟨Z262,Z4262,Z262,Z262⟩,⟨(R (R Z1408 u83 83) u89 89),Z6799,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2198,(R Z7410 u61 61),Z2198,Z2198⟩,(R Z3184 u54 54)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4534,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1599 96),(R Z6931 u61 61),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2340,Z7546,Z2340,Z2340⟩,Z3425⟩,⟨⟨(R Z772 u80 80),Z5070,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1840,Z7059,Z1840,Z1840⟩,⟨(R u113 Z2519 113),(R (R Z7714 u55 55) u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3658⟩,⟨⟨(R Z1142 u85 85),(R (R Z6520 u55 55) u89 89),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z2018 101),(R Z7168 u55 55),(R u101 Z2018 101),(R u101 Z2018 101)⟩,Z2965,Z3875⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4330,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 (R u76 Z1451 76) 96),(R Z6830 u89 89),(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨Z2227,Z7446,Z2227,Z2227⟩,Z3253⟩,⟨⟨Z621,Z4614,Z621,Z621⟩,⟨(R u32 Z1637 32),Z6952,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2378 112),(R (R Z7581 u83 83) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3465⟩,⟨⟨Z920,Z5660,Z920,Z920⟩,⟨Z1860,(R Z7084 u89 89),Z1860,Z1860⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7737 u55 55),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3708⟩,⟨⟨(R u32 Z1212 32),(R Z6660 u55 55),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2048 48),(R Z7319 u61 61),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3006,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4146,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1307,Z6734,Z1307,Z1307⟩,⟨(R Z2130 u97 97),Z7360,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3077⟩,⟨⟨Z353,Z4418,Z353,Z353⟩,⟨(R u32 Z1522 32),(R Z6870 u55 55),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),(R Z7488 u61 61),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3320⟩,⟨⟨Z671,Z4702,Z671,Z671⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z6991 u61 61) u89 89),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2429 112),(R (R Z7614 u55 55) u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3553⟩,⟨⟨Z1030,(R Z6153 u55 55),Z1030,Z1030⟩,⟨(R u101 Z1951 101),(R Z7121 u89 89),(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7781 u61 61),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4214,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1369,Z6777,Z1369,Z1369⟩,⟨Z2167,Z7395,Z2167,Z2167⟩,Z3143⟩,⟨⟨(R Z405 u80 80),Z4486,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u96 Z1560 96),Z6895,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u101 Z2326 101),(R Z7520 u89 89),(R u101 Z2326 101),(R u101 Z2326 101)⟩,Z3357⟩,⟨⟨Z746,Z4775,Z746,Z746⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7021 u61 61),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2469 48),(R Z7691 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3633⟩,⟨⟨(R u53 (R u21 Z1062 21) 53),(R Z6388 u55 55),(R u53 (R u21 Z1062 21) 53),(R u53 (R u21 Z1062 21) 53)⟩,⟨(R (R Z2001 u37 37) u55 55),Z7142,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨Z2891,(R Z7838 u55 55),Z2891,Z2891⟩,Z3855⟩⟩,⟨⟨⟨Z272,Z4278,Z272,Z272⟩,⟨Z1413,Z6804,Z1413,Z1413⟩,⟨Z2205,(R Z7416 u83 83),Z2205,Z2205⟩,(R u118 Z3193 118)⟩,⟨⟨Z557,Z4554,Z557,Z557⟩,⟨(R u96 Z1603 96),Z6936,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),(R Z7553 u55 55),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3445⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5176,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1846,(R Z7067 u61 61),Z1846,Z1846⟩,⟨Z2646,(R (R Z7719 u55 55) u89 89),Z2646,Z2646⟩,Z3675⟩,⟨⟨(R u21 Z1160 21),Z6563,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2022,(R Z7172 u61 61),Z2022,Z2022⟩,Z2973,Z3879⟩⟩,⟨⟨⟨Z309,Z4346,Z309,Z309⟩,⟨(R u96 (R u76 Z1458 76) 96),(R Z6836 u89 89),(R u96 (R u76 Z1458 76) 96),(R u96 (R u76 Z1458 76) 96)⟩,⟨Z2231,Z7451,Z2231,Z2231⟩,Z3258⟩,⟨⟨Z633,Z4634,Z633,Z633⟩,⟨(R u96 Z1644 96),(R (R Z6960 u83 83) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),(R (R Z7586 u83 83) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3495⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z5692,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1866,Z7089,Z1866,Z1866⟩,⟨(R u118 Z2774 118),Z7748,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3721⟩,⟨⟨(R u32 Z1219 32),(R Z6696 u55 55),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),(R Z7325 u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z3023 u51 51) u57 57),Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u3 3) u12 12),Z4162,(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨Z1322,Z6739,Z1322,Z1322⟩,⟨(R (R Z2135 u73 73) u97 97),Z7367,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3086⟩,⟨⟨Z378,Z4434,Z378,Z378⟩,⟨(R u32 Z1532 32),(R (R Z6880 u55 55) u61 61),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 (R u76 Z2275 76) 112),(R Z7494 u83 83),(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,Z3325⟩,⟨⟨(R Z697 u10 10),Z4718,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1759 u97 97) u114 114),Z6999,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2433 112),(R (R Z7619 u55 55) u83 83),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3561⟩,⟨⟨(R Z1036 u83 83),(R Z6280 u55 55),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u118 (R u101 Z1956 101) 118),(R Z7126 u89 89),(R u118 (R u101 Z1956 101) 118),(R u118 (R u101 Z1956 101) 118)⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z7792 u55 55),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4230,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1374,Z6786,Z1374,Z1374⟩,⟨(R u74 Z2172 74),(R Z7400 u89 89),(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R Z3155 u117 117)⟩,⟨⟨(R u74 Z504 74),Z4502,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1574 32),(R Z6900 u61 61),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u101 Z2332 101),Z7529,(R u101 Z2332 101),(R u101 Z2332 101)⟩,Z3385⟩,⟨⟨Z761,Z4782,Z761,Z761⟩,⟨Z1820,(R Z7032 u55 55),Z1820,Z1820⟩,⟨(R u112 Z2474 112),(R (R Z7696 u61 61) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3642⟩,⟨⟨(R u21 Z1100 21),(R Z6413 u83 83),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z2007 101),Z7155,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R u113 Z2930 113),(R Z7849 u55 55),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3860⟩⟩,⟨⟨⟨Z282,Z4294,Z282,Z282⟩,⟨(R u32 Z1424 32),(R Z6809 u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2214,(R Z7421 u83 83),Z2214,Z2214⟩,(R (R Z3233 u55 55) u61 61)⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z4574,(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨(R u96 Z1607 96),(R Z6942 u55 55),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),(R Z7561 u55 55),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3452⟩,⟨⟨Z883,Z5215,Z883,Z883⟩,⟨Z1851,Z7072,Z1851,Z1851⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7727 u55 55) u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3684⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z6575,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2032 48),(R Z7303 u55 55),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2991,Z3883⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4370,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u21 Z1477 21),Z6841,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2236,Z7459,Z2236,Z2236⟩,Z3262⟩,⟨⟨(R Z643 u9 9),Z4650,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1649 96),(R Z6965 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2401,(R Z7591 u83 83),Z2401,Z2401⟩,Z3501⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5973,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u101 Z1901 101),(R Z7094 u61 61),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z7755 u55 55),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3737⟩,⟨⟨(R u96 Z1235 96),Z6717,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),(R Z7330 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3032,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z4046,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1244 96),Z6724,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,(R (R Z7349 u55 55) u89 89),Z2083,Z2083⟩,(R Z3047 u115 115)⟩,⟨⟨Z335,Z4390,Z335,Z335⟩,⟨(R (R Z1513 u85 85) u89 89),Z6850,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2241,(R Z7473 u61 61),Z2241,Z2241⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z653,Z4670,Z653,Z653⟩,⟨(R u96 (R Z1658 u80 80) 96),(R Z6982 u89 89),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R u48 Z2406 48),(R Z7598 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3510⟩,⟨⟨Z995,Z6039,Z995,Z995⟩,⟨(R (R u101 (R Z1922 u97 97) 101) u117 117),(R Z7101 u83 83),(R (R u101 (R Z1922 u97 97) 101) u117 117),(R (R u101 (R Z1922 u97 97) 101) u117 117)⟩,⟨Z2821,(R (R Z7765 u55 55) u61 61),Z2821,Z2821⟩,Z3760⟩⟩,⟨⟨⟨Z186,Z4186,Z186,Z186⟩,⟨(R u74 Z1352 74),(R Z6747 u61 61),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2142,(R Z7382 u61 61),Z2142,Z2142⟩,Z3104⟩,⟨⟨Z389,Z4458,Z389,Z389⟩,⟨(R u96 Z1547 96),Z6886,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 (R u76 Z2286 76) 112),(R (R Z7500 u61 61) u83 83),(R u112 (R u76 Z2286 76) 112),(R u112 (R u76 Z2286 76) 112)⟩,Z3333⟩,⟨⟨(R u74 Z714 74),Z4762,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1770,Z7006,Z1770,Z1770⟩,⟨Z2453,(R (R Z7628 u55 55) u83 83),Z2453,Z2453⟩,Z3614⟩,⟨⟨(R u21 Z1044 21),(R Z6299 u83 83),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u118 Z1962 118),(R Z7133 u55 55),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2870 118),(R Z7819 u55 55),(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z3842⟩⟩,⟨⟨⟨Z247,Z4250,Z247,Z247⟩,⟨Z1396,(R Z6795 u89 89),Z1396,Z1396⟩,⟨Z2183,(R Z7407 u55 55),Z2183,Z2183⟩,(R (R Z3180 u54 54) u61 61)⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u12 12),Z4522,(R (R (R Z534 u3 3) u9 9) u12 12),(R (R (R Z534 u3 3) u9 9) u12 12)⟩,⟨(R u32 Z1580 32),Z6925,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2337,Z7536,Z2337,Z2337⟩,Z3397⟩,⟨⟨Z766,Z5065,Z766,Z766⟩,⟨Z1828,Z7054,Z1828,Z1828⟩,⟨(R u112 Z2482 112),(R Z7703 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3651⟩,⟨⟨(R u118 Z1139 118),(R (R Z6436 u55 55) u83 83),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u101 Z2015 101),Z7161,(R u101 Z2015 101),(R u101 Z2015 101)⟩,Z2958,Z3868⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4314,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 (R u76 Z1445 76) 96),(R Z6816 u83 83),(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨Z2224,(R Z7442 u89 89),Z2224,Z2224⟩,Z3250⟩,⟨⟨(R u76 (R u74 Z607 74) 76),Z4598,(R u76 (R u74 Z607 74) 76),(R u76 (R u74 Z607 74) 76)⟩,⟨(R u32 Z1630 32),(R Z6948 u89 89),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2375 112),(R Z7566 u61 61),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3462⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5541,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1857,Z7080,Z1857,Z1857⟩,⟨Z2673,(R (R Z7732 u61 61) u89 89),Z2673,Z2673⟩,Z3704⟩,⟨⟨(R u32 Z1206 32),Z6595,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2044 48),Z7314,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z2998 u114 114),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4134,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6729,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7353,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3052⟩,⟨⟨(R Z348 u67 67),Z4406,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1519,Z6863,Z1519,Z1519⟩,⟨(R u48 Z2248 48),(R Z7484 u55 55),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3317⟩,⟨⟨(R Z666 u73 73),Z4686,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1727,(R (R Z6988 u55 55) u89 89),Z1727,Z1727⟩,⟨(R u48 Z2410 48),(R Z7603 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3528⟩,⟨⟨Z1015,Z6113,Z1015,Z1015⟩,⟨Z1942,(R (R Z7106 u61 61) u83 83),Z1942,Z1942⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7778 u55 55),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4202,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1362,Z6772,Z1362,Z1362⟩,⟨(R Z2162 u10 10),(R Z7387 u61 61),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3137⟩,⟨⟨(R Z401 u80 80),Z4474,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u96 Z1557 96),Z6891,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2308,(R Z7516 u89 89),Z2308,Z2308⟩,Z3341⟩,⟨⟨Z724,Z4771,Z724,Z724⟩,⟨Z1796,(R Z7018 u55 55),Z1796,Z1796⟩,⟨(R u48 Z2461 48),(R (R Z7632 u61 61) u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3619⟩,⟨⟨(R u53 (R u21 Z1052 21) 53),(R Z6357 u89 89),(R u53 (R u21 Z1052 21) 53),(R u53 (R u21 Z1052 21) 53)⟩,⟨Z1977,Z7138,Z1977,Z1977⟩,⟨(R u118 Z2879 118),(R Z7831 u61 61),(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3849⟩⟩,⟨⟨⟨Z263,Z4266,Z263,Z263⟩,⟨(R (R Z1410 u83 83) u89 89),Z6800,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2200,(R (R Z7412 u83 83) u89 89),Z2200,Z2200⟩,(R u118 Z3189 118)⟩,⟨⟨(R u76 Z544 76),Z4538,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u96 Z1600 96),Z6932,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u101 Z2341 101),(R Z7548 u55 55),(R u101 Z2341 101),(R u101 Z2341 101)⟩,Z3427⟩,⟨⟨(R Z773 u80 80),Z5072,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1843,Z7061,Z1843,Z1843⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R Z7715 u89 89),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117)⟩,Z3660⟩,⟨⟨Z1148,(R Z6525 u89 89),Z1148,Z1148⟩,⟨(R u101 Z2019 101),(R (R Z7169 u55 55) u61 61),(R u101 Z2019 101),(R u101 Z2019 101)⟩,(R (R Z2967 u50 50) u57 57),Z3876⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4334,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1452 96),(R Z6832 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2228,Z7447,Z2228,Z2228⟩,Z3254⟩,⟨⟨Z622,Z4618,Z622,Z622⟩,⟨(R u32 Z1639 32),(R Z6955 u55 55),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2385 112),(R (R Z7582 u83 83) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3467⟩,⟨⟨(R Z931 u114 114),Z5662,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1863,Z7085,Z1863,Z1863⟩,⟨(R (R Z2677 u114 114) u115 115),Z7738,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3710⟩,⟨⟨(R u32 Z1215 32),Z6665,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),(R (R Z7321 u83 83) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3009,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4150,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1309,(R Z6735 u83 83),Z1309,Z1309⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7361 u61 61),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3078⟩,⟨⟨Z354,Z4422,Z354,Z354⟩,⟨(R u32 Z1523 32),Z6872,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2269 112),(R (R Z7490 u83 83) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3321⟩,⟨⟨(R Z693 u10 10),Z4706,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6992,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2430 112),(R Z7615 u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3555⟩,⟨⟨Z1031,(R Z6155 u55 55),Z1031,Z1031⟩,⟨(R u118 (R u101 Z1953 101) 118),(R Z7122 u89 89),(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨Z2840,(R Z7783 u55 55),Z2840,Z2840⟩,Z3823⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4218,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1371,Z6779,Z1371,Z1371⟩,⟨(R u74 Z2169 74),(R Z7396 u61 61),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3147⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z4490,(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨(R u96 Z1561 96),(R Z6897 u55 55),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2327,(R (R Z7521 u61 61) u89 89),Z2327,Z2327⟩,Z3372⟩,⟨⟨Z747,Z4777,Z747,Z747⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7023 u55 55),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2471 48),(R (R Z7693 u55 55) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3637⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z6393,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R Z2002 u55 55),Z7143,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u113 Z2921 113),(R (R Z7839 u55 55) u61 61),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3856⟩⟩,⟨⟨⟨Z275,Z4282,Z275,Z275⟩,⟨(R u32 Z1414 32),(R Z6805 u61 61),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2206,(R Z7417 u83 83),Z2206,Z2206⟩,(R u118 Z3201 118)⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4558,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1604 96),Z6937,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2350 48),Z7554,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3446⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5195,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1847,Z7068,Z1847,Z1847⟩,⟨Z2647,(R Z7720 u89 89),Z2647,Z2647⟩,Z3677⟩,⟨⟨(R Z1173 u55 55),(R Z6565 u61 61),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2023,(R Z7294 u83 83),Z2023,Z2023⟩,Z2984,Z3880⟩⟩,⟨⟨⟨Z310,Z4354,Z310,Z310⟩,⟨Z1466,(R Z6837 u89 89),Z1466,Z1466⟩,⟨Z2232,(R Z7452 u61 61),Z2232,Z2232⟩,Z3259⟩,⟨⟨Z634,Z4638,Z634,Z634⟩,⟨(R u96 Z1645 96),(R Z6961 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),(R (R (R Z7587 u61 61) u83 83) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3496⟩,⟨⟨Z941,Z5695,Z941,Z941⟩,⟨Z1869,(R Z7091 u55 55),Z1869,Z1869⟩,⟨(R u118 Z2775 118),(R Z7750 u55 55),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3722⟩,⟨⟨(R u32 Z1221 32),(R (R Z6700 u55 55) u61 61),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),(R Z7326 u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3026,Z4014⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u3 3) u12 12),Z4166,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R Z1330 u10 10),Z6741,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2136,Z7368,Z2136,Z2136⟩,Z3092⟩,⟨⟨Z379,Z4438,Z379,Z379⟩,⟨(R u32 Z1533 32),Z6881,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2279 112),(R Z7495 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3326⟩,⟨⟨(R u74 Z702 74),Z4722,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z7000 u61 61),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2434 112),(R Z7620 u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3564⟩,⟨⟨(R Z1037 u83 83),Z6285,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u101 Z1957 101),(R (R Z7127 u61 61) u89 89),(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R Z2865 u55 55),(R (R Z7793 u55 55) u61 61),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3829⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4234,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1375,(R Z6789 u55 55),Z1375,Z1375⟩,⟨(R u74 Z2177 74),Z7401,(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R Z3156 u117 117)⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4506,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1575 32),Z6917,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2333,(R Z7530 u61 61),Z2333,Z2333⟩,Z3386⟩,⟨⟨Z762,Z5057,Z762,Z762⟩,⟨Z1821,(R (R Z7033 u55 55) u61 61),Z1821,Z1821⟩,⟨(R u112 Z2477 112),(R Z7698 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3644⟩,⟨⟨(R u21 Z1101 21),(R Z6421 u83 83),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2009,Z7156,Z2009,Z2009⟩,⟨(R u113 Z2933 113),(R (R Z7850 u55 55) u61 61),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3861⟩⟩,⟨⟨⟨Z287,Z4298,Z287,Z287⟩,⟨(R u32 Z1426 32),(R Z6811 u83 83),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2215,(R (R Z7422 u61 61) u83 83),Z2215,Z2215⟩,(R (R Z3235 u55 55) u61 61)⟩,⟨⟨(R u76 Z600 76),Z4578,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u96 Z1608 96),Z6943,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),(R Z7562 u55 55),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3454⟩,⟨⟨Z894,Z5223,Z894,Z894⟩,⟨Z1852,Z7073,Z1852,Z1852⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7728 u55 55) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3697⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z6585 u55 55),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2035 48),Z7305,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z2993 u114 114),Z3884⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4374,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u21 Z1483 21),Z6842,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2237,(R Z7460 u61 61),Z2237,Z2237⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z644 u9 9),Z4654,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1651 96),(R (R Z6967 u55 55) u83 83),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2402 48),(R (R Z7593 u55 55) u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3503⟩,⟨⟨Z989,(R Z5977 u83 83),Z989,Z989⟩,⟨(R u101 Z1906 101),(R (R Z7096 u83 83) u89 89),(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z7757,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3741⟩,⟨⟨(R u96 Z1236 96),(R Z6718 u83 83),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),(R (R Z7331 u61 61) u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3035,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4122,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1245 96),Z6725,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2084,(R Z7350 u89 89),Z2084,Z2084⟩,(R Z3049 u115 115)⟩,⟨⟨Z336,Z4394,Z336,Z336⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6852 u55 55),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2242,Z7476,Z2242,Z2242⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z654,Z4674,Z654,Z654⟩,⟨Z1712,(R Z6983 u89 89),Z1712,Z1712⟩,⟨(R u48 Z2407 48),(R Z7599 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3515⟩,⟨⟨Z999,(R Z6059 u89 89),Z999,Z999⟩,⟨(R (R u101 (R Z1923 u97 97) 101) u117 117),(R (R Z7103 u55 55) u83 83),(R (R u101 (R Z1923 u97 97) 101) u117 117),(R (R u101 (R Z1923 u97 97) 101) u117 117)⟩,⟨Z2822,(R Z7767 u61 61),Z2822,Z2822⟩,Z3761⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4190,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u74 Z1353 74),Z6765,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2144,(R Z7384 u55 55),Z2144,Z2144⟩,Z3132⟩,⟨⟨Z391,Z4462,Z391,Z391⟩,⟨(R u96 Z1548 96),Z6887,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 (R u76 Z2287 76) 112),(R Z7512 u89 89),(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,Z3335⟩,⟨⟨(R u74 Z715 74),Z4768,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7007,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2456 48),(R (R (R Z7629 u55 55) u61 61) u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3615⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),(R Z6305 u89 89),(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨(R u118 Z1966 118),Z7134,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2872,Z7821,Z2872,Z2872⟩,Z3843⟩⟩,⟨⟨⟨Z257,Z4254,Z257,Z257⟩,⟨Z1405,Z6796,Z1405,Z1405⟩,⟨Z2189,Z7408,Z2189,Z2189⟩,(R Z3181 u61 61)⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u12 12),Z4526,(R (R (R Z536 u3 3) u9 9) u12 12),(R (R (R Z536 u3 3) u9 9) u12 12)⟩,⟨(R u32 Z1581 32),(R Z6928 u55 55),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u101 Z2338 101),Z7537,(R u101 Z2338 101),(R u101 Z2338 101)⟩,Z3399⟩,⟨⟨Z768,Z5067,Z768,Z768⟩,⟨Z1831,(R Z7055 u83 83),Z1831,Z1831⟩,⟨(R u112 Z2484 112),(R (R Z7704 u61 61) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3654⟩,⟨⟨(R u118 Z1140 118),(R (R Z6517 u55 55) u89 89),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u101 Z2016 101),(R Z7162 u61 61),(R u101 Z2016 101),(R u101 Z2016 101)⟩,Z2959,Z3873⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4322,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1446 96),(R (R Z6817 u61 61) u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2225,(R (R Z7443 u61 61) u89 89),Z2225,Z2225⟩,Z3251⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4606,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u32 Z1633 32),Z6949,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2376 112),(R (R Z7578 u83 83) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3463⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5611,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1858,(R Z7081 u61 61),Z1858,Z1858⟩,⟨Z2674,Z7734,Z2674,Z2674⟩,Z3706⟩,⟨⟨(R u32 Z1209 32),(R Z6597 u61 61),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),(R Z7316 u55 55),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2999,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4138,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6730 u61 61),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7355,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3054⟩,⟨⟨(R Z349 u67 67),Z4410,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1520 32),Z6867,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2253 48),(R (R Z7485 u55 55) u61 61),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3318⟩,⟨⟨(R Z669 u73 73),Z4690,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1730,(R Z6989 u89 89),Z1730,Z1730⟩,⟨(R u48 Z2411 48),(R (R Z7604 u61 61) u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3533⟩,⟨⟨Z1028,Z6129,Z1028,Z1028⟩,⟨(R (R Z1948 u37 37) u54 54),(R Z7118 u89 89),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R (R Z2835 u115 115) u117 117),Z7779,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4206,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1363,Z6773,Z1363,Z1363⟩,⟨Z2164,(R Z7393 u55 55),Z2164,Z2164⟩,Z3138⟩,⟨⟨(R Z403 u80 80),Z4478,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u96 Z1558 96),Z6892,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2318 u61 61),(R (R Z7518 u55 55) u89 89),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3351⟩,⟨⟨Z735,Z4773,Z735,Z735⟩,⟨(R (R Z1812 u97 97) u115 115),Z7019,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2464 48),(R Z7688 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3620⟩,⟨⟨(R u53 (R u21 Z1057 21) 53),Z6361,(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨Z1984,Z7139,Z1984,Z1984⟩,⟨(R u118 Z2882 118),(R Z7832 u61 61),(R u118 Z2882 118),(R u118 Z2882 118)⟩,Z3852⟩⟩,⟨⟨⟨Z267,Z4270,Z267,Z267⟩,⟨(R Z1411 u83 83),(R Z6802 u55 55),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2203,(R Z7413 u83 83),Z2203,Z2203⟩,Z3191⟩,⟨⟨(R u76 Z545 76),Z4542,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u96 Z1601 96),(R Z6933 u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2344,Z7550,Z2344,Z2344⟩,Z3428⟩,⟨⟨(R Z774 u80 80),Z5158,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1844,(R Z7064 u55 55),Z1844,Z1844⟩,⟨Z2628,(R Z7716 u89 89),Z2628,Z2628⟩,Z3672⟩,⟨⟨(R u21 Z1149 21),(R Z6556 u55 55),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2020,Z7170,Z2020,Z2020⟩,(R (R Z2970 u50 50) u57 57),Z3877⟩⟩,⟨⟨⟨Z300,Z4338,Z300,Z300⟩,⟨(R u96 (R u76 Z1456 76) 96),(R Z6833 u89 89),(R u96 (R u76 Z1456 76) 96),(R u96 (R u76 Z1456 76) 96)⟩,⟨Z2229,(R Z7449 u55 55),Z2229,Z2229⟩,Z3255⟩,⟨⟨Z628,Z4622,Z628,Z628⟩,⟨(R u32 Z1642 32),Z6957,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),(R (R (R Z7584 u55 55) u83 83) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3488⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z5663,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1864,Z7086,Z1864,Z1864⟩,⟨(R (R Z2678 u114 114) u115 115),Z7739,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3716⟩,⟨⟨(R u32 Z1216 32),Z6667,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),(R Z7322 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3018,Z4002⟩⟩⟩,⟨⟨⟨⟨Z141,Z4154,Z141,Z141⟩,⟨Z1312,(R Z6737 u89 89),Z1312,Z1312⟩,⟨(R (R Z2133 u73 73) u97 97),Z7363,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3080⟩,⟨⟨Z374,Z4426,Z374,Z374⟩,⟨(R u32 Z1530 32),(R Z6873 u61 61),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2273 112),(R Z7491 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3323⟩,⟨⟨(R Z694 u10 10),Z4710,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6994,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R Z7616 u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3559⟩,⟨⟨Z1034,Z6237,Z1034,Z1034⟩,⟨(R u101 Z1954 101),(R (R Z7124 u55 55) u89 89),(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R (R Z2861 u54 54) u55 55),Z7785,(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩,Z3826⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4222,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1372,(R Z6780 u83 83),Z1372,Z1372⟩,⟨Z2170,(R Z7397 u61 61),Z2170,Z2170⟩,(R Z3152 u117 117)⟩,⟨⟨(R u76 (R u74 Z498 74) 76),Z4494,(R u76 (R u74 Z498 74) 76),(R u76 (R u74 Z498 74) 76)⟩,⟨Z1572,Z6898,Z1572,Z1572⟩,⟨(R u101 Z2329 101),Z7524,(R u101 Z2329 101),(R u101 Z2329 101)⟩,Z3375⟩,⟨⟨Z748,Z4779,Z748,Z748⟩,⟨Z1818,Z7025,Z1818,Z1818⟩,⟨(R u112 Z2472 112),(R Z7694 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3639⟩,⟨⟨Z1095,(R Z6409 u83 83),Z1095,Z1095⟩,⟨(R u101 Z2004 101),(R Z7144 u61 61),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R u113 Z2924 113),(R Z7841 u61 61),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3857⟩⟩,⟨⟨⟨Z276,Z4286,Z276,Z276⟩,⟨(R u32 Z1418 32),(R (R Z6807 u83 83) u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2209,(R (R Z7419 u55 55) u83 83),Z2209,Z2209⟩,Z3207⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4562,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u96 Z1605 96),Z6939,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2351 48),Z7555,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3447⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5212,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1848,(R Z7069 u83 83),Z1848,Z1848⟩,⟨Z2648,(R Z7721 u89 89),Z2648,Z2648⟩,Z3680⟩,⟨⟨Z1184,(R Z6567 u61 61),Z1184,Z1184⟩,⟨Z2028,(R Z7296 u89 89),Z2028,Z2028⟩,Z2985,Z3881⟩⟩,⟨⟨⟨Z320,Z4358,Z320,Z320⟩,⟨(R u21 Z1471 21),(R (R Z6838 u61 61) u89 89),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2233,Z7454,Z2233,Z2233⟩,Z3260⟩,⟨⟨Z638,Z4642,Z638,Z638⟩,⟨(R u96 Z1647 96),(R Z6962 u83 83),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2390 112),(R Z7588 u83 83),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3498⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5696,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1870,Z7092,Z1870,Z1870⟩,⟨(R u118 Z2776 118),Z7752,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3733⟩,⟨⟨(R u96 Z1229 96),Z6713,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),(R (R Z7328 u55 55) u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3029,Z4018⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z4170,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z1333 u10 10),Z6742,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2138,(R Z7369 u61 61),Z2138,Z2138⟩,Z3100⟩,⟨⟨Z380,Z4442,Z380,Z380⟩,⟨(R u32 Z1534 32),(R Z6882 u61 61),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2280 112),(R (R Z7497 u55 55) u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3327⟩,⟨⟨(R u74 Z703 74),Z4726,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z7002,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2435 112),(R Z7621 u83 83),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3566⟩,⟨⟨(R Z1038 u83 83),Z6287,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨(R u118 (R u101 Z1958 101) 118),Z7128,(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨(R Z2866 u54 54),Z7794,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4238,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1376,Z6791,Z1376,Z1376⟩,⟨(R u74 Z2178 74),Z7402,(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R Z3157 u117 117)⟩,⟨⟨Z512,Z4510,Z512,Z512⟩,⟨(R u32 Z1576 32),(R Z6919 u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2334,Z7532,Z2334,Z2334⟩,Z3388⟩,⟨⟨Z763,Z5058,Z763,Z763⟩,⟨Z1822,Z7034,Z1822,Z1822⟩,⟨(R u112 Z2478 112),(R Z7699 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3645⟩,⟨⟨(R Z1121 u54 54),(R Z6423 u83 83),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2010,(R Z7157 u61 61),Z2010,Z2010⟩,⟨(R u113 Z2936 113),(R (R Z7851 u55 55) u61 61),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3862⟩⟩,⟨⟨⟨Z288,Z4302,Z288,Z288⟩,⟨(R u32 Z1431 32),(R Z6812 u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2217,(R Z7435 u89 89),Z2217,Z2217⟩,(R Z3236 u55 55)⟩,⟨⟨(R u76 Z601 76),Z4582,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1624,Z6944,Z1624,Z1624⟩,⟨(R u48 Z2362 48),(R (R Z7563 u55 55) u61 61),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3455⟩,⟨⟨Z895,Z5247,Z895,Z895⟩,⟨Z1853,Z7075,Z1853,Z1853⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7729 u55 55) u61 61) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3699⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z6587 u55 55),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2038 48),(R Z7306 u61 61),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z2994 u114 114),Z3885⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4378,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1489 u61 61),Z6846,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2238,Z7468,Z2238,Z2238⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z647,Z4658,Z647,Z647⟩,⟨(R u96 Z1652 96),(R Z6968 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2403 48),(R Z7594 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3505⟩,⟨⟨Z990,Z6005,Z990,Z990⟩,⟨(R u101 Z1912 101),(R Z7097 u83 83),(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z7758 u61 61),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z3756⟩,⟨⟨(R u96 Z1238 96),(R Z6720 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),(R Z7343 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3037,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z4126,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,⟨(R u96 Z1247 96),(R Z6727 u55 55),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7351 u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R Z3050 u115 115)⟩,⟨⟨Z346,Z4398,Z346,Z346⟩,⟨(R (R Z1517 u85 85) u89 89),Z6854,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2243 48),Z7477,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z660,Z4678,Z660,Z660⟩,⟨Z1723,(R Z6985 u89 89),Z1723,Z1723⟩,⟨(R u48 Z2408 48),(R (R Z7601 u55 55) u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3521⟩,⟨⟨Z1005,Z6061,Z1005,Z1005⟩,⟨Z1924,(R Z7104 u83 83),Z1924,Z1924⟩,⟨Z2823,(R Z7768 u61 61),Z2823,Z2823⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4194,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1355 u89 89),(R Z6766 u83 83),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2150,Z7385,Z2150,Z2150⟩,Z3134⟩,⟨⟨Z392,Z4466,Z392,Z392⟩,⟨(R u96 Z1549 96),(R Z6888 u83 83),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2295,(R Z7513 u89 89),Z2295,Z2295⟩,Z3337⟩,⟨⟨(R u74 Z716 74),Z4769,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7008 u61 61),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2458 48),(R Z7630 u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3617⟩,⟨⟨(R u21 Z1050 21),(R Z6307 u89 89),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u118 Z1967 118),Z7135,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2876,(R Z7828 u55 55),Z2876,Z2876⟩,Z3847⟩⟩,⟨⟨⟨Z261,Z4258,Z261,Z261⟩,⟨(R (R Z1407 u83 83) u89 89),Z6797,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2197,Z7409,Z2197,Z2197⟩,(R (R Z3182 u54 54) u61 61)⟩,⟨⟨(R (R Z537 u3 3) u12 12),Z4530,(R (R Z537 u3 3) u12 12),(R (R Z537 u3 3) u12 12)⟩,⟨(R u32 Z1582 32),Z6930,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u101 Z2339 101),(R Z7538 u61 61),(R u101 Z2339 101),(R u101 Z2339 101)⟩,Z3424⟩,⟨⟨(R Z771 u80 80),Z5069,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1834,(R Z7057 u89 89),Z1834,Z1834⟩,⟨(R u112 (R Z2487 u80 80) 112),(R Z7712 u89 89),(R u112 (R Z2487 u80 80) 112),(R u112 (R Z2487 u80 80) 112)⟩,Z3656⟩,⟨⟨(R u118 Z1141 118),(R (R Z6519 u55 55) u89 89),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u101 Z2017 101),(R Z7167 u55 55),(R u101 Z2017 101),(R u101 Z2017 101)⟩,Z2962,Z3874⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4326,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1450 96),(R Z6829 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2226,Z7444,Z2226,Z2226⟩,Z3252⟩,⟨⟨Z618,Z4610,Z618,Z618⟩,⟨(R u32 Z1634 32),Z6950,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2377 112),(R (R Z7579 u83 83) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3464⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5657,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1859,(R Z7082 u83 83),Z1859,Z1859⟩,⟨(R (R Z2675 u114 114) u115 115),Z7735,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3707⟩,⟨⟨(R u32 Z1210 32),(R Z6640 u55 55),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),Z7318,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3005,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4142,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6733,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2110,(R Z7358 u55 55),Z2110,Z2110⟩,Z3075⟩,⟨⟨(R Z352 u67 67),Z4414,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1521 32),(R Z6868 u61 61),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2254 48),(R Z7487 u61 61),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3319⟩,⟨⟨(R Z670 u73 73),Z4694,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6990 u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R Z7612 u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3536⟩,⟨⟨Z1029,Z6133,Z1029,Z1029⟩,⟨(R Z1950 u54 54),(R Z7119 u89 89),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2836 u115 115) u117 117),Z7780,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4210,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1368,(R Z6775 u55 55),Z1368,Z1368⟩,⟨(R u74 Z2166 74),(R (R Z7394 u55 55) u61 61),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3141⟩,⟨⟨(R Z404 u80 80),Z4482,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u96 Z1559 96),Z6894,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2319 u37 37) u61 61),(R Z7519 u89 89),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,Z3352⟩,⟨⟨Z738,Z4774,Z738,Z738⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z7020,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2467 48),(R Z7690 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3632⟩,⟨⟨(R u53 (R u21 Z1058 21) 53),Z6373,(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,⟨Z1995,(R Z7141 u55 55),Z1995,Z1995⟩,⟨Z2885,(R Z7837 u55 55),Z2885,Z2885⟩,Z3854⟩⟩,⟨⟨⟨Z268,Z4274,Z268,Z268⟩,⟨(R (R Z1412 u83 83) u89 89),Z6803,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2204,(R Z7414 u83 83),Z2204,Z2204⟩,(R u118 Z3192 118)⟩,⟨⟨(R u76 Z548 76),Z4550,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u96 Z1602 96),(R Z6935 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2348,(R Z7551 u61 61),Z2348,Z2348⟩,Z3430⟩,⟨⟨(R Z775 u80 80),Z5163,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1845,Z7066,Z1845,Z1845⟩,⟨Z2645,(R (R Z7717 u61 61) u89 89),Z2645,Z2645⟩,Z3674⟩,⟨⟨(R u21 Z1151 21),Z6561,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2021,(R Z7171 u61 61),Z2021,Z2021⟩,(R (R Z2971 u50 50) u57 57),Z3878⟩⟩,⟨⟨⟨Z308,Z4342,Z308,Z308⟩,⟨(R u96 Z1457 96),(R (R Z6835 u55 55) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2230,Z7450,Z2230,Z2230⟩,Z3256⟩,⟨⟨Z632,Z4626,Z632,Z632⟩,⟨(R u96 Z1643 96),(R Z6958 u61 61),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),(R (R Z7585 u83 83) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3489⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z5690,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1865,Z7088,Z1865,Z1865⟩,⟨(R Z2679 u115 115),(R Z7740 u61 61),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3719⟩,⟨⟨(R u32 Z1218 32),(R Z6692 u55 55),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),(R Z7323 u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z3020 u51 51) u57 57),Z4006⟩⟩⟩,⟨⟨⟨⟨Z160,Z4158,Z160,Z160⟩,⟨Z1316,Z6738,Z1316,Z1316⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7366 u55 55),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3081⟩,⟨⟨Z377,Z4430,Z377,Z377⟩,⟨(R u32 Z1531 32),(R Z6879 u55 55),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2274 112),(R Z7492 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3324⟩,⟨⟨Z695,Z4714,Z695,Z695⟩,⟨Z1749,(R Z6997 u55 55),Z1749,Z1749⟩,⟨(R u112 Z2432 112),(R (R Z7617 u61 61) u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3560⟩,⟨⟨Z1035,Z6253,Z1035,Z1035⟩,⟨(R u101 Z1955 101),(R Z7125 u89 89),(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨(R (R Z2862 u54 54) u55 55),(R Z7791 u55 55),(R (R Z2862 u54 54) u55 55),(R (R Z2862 u54 54) u55 55)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4226,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1373,Z6783,Z1373,Z1373⟩,⟨(R u74 Z2171 74),(R Z7398 u83 83),(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R Z3153 u117 117)⟩,⟨⟨(R u76 (R u74 Z501 74) 76),Z4498,(R u76 (R u74 Z501 74) 76),(R u76 (R u74 Z501 74) 76)⟩,⟨(R u32 Z1573 32),Z6899,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u101 Z2330 101),Z7525,(R u101 Z2330 101),(R u101 Z2330 101)⟩,Z3384⟩,⟨⟨Z749,Z4780,Z749,Z749⟩,⟨Z1819,(R Z7026 u61 61),Z1819,Z1819⟩,⟨(R u112 Z2473 112),(R Z7695 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3641⟩,⟨⟨(R u21 Z1096 21),(R Z6411 u83 83),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z2006 101),(R Z7154 u55 55),(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨(R u113 Z2927 113),(R Z7842 u61 61),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3858⟩⟩,⟨⟨⟨Z281,Z4290,Z281,Z281⟩,⟨(R u32 Z1420 32),(R Z6808 u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2212,(R Z7420 u83 83),Z2212,Z2212⟩,Z3211⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4566,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨(R u96 Z1606 96),Z6940,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2359 48),(R Z7556 u61 61),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3451⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5213,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1850,(R Z7071 u89 89),Z1850,Z1850⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7722 u61 61) u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3683⟩,⟨⟨Z1194,Z6573,Z1194,Z1194⟩,⟨Z2030,Z7298,Z2030,Z2030⟩,Z2988,Z3882⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4366,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1472,Z6839,Z1472,Z1472⟩,⟨Z2235,Z7458,Z2235,Z2235⟩,Z3261⟩,⟨⟨(R Z639 u9 9),Z4646,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1648 96),(R Z6964 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2399,(R Z7590 u83 83),Z2399,Z2399⟩,Z3500⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5800,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u101 Z1899 101),Z7093,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u118 Z2780 118),(R Z7753 u61 61),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3735⟩,⟨⟨(R u96 Z1232 96),Z6716,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),(R Z7329 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3031,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u76 Z184 76),Z4174,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u74 Z1347 74),(R Z6744 u55 55),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2139,(R Z7379 u55 55),Z2139,Z2139⟩,Z3101⟩,⟨⟨Z383,Z4446,Z383,Z383⟩,⟨(R u32 Z1535 32),(R Z6883 u61 61),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 (R u76 Z2281 76) 112),(R Z7498 u83 83),(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,Z3328⟩,⟨⟨(R u74 Z704 74),Z4730,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z7003,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2436 112),(R (R Z7622 u61 61) u83 83),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3591⟩,⟨⟨(R Z1039 u83 83),Z6293,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R u101 Z1959 101),Z7130,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R u118 Z2867 118),(R Z7795 u61 61),(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3831⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4242,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1377,(R Z6792 u61 61),Z1377,Z1377⟩,⟨(R u74 Z2180 74),Z7404,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3158⟩,⟨⟨Z531,Z4514,Z531,Z531⟩,⟨(R u32 Z1578 32),Z6922,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u101 Z2335 101),Z7533,(R u101 Z2335 101),(R u101 Z2335 101)⟩,Z3392⟩,⟨⟨Z764,Z5059,Z764,Z764⟩,⟨Z1824,(R Z7035 u61 61),Z1824,Z1824⟩,⟨(R u112 Z2479 112),(R (R Z7701 u55 55) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3647⟩,⟨⟨(R u118 Z1134 118),(R Z6425 u83 83),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2013,(R Z7159 u55 55),Z2013,Z2013⟩,⟨(R Z2942 u89 89),(R Z7852 u61 61),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3864⟩⟩,⟨⟨⟨Z289,Z4306,Z289,Z289⟩,⟨(R u96 Z1440 96),(R (R Z6814 u55 55) u83 83),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2219,(R (R Z7440 u55 55) u89 89),Z2219,Z2219⟩,Z3248⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4586,(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨(R u32 Z1627 32),(R Z6945 u61 61),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2363 48),Z7564,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3456⟩,⟨⟨Z897,Z5521,Z897,Z897⟩,⟨Z1854,(R Z7078 u55 55),Z1854,Z1854⟩,⟨Z2671,(R Z7730 u89 89),Z2671,Z2671⟩,Z3701⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z6588 u55 55),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2039 48),(R Z7307 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z2996 u114 114),Z3886⟩⟩,⟨⟨⟨Z330,Z4382,Z330,Z330⟩,⟨Z1502,(R Z6847 u61 61),Z1502,Z1502⟩,⟨Z2239,(R Z7470 u55 55),Z2239,Z2239⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z648,Z4662,Z648,Z648⟩,⟨(R u96 Z1654 96),(R Z6969 u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),(R Z7595 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3506⟩,⟨⟨Z992,Z6029,Z992,Z992⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),(R Z7098 u83 83),(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7763 u55 55),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3758⟩,⟨⟨(R u96 Z1241 96),Z6721,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),(R Z7344 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3044,Z4038⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29433 ok29433)
