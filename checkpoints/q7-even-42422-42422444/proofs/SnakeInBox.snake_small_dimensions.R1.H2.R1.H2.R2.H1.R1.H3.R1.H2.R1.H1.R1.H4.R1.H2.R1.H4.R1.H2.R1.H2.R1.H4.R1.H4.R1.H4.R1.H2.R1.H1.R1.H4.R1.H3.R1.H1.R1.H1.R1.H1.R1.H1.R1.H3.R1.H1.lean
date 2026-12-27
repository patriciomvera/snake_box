import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s30927 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 756694357259911184) (lf 2113540) (lf 2113540)) (node (lf 89464347826477860678582280) (lf 8043735265026314502172) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 50033081294923) (lf 90169483231246) (lf 50033081294923) (lf 50033081294923)) (lf 1080995317913600174)) (node (node (lf 25840603766799) (lf 954852741804097566) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583703057) (lf 1071934785297694734) (lf 7583703057) (lf 7583703057)) (node (lf 7583965263) (lf 9932996628) (lf 7583965263) (lf 7583965263)) (lf 1720445434923434078)) (node (node (lf 47832447049751) (lf 954870335466537012) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622837) (lf 6124994647185017716744) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 1071941381091901466) (lf 16711885015) (lf 16711885015)) (lf 3473695)) (node (node (lf 8117414157133615939732) (lf 1135026963804553306) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548449) (lf 6051198665889813790732) (lf 1548449) (lf 1548449)) (node (lf 17114587295) (lf 130855037943876) (lf 17114587295) (lf 17114587295)) (lf 3539285))) (node (node (node (lf 4630814725) (lf 734172511369134104) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160329) (lf 7527109338470707314718) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551661581) (lf 9530343438) (lf 59928551661581) (lf 59928551661581)) (lf 1153054011328954544)) (node (node (lf 927837191354318991) (lf 918826693899681832) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1482805) (lf 1318962) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 8781559987581718446100) (lf 14027399313) (lf 14027399313)) (lf 3219847)) (node (node (lf 13745439023113) (lf 1144014371850010678) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107771) (lf 7453223270889304653832) (lf 8389107771) (lf 8389107771)) (node (lf 12765570287955624935450) (lf 11006738468) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3359023)) (node (node (lf 105014032031895) (lf 8043492064049366286352) (lf 105014032031895) (lf 105014032031895)) (node (lf 117111747322053) (lf 8560027917512914272268) (lf 117111747322053) (lf 117111747322053)) (node (lf 1712289) (lf 909834881834975282) (lf 1712289) (lf 1712289)) (lf 3539297))) (node (node (node (lf 109961364504713) (lf 1134996726496591896) (lf 109961364504713) (lf 109961364504713)) (node (lf 103365905588364) (lf 9371927861033094037534) (lf 103365905588364) (lf 103365905588364)) (node (lf 1695823) (lf 8781541969884674048014) (lf 1695823) (lf 1695823)) (lf 139654621479094)) (node (node (lf 114910844559501) (lf 900827139401121836) (lf 114910844559501) (lf 114910844559501)) (node (lf 846777897163456660) (lf 1044946175029739594) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14832804037) (lf 8560036930209727168534) (lf 14832804037) (lf 14832804037)) (lf 3326217)) (node (node (lf 50031738724379) (lf 981894680869027912) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091037) (lf 127552476479496) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 909817291930681380) (lf 6241755165) (lf 6241755165)) (lf 3506497)) (node (node (lf 1319069) (lf 6420178592157042720796) (lf 1319069) (lf 1319069)) (node (lf 48933166964805) (lf 76973062111244) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789159081) (lf 130849266352178) (lf 132506789159081) (lf 132506789159081)) (lf 3441009))) (node (node (node (lf 9887797121271134789636) (lf 981874339434151964) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 131404458745999) (lf 9371927876426256826426) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439695047) (lf 738671706104954900) (lf 122609439695047) (lf 122609439695047)) (lf 16980336827)) (node (node (lf 10182981059645284720644) (lf 918829992434565166) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1515577) (lf 6124958618387998687240) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 882787995840184342) (lf 122609976533143) (lf 122609976533143)) (lf 3293463)) (node (node (lf 15944730714125) (lf 1080977171206242382) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325179) (lf 891787500258377736) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 1044926379995054118) (lf 8523604059) (lf 8523604059)) (lf 3162443)) (node (node (lf 30239724216359) (lf 6862999529118679597084) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107668906183) (lf 8781316789903305113614) (lf 128107668906183) (lf 128107668906183)) (node (lf 1639378441399271468) (lf 1071965570347974726) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 819744752043212816) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 9298140883638609985564) (lf 92919941079177) (lf 92919941079177)) (node (lf 181425459019851) (lf 8560027918612425900046) (lf 181425459019851) (lf 181425459019851)) (lf 62129856946281)) (node (node (lf 1216014782356914191) (lf 1080953531370700830) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 16174686383) (lf 10805755926) (lf 16174686383) (lf 16174686383)) (node (lf 5436448785) (lf 909808493555761172) (lf 5436448785) (lf 5436448785)) (lf 2089199)) (node (node (lf 1252047979033116695) (lf 1116991674574110772) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 9150418326558640242840) (lf 7453160220494521352200) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368537) (lf 8781559990880253329434) (lf 14564368537) (lf 14564368537)) (lf 3195173)) (node (node (lf 17044242358287) (lf 1144046257687216240) (lf 17044242358287) (lf 17044242358287)) (node (lf 9445588753034933305504) (lf 7231790286609372577804) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778273) (lf 130855172161606) (lf 778273) (lf 778273)) (lf 3490135))) (node (node (node (lf 40134925950981) (lf 783715955561054232) (lf 40134925950981) (lf 40134925950981)) (node (lf 8560118005452542083208) (lf 8855274911780210950174) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912724082829) (lf 909805195020877838) (lf 114912724082829) (lf 114912724082829)) (lf 16711852213)) (node (node (lf 82208726765350394861289480) (lf 954870334661230632) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 31339638464533) (lf 1318994) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 1071938082557493268) (lf 5839167571) (lf 5839167571)) (lf 3318163)) (node (node (lf 84122774184073) (lf 954865386523361338) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094009373) (lf 747672308289945608) (lf 4094009373) (lf 4094009373)) (node (lf 14967070875) (lf 909817289648783396) (lf 14967070875) (lf 14967070875)) (lf 3424565)) (node (node (lf 105014031999119) (lf 6862891440528599253016) (lf 105014031999119) (lf 105014031999119)) (node (lf 116561924366530) (lf 8781397853597086302220) (lf 116561924366530) (lf 116561924366530)) (node (lf 15705063586) (lf 1071964470836232242) (lf 15705063586) (lf 15705063586)) (lf 3342697))) (node (node (node (lf 10403029131) (lf 756694358065217564) (lf 10403029131) (lf 10403029131)) (node (lf 26941189316623) (lf 8043699242826365239336) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232104534031) (lf 8781559984283183562766) (lf 52232104534031) (lf 52232104534031)) (lf 1693423836756508760)) (node (node (lf 7674638256168252850316) (lf 954857689941966892) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 30239992635415) (lf 6051162634893771505672) (lf 30239992635415) (lf 30239992635415)) (node (lf 990910679573102740) (lf 10067001366) (lf 990910679573102740) (lf 990910679573102740)) (lf 3293455)) (node (node (lf 102815008792731) (lf 1144024267454660680) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341807) (lf 909801896485994504) (lf 4228341807) (lf 4228341807)) (node (lf 16980353243) (lf 1044925280752042020) (lf 16980353243) (lf 16980353243)) (lf 3195205)) (node (node (lf 1368227) (lf 7822131141761518780444) (lf 1368227) (lf 1368227)) (node (lf 57730333745223) (lf 8781532961585907662860) (lf 57730333745223) (lf 57730333745223)) (node (lf 131957033337000) (lf 891820483862380612) (lf 131957033337000) (lf 131957033337000)) (lf 3539313))) (node (node (node (lf 95118293049483) (lf 1134996726765027356) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176731410574) (lf 9298113888429124780108) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609439662223) (lf 8560027921910960783380) (lf 122609439662223) (lf 122609439662223)) (lf 139654889947322)) (node (node (lf 117108525703317) (lf 981880387217866798) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639543) (lf 639585919380340744) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 1044917583902031894) (lf 1777753) (lf 1777753)) (lf 3473689)) (node (node (lf 51129237069837) (lf 963886879429279828) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819226783) (lf 1044909887320637448) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 13153894450) (lf 6376054815) (lf 6376054815)) (lf 3342667)) (node (node (lf 100617059377319) (lf 7379535384781250838556) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455598217) (lf 675618012786769934) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856700463) (lf 1044946171204354122) (lf 62129856700463) (lf 62129856700463)) (lf 3506557)))) (node (node (node (node (lf 1409359877) (lf 927831143100301328) (lf 1409359877) (lf 1409359877)) (node (lf 101716168335497) (lf 6862963501421172195358) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634058124478159274122) (lf 8560036925811680657422) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507192074449)) (node (node (lf 113809185431691) (lf 774711505823563816) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879653521) (lf 88520753250326) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 1071938082557018132) (lf 14027448525) (lf 14027448525)) (lf 1056895)) (node (node (lf 118209782161559) (lf 918834390481076278) (lf 118209782161559) (lf 118209782161559)) (node (lf 1414164371881811994) (lf 7305604282303086018568) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 9150562459341049888920) (lf 7231871364596804927524) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3162407)) (node (node (lf 52228882915343) (lf 5829855753602429288464) (lf 52228882915343) (lf 52228882915343)) (node (lf 1613893) (lf 8781325796003048243212) (lf 1613893) (lf 1613893)) (node (lf 106390194915959185433296928) (lf 130855440597066) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3539291))) (node (node (node (lf 40134926082057) (lf 900809545872900120) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926672416805) (lf 8043681222930297585694) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724033677) (lf 1071934784022134798) (lf 114912724033677) (lf 114912724033677)) (lf 16644735156)) (node (node (lf 79724190736521) (lf 1116985077504344104) (lf 79724190736521) (lf 79724190736521)) (node (lf 11363464596172608667668) (lf 1319020) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1744981) (lf 90170020102166) (lf 1744981) (lf 1744981)) (lf 3449251)) (node (node (lf 6789122479188201341064) (lf 1080966176089964602) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685107373) (lf 747672310437429256) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 1071946878650040356) (lf 6241869909) (lf 6241869909)) (lf 3391803)) (node (node (lf 8191210140627843104910) (lf 7600770210677578252312) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179226167279687) (lf 111060070252556) (lf 179226167279687) (lf 179226167279687)) (node (lf 62129453998121) (lf 108858899480626) (lf 62129453998121) (lf 62129453998121)) (lf 3309933))) (node (node (node (lf 13624369291) (lf 819744752848519196) (lf 13624369291) (lf 13624369291)) (node (lf 61026049777679) (lf 7527172396562072010796) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465358) (lf 1071934784022609934) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2040041)) (node (node (lf 10403094675) (lf 1080958479508570156) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 7231754255613330292744) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 882787994900512790) (lf 47834326425623) (lf 47834326425623)) (lf 3457297)) (node (node (lf 120409073901723) (lf 981896879892283468) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228309023) (lf 1071931485487251464) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 108862791794726) (lf 14832803997) (lf 14832803997)) (lf 3162439)) (node (node (lf 1315075283132653572) (lf 9150296715071022415900) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 99135164195684672269221896) (lf 1044912086612508684) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943819) (lf 1044942872669470788) (lf 16040943819) (lf 16040943819)) (lf 3424633))) (node (node (node (lf 112711552868493) (lf 783715955963707422) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719401) (lf 747672307484598280) (lf 3288719401) (lf 3288719401)) (node (lf 8191291231262545068174) (lf 747678907507195924) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1711438235534458972)) (node (node (lf 954848893111279762) (lf 1144009973803499566) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3825541145) (lf 6124985639985762959368) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 738675006787321882) (lf 5973401625) (lf 5973401625)) (lf 3277083)) (node (node (lf 85837127663781805736230924) (lf 1144030864524427348) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1056831) (lf 6051171644292049518604) (lf 1056831) (lf 1056831)) (node (lf 14967070935) (lf 15570108466) (lf 14967070935) (lf 14967070935)) (lf 3408207)) (node (node (lf 1384489) (lf 8855274910680699322396) (lf 1384489) (lf 1384489)) (node (lf 128107132035209) (lf 8559964868217642598414) (lf 128107132035209) (lf 128107132035209)) (node (lf 1648386740299874350) (lf 1071967769371443274) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3408255)))) (node (node (node (node (lf 2483134469) (lf 1080953530431176720) (lf 2483134469) (lf 2483134469)) (node (lf 101716168319113) (lf 8043591150937750011934) (lf 101716168319113) (lf 101716168319113)) (node (lf 42336231399437) (lf 108861181181966) (lf 42336231399437) (lf 42336231399437)) (lf 1153054011731804368)) (node (node (lf 113811198828687) (lf 819747502097350696) (lf 113811198828687) (lf 113811198828687)) (node (lf 32439284441139) (lf 90165456699425) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432137) (lf 8781541973183208931348) (lf 14027432137) (lf 14027432137)) (lf 2105599)) (node (node (lf 963870386017198226) (lf 981884785264377910) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1548349) (lf 90169080578056) (lf 1548349) (lf 1548349)) (node (lf 52232909905947) (lf 108862657576996) (lf 52232909905947) (lf 52232909905947)) (lf 3326247)) (node (node (lf 86441664369572614550798358) (lf 6862891436130552741904) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 46734412128261) (lf 90169349013516) (lf 46734412128261) (lf 46734412128261)) (node (lf 1810649) (lf 15570141288) (lf 1810649) (lf 1810649)) (lf 3440993))) (node (node (node (lf 110511187435657) (lf 963859940656201752) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915460010125) (lf 8043744273325080887326) (lf 103915460010125) (lf 103915460010125)) (node (lf 936861435992506508) (lf 882783599538503694) (lf 936861435992506508) (lf 936861435992506508)) (lf 16711868599)) (node (node (lf 114908697059465) (lf 810742501865848876) (lf 114908697059465) (lf 114908697059465)) (node (lf 103915996881045) (lf 891820483057057825) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544200349672429617172) (lf 8781388851895389683734) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3383707)) (node (node (lf 7969822190145161560200) (lf 918844288233209928) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685058205) (lf 107761266884616) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 8781532974780047196196) (lf 6241820749) (lf 6241820749)) (lf 3375425)) (node (node (lf 270365) (lf 7600842268271616311320) (lf 270365) (lf 270365)) (node (lf 117661167575234) (lf 882782497342373900) (lf 117661167575234) (lf 117661167575234)) (node (lf 1621357445551554600) (lf 111057922768946) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3285391))) (node (node (node (lf 42333143965709) (lf 918823944650850332) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403519221903) (lf 8043735281518988918842) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300559) (lf 693635709831168020) (lf 114912858300559) (lf 114912858300559)) (lf 16711884985)) (node (node (lf 29139004497941) (lf 810743601377476654) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819292327) (lf 630578721870413832) (lf 12819292327) (lf 12819292327)) (node (lf 14564384967) (lf 1044917583901769750) (lf 14564384967) (lf 14564384967)) (lf 3293461)) (node (node (lf 8043618172539944263818) (lf 1144026466477916236) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8523341855) (lf 8560172030501967134728) (lf 8523341855) (lf 8523341855)) (node (lf 9298154428528259072156) (lf 1071947978161668134) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3342663)) (node (node (lf 94569275629730) (lf 6862963500321660567580) (lf 94569275629730) (lf 94569275629730)) (node (lf 128106595147973) (lf 666610813532012558) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722466349) (lf 8560199086184591867974) (lf 62129722466349) (lf 62129722466349)) (lf 3539321))) (node (node (node (lf 918828891648401546) (lf 878304192522305566) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288702993) (lf 666609719321985036) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092016033906830) (lf 107762072190996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 14020102025498287898684)) (node (node (lf 1237015) (lf 918833290969448500) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 666607517144612872) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 891797393312727066) (lf 5973286937) (lf 5973286937)) (lf 3490077)) (node (node (lf 103914386137229) (lf 1135024764781297750) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564849) (lf 7305550241306580729868) (lf 1564849) (lf 1564849)) (node (lf 17114587351) (lf 111063828348996) (lf 17114587351) (lf 17114587351)) (lf 3277139)) (node (node (lf 57727112241189) (lf 8043681221830785957916) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 7453178238191565750286) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507191861423) (lf 3539327))))) (node (node (node (node (node (lf 1204363) (lf 774708755769425936) (lf 1204363) (lf 1204363)) (node (lf 89464347826477860678565896) (lf 9298113862040845713436) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1486237360290627659) (lf 738668407570071566) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 1144046262788145326)) (node (node (lf 43432789811215) (lf 963859941058854942) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702701) (lf 909815645347594260) (lf 11879702701) (lf 11879702701)) (node (lf 5436465169) (lf 130851816718356) (lf 5436465169) (lf 5436465169)) (lf 1720445434923434046)) (node (node (lf 1252030385236410391) (lf 963869287243235380) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416524441) (lf 675614714251886600) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 8560172040397571784730) (lf 14564384921) (lf 14564384921)) (lf 3490079)) (node (node (lf 8117414157133615939724) (lf 1144034163059310682) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515697) (lf 6124985642184786214924) (lf 1515697) (lf 1515697)) (node (lf 9371950412022486253726) (lf 111063962566726) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3359063))) (node (node (node (lf 1122313) (lf 734173610880778264) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 7822257243650597011486) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100344237589254090412032012) (lf 130851414065166) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 679987)) (node (node (lf 927837191354310794) (lf 918841537642201128) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 31339638579237) (lf 1056818) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948497) (lf 1044916484390404116) (lf 16174948497) (lf 16174948497)) (lf 3227907)) (node (node (lf 84628054252200188107210772) (lf 900822190994817082) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094074925) (lf 738665111182671880) (lf 4094074925) (lf 4094074925)) (node (lf 14832853195) (lf 130852890460196) (lf 14832853195) (lf 14832853195)) (lf 3457327)) (node (node (lf 122606218076311) (lf 8043618164838932889616) (lf 122606218076311) (lf 122606218076311)) (node (lf 954875284611965122) (lf 738667311950757900) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 9445732885817342951584) (lf 107757643006002) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3178857))) (node (node (node (lf 109962438246537) (lf 1144003925751349272) (lf 109962438246537) (lf 109962438246537)) (node (lf 103365704188044) (lf 8043618178033072422952) (lf 103365704188044) (lf 103365704188044)) (node (lf 44535523139599) (lf 909805195557945358) (lf 44535523139599) (lf 44535523139599)) (lf 16644751542)) (node (node (lf 114910844559497) (lf 918828892922937388) (lf 114910844559497) (lf 114910844559497)) (node (lf 1499191) (lf 1071967769371164705) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 8781397859094644441110) (lf 121510330671253) (lf 121510330671253)) (lf 3178765)) (node (node (lf 50031738740763) (lf 1080973872671359048) (lf 50031738740763) (lf 50031738740763)) (node (lf 9298010295745849426076) (lf 130851011411976) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8389369885) (lf 8781559996377811468324) (lf 8389369885) (lf 8389369885)) (lf 3522881)) (node (node (lf 1319065) (lf 6641539521041959993372) (lf 1319065) (lf 1319065)) (node (lf 57729259987013) (lf 1071933684510507020) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835670185) (lf 127550597431346) (lf 136904835670185) (lf 136904835670185)) (lf 3457393))) (node (node (node (lf 86321394720907) (lf 981891931620196380) (lf 86321394720907) (lf 86321394720907)) (node (lf 855780697969049742) (lf 8855355999663247949896) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 113813078204559) (lf 7231862348601457147924) (lf 113813078204559) (lf 113813078204559)) (lf 17114554555)) (node (node (lf 99516071190675) (lf 927837191689322542) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655861) (lf 78074452492296) (lf 3825655861) (lf 3825655861)) (node (lf 14967038103) (lf 8560181045397803286550) (lf 14967038103) (lf 14967038103)) (lf 3375385)) (node (node (lf 33537051025429) (lf 1117005968225271886) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819292335) (lf 8781541966586139164680) (lf 12819292335) (lf 12819292335)) (node (lf 6376087583) (lf 91266713534502) (lf 6376087583) (lf 6376087583)) (lf 3195211)) (node (node (lf 161631296618535) (lf 8043591149838238384156) (lf 161631296618535) (lf 161631296618535)) (node (lf 119310502125705) (lf 6051207674188580175886) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 1044943972449714246) (lf 1957999) (lf 1957999)) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 837759150552727568) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 9371927859933582409756) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410416455883) (lf 8781388847497343172622) (lf 120410416455883) (lf 120410416455883)) (lf 111225898279995991998988336)) (node (node (lf 1216014783430656015) (lf 1116982328389730334) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 11879686313) (lf 88520753037334) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 81369363791892) (lf 7583965257) (lf 7583965257)) (lf 2089183)) (node (node (lf 118207768879251) (lf 1135006073083625524) (lf 118207768879251) (lf 118207768879251)) (node (lf 33539064487963) (lf 8559964864919107715080) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711885001) (lf 1044919782925287450) (lf 16711885001) (lf 16711885001)) (lf 3227941)) (node (node (lf 34636696870935) (lf 1135043456478969976) (lf 34636696870935) (lf 34636696870935)) (node (lf 1614019) (lf 666609716167868428) (lf 1614019) (lf 1614019)) (node (lf 761945) (lf 13556662346) (lf 761945) (lf 761945)) (lf 3359067))) (node (node (node (lf 22541666230281) (lf 810737553325326360) (lf 22541666230281) (lf 22541666230281)) (node (lf 8560118009301034123400) (lf 9150422816960100646942) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 121509793849541) (lf 78070828908558) (lf 121509793849541) (lf 121509793849541)) (lf 16980287669)) (node (node (lf 82209907429036952849072140) (lf 963862690173468712) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 33538661720085) (lf 1056850) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107603027) (lf 693636809342795798) (lf 6107603027) (lf 6107603027)) (lf 3326211)) (node (node (lf 119307280507029) (lf 963872585778118714) (lf 119307280507029) (lf 119307280507029)) (node (lf 8389107757) (lf 7231871349203642138632) (lf 8389107757) (lf 8389107757)) (node (lf 14698504347) (lf 90165456814116) (lf 14698504347) (lf 14698504347)) (lf 3359031)) (node (node (lf 122606218043535) (lf 8043483061248158040088) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630279) (lf 9395650572) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 909835981346619442) (lf 1908841) (lf 1908841)) (lf 3178861))) (node (node (node (lf 13624254603) (lf 774708756574732316) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060967) (lf 8043735271623384268840) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197556239) (lf 1044913185855520782) (lf 61028197556239) (lf 61028197556239)) (lf 1693423836756377656)) (node (node (lf 7674638256168252850312) (lf 954870334929666092) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 34638307581975) (lf 6124949611188743929864) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 127553416003606) (lf 1761367) (lf 1761367)) (lf 3375377)) (node (node (lf 120407194837147) (lf 927853684363739212) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341791) (lf 74772294025224) (lf 4228341791) (lf 4228341791)) (node (lf 14832853149) (lf 8781695104366632828964) (lf 14832853149) (lf 14832853149)) (lf 3227973)) (node (node (lf 1351717) (lf 7895918118056491204636) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 891789699281633292) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355079848104) (lf 891820485607211076) (lf 136355079848104) (lf 136355079848104)) (lf 3252619))) (node (node (node (lf 112710479093899) (lf 1144003926019784732) (lf 112710479093899) (lf 112710479093899)) (node (lf 1071961176664227982) (lf 88520216551438) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405532684431) (lf 8781388850795878055956) (lf 131405532684431) (lf 131405532684431)) (lf 138554170359994)) (node (node (lf 117110136316053) (lf 1080959579020197934) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639465) (lf 8559928836122088685576) (lf 3825639465) (lf 3825639465)) (node (lf 5973401685) (lf 1071939182068908054) (lf 5973401685) (lf 5973401685)) (lf 3490073)) (node (node (lf 85835946946058649289785356) (lf 1080980469741125716) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17114325167) (lf 1071931485487513608) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 13288128562) (lf 8523604047) (lf 8523604047)) (lf 3375437)) (node (node (lf 95668787273890) (lf 7527109337371195686940) (lf 95668787273890) (lf 95668787273890)) (node (lf 128107668906181) (lf 7305586271203111387150) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826438094895) (lf 111057922834506) (lf 69826438094895) (lf 69826438094895)) (lf 3539325)))) (node (node (node (node (lf 2483101701) (lf 954852740864573456) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160359) (lf 8043555122140730982430) (lf 128105521160359) (lf 128105521160359)) (node (lf 1679437) (lf 8781397854696597929998) (lf 1679437) (lf 1679437)) (lf 132507192074417)) (node (node (lf 96217938927759) (lf 783718705078321192) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686377) (lf 1071945232067444758) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 882786896328556564) (lf 14027448521) (lf 14027448521)) (lf 1056893)) (node (node (lf 118209782210711) (lf 927841589735833654) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107355) (lf 693629114908885000) (lf 12685107355) (lf 12685107355)) (node (lf 1794139) (lf 747687703600218148) (lf 1794139) (lf 1794139)) (lf 3211559)) (node (node (lf 52231030431771) (lf 6420151563962208682000) (lf 52231030431771) (lf 52231030431771)) (node (lf 46734412161093) (lf 6125012663782550487052) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827037) (lf 15570108498) (lf 1827037) (lf 1827037)) (lf 3318163))) (node (node (node (lf 9740205152083120300036) (lf 918823944382414872) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 59927477723173) (lf 8043699237328807100446) (lf 59927477723173) (lf 59927477723173)) (node (lf 121509793800333) (lf 7305793436785970806798) (lf 121509793800333) (lf 121509793800333)) (lf 16913170612)) (node (node (lf 97316511015053) (lf 1134999476013858856) (lf 97316511015053) (lf 97316511015053)) (node (lf 101716973625493) (lf 15973228654) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995625029) (lf 7305649325995941199894) (lf 51132995625029) (lf 51132995625029)) (lf 3482023)) (node (node (lf 7969714099905612644488) (lf 1116994973108994106) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12685107357) (lf 8560036922513145774088) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 7305793448880598712356) (lf 6241869901) (lf 6241869901)) (lf 3506491)) (node (node (lf 8191210140627843072142) (lf 8043492068447412797464) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 179226167328839) (lf 9395912716) (lf 179226167328839) (lf 179226167328839)) (node (lf 66527500509225) (lf 1071965570347876402) (lf 66527500509225) (lf 66527500509225)) (lf 3342701))) (node (node (node (lf 909811796654784651) (lf 837759151358033948) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 11142328850567662002190) (lf 8043618184630142189620) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 100949364644900102929432590) (lf 675621311321653268) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2040025)) (node (node (lf 10403111059) (lf 1116987276527599660) (lf 10403111059) (lf 10403111059)) (node (lf 12416639143) (lf 7305541231908302716936) (lf 12416639143) (lf 12416639143)) (node (lf 52232641372183) (lf 891795194289471510) (lf 52232641372183) (lf 52232641372183)) (lf 3490065)) (node (node (lf 6862900449933387776138) (lf 1080976071694614604) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341879) (lf 7305793433487435923464) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 11140743206) (lf 16980353229) (lf 16980353229)) (lf 3211591)) (node (node (lf 1315079681179164676) (lf 9297870667660967264284) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 99135754527527676485877768) (lf 8781695091172493295628) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925323) (lf 1071964470836346948) (lf 1925323) (lf 1925323)) (lf 3449251))) (node (node (node (lf 112711552966797) (lf 810737553727979550) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719377) (lf 891787501667663880) (lf 3288719377) (lf 3288719377)) (node (lf 8781587041621250719886) (lf 8560036929110215540756) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1711438235534458940)) (node (node (lf 954862087250813074) (lf 819754099167117364) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8120639529) (lf 81372987424776) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 10335174682) (lf 5973385289) (lf 5973385289)) (lf 3375389)) (node (node (lf 86322065875085) (lf 981902377450422358) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788214909369626001440) (lf 6124958620587021942796) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070927) (lf 884786) (lf 14967070927) (lf 14967070927)) (lf 3457359)) (node (node (lf 26940786663461) (lf 9150422815860589019164) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769540) (lf 8781325797102559870990) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507192090799) (lf 127550597431378) (lf 132507192090799) (lf 132507192090799)) (lf 3441023)))) (node (node (node (node (lf 4630618117) (lf 1116982327450206224) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160357) (lf 6863008537417445982238) (lf 128105521160357) (lf 128105521160357)) (node (lf 59929625469003) (lf 111060204470286) (lf 59929625469003) (lf 59929625469003)) (lf 1153054011731804336)) (node (node (lf 783713206245908618) (lf 837761900606865448) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3691421747) (lf 1044925280483049505) (lf 3691421747) (lf 3691421747)) (node (lf 16174948557) (lf 909808494092828692) (lf 16174948557) (lf 16174948557)) (lf 2105585)) (node (node (lf 963870386419859607) (lf 1080963977066709046) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094124085) (lf 738665109035188232) (lf 4094124085) (lf 4094124085)) (node (lf 52232909840411) (lf 111061680865316) (lf 52232909840411) (lf 52232909840411)) (lf 3424553)) (node (node (lf 86441664369572614550798350) (lf 8043483056850111528976) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1459208065542299652) (lf 7231862344203410636812) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1810641) (lf 130857453863016) (lf 1810641) (lf 1810641)) (lf 3473761))) (node (node (node (lf 110512261177481) (lf 981874339165716504) (lf 110512261177481) (lf 110512261177481)) (node (lf 846773498580074636) (lf 8855419026968287068190) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989769868) (lf 8781532962685419290638) (lf 990906280989769868) (lf 990906280989769868)) (lf 17114521783)) (node (node (lf 114910844559503) (lf 819749701120606252) (lf 114910844559503) (lf 114910844559503)) (node (lf 12685058213) (lf 891820487016497220) (lf 12685058213) (lf 12685058213)) (node (lf 14564368581) (lf 7305658333195195957270) (lf 14564368581) (lf 14564368581)) (lf 3178761)) (node (node (lf 1269787) (lf 927851485340483656) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 108860778528776) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 8560181053094384680996) (lf 8389369941) (lf 8389369941)) (lf 3408193)) (node (node (lf 270361) (lf 8043618169236979400728) (lf 270361) (lf 270361)) (node (lf 117661570228418) (lf 909804095509250060) (lf 117661570228418) (lf 117661570228418)) (node (lf 1621361843598065704) (lf 1071967769371164722) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3309935))) (node (node (node (lf 42334217707533) (lf 927831143905607708) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105872015) (lf 8855419042361449857082) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967751) (lf 693635711978651668) (lf 131405666967751) (lf 131405666967751)) (lf 17114833131)) (node (node (lf 46731190542357) (lf 819750800632234030) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292311) (lf 8781280757807751200776) (lf 12819292311) (lf 12819292311)) (node (lf 119311441649815) (lf 82470620250134) (lf 119311441649815) (lf 119311441649815)) (lf 3162391)) (node (node (lf 8043618171440365453450) (lf 954876381639639118) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325111) (lf 8781532959386884407304) (lf 12819325111) (lf 12819325111)) (node (lf 1826911) (lf 8560172046994641551398) (lf 1826911) (lf 1826911)) (lf 3424585)) (node (node (lf 98967322140834) (lf 8043555121041219354652) (lf 98967322140834) (lf 98967322140834)) (node (lf 110514274869385) (lf 7305577264003856629774) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792233005) (lf 909835983628353606) (lf 68726792233005) (lf 68726792233005)) (lf 3187075))) (node (node (node (lf 918828892453707914) (lf 900809546275553310) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7583703085) (lf 738668412871671822) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 111060607123476) (lf 1712209) (lf 1712209)) (lf 2072797)) (node (node (lf 30238650343447) (lf 918841538447507508) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639129) (lf 8559955857719852957704) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 909811792090644506) (lf 8120901657) (lf 8120901657)) (lf 3359007)) (node (node (lf 121506572181645) (lf 1144031964036055126) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564833) (lf 8559928838321111941132) (lf 1564833) (lf 1564833)) (node (lf 14967038111) (lf 13154009156) (lf 14967038111) (lf 14967038111)) (lf 3342675)) (node (node (lf 57727112241161) (lf 7822338307344378200092) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769480) (lf 8559982882616152113166) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140203773255855) (lf 734170311808974864))))) (node (node (node (node (node (lf 1335435) (lf 783715955024183312) (lf 1335435) (lf 1335435)) (node (lf 97318121824421) (lf 8855419025868775440412) (lf 97318121824421) (lf 97318121824421)) (node (lf 181424653697099) (lf 7453223274187839537166) (lf 181424653697099) (lf 181424653697099)) (lf 1144045712696787118)) (node (node (lf 43433863553039) (lf 981874339568369694) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702697) (lf 88520618819604) (lf 11879702697) (lf 11879702697)) (node (lf 5436448841) (lf 882786895388885012) (lf 5436448841) (lf 5436448841)) (lf 1720445434923302974)) (node (node (lf 1252047977422454807) (lf 981883685752750132) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16711622825) (lf 7231799291609604079624) (lf 16711622825) (lf 16711622825)) (node (lf 14564368585) (lf 8560181047596826542106) (lf 14564368585) (lf 14564368585)) (lf 3522847)) (node (node (lf 8117414157133615890572) (lf 1117024659922944112) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1515681) (lf 81373255860236) (lf 1515681) (lf 1515681)) (node (lf 778333) (lf 13288226886) (lf 778333) (lf 778333)) (lf 3408215))) (node (node (node (lf 13745036271621) (lf 756694357796782104) (lf 13745036271621) (lf 13745036271621)) (node (lf 8560118009301034123428) (lf 7896044219945569435678) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827939109294114897932) (lf 882783596854001678) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16980582613)) (node (node (lf 1187857) (lf 927833893154439208) (lf 1187857) (lf 1187857)) (node (lf 33538661834789) (lf 2105394) (lf 33538661834789) (lf 33538661834789)) (node (lf 8855378520966094717072) (lf 81371108884500) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3260675)) (node (node (lf 84628054252200188107210760) (lf 918836589504331834) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094074909) (lf 8560027915313891016712) (lf 4094074909) (lf 4094074909)) (node (lf 14832853147) (lf 882795691481907236) (lf 14832853147) (lf 14832853147)) (lf 3375413)) (node (node (lf 105014032031887) (lf 7822320286348798918672) (lf 105014032031887) (lf 105014032031887)) (node (lf 112163609419970) (lf 8560036924712169029644) (lf 112163609419970) (lf 112163609419970)) (node (lf 1925283) (lf 1044942872669356082) (lf 1925283) (lf 1925283)) (lf 3211625))) (node (node (node (lf 109962438312073) (lf 734173611149213724) (lf 109962438312073) (lf 109962438312073)) (node (lf 846773498580074636) (lf 7600959370658021179432) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028197556295) (lf 8560199055398266290190) (lf 61028197556295) (lf 61028197556295)) (lf 17047404726)) (node (node (lf 6493974569610265067656) (lf 918841537910636588) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 31339772698647) (lf 127554154201170) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832803989) (lf 10066739222) (lf 14832803989) (lf 14832803989)) (lf 3211535)) (node (node (lf 1270064574955225115) (lf 1117002669690388552) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1564735) (lf 882780298319118344) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 1044925280483426340) (lf 14832853205) (lf 14832853205)) (lf 3547567)) (node (node (lf 1319057) (lf 6862900449926877265948) (lf 1319057) (lf 1319057)) (node (lf 40136939708425) (lf 882782498282045452) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549880520) (lf 1071984262045827122) (lf 136355549880520) (lf 136355549880520)) (lf 3482023))) (node (node (node (lf 95117487743115) (lf 1080953531236483100) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176731410598) (lf 9298077857433082495048) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131406606491851) (lf 7453223277486374420500) (lf 131406606491851) (lf 131406606491851)) (lf 139654890078426)) (node (node (lf 117110136283283) (lf 954858789453594670) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825655849) (lf 639585917232857096) (lf 3825655849) (lf 3825655849)) (node (lf 14430036119) (lf 909809593604456470) (lf 14430036119) (lf 14430036119)) (lf 3408153)) (node (node (lf 51129237069845) (lf 1135020366734786638) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819292319) (lf 909801897023062024) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 1071947978161930278) (lf 6376054863) (lf 6376054863)) (lf 3244363)) (node (node (lf 161631833489447) (lf 6863008536317934354460) (lf 161631833489447) (lf 161631833489447)) (node (lf 128106595147913) (lf 6124994650483552600078) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826572574799) (lf 8781695123058330501190) (lf 69826572574799) (lf 69826572574799)) (lf 3441021)))) (node (node (node (node (lf 106663500726410) (lf 900809545336029200) (lf 106663500726410) (lf 106663500726410)) (node (lf 97318121824393) (lf 6862945487022662680606) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634004080183119200394) (lf 7305658328797149446158) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 111225898279995991730552880)) (node (node (lf 1216014783430770703) (lf 1134996726899245086) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11879686289) (lf 1044923634303172630) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 1044916484390141972) (lf 5436416017) (lf 5436416017)) (lf 2089151)) (node (node (lf 100615985504407) (lf 1144013272338382900) (lf 100615985504407) (lf 100615985504407)) (node (lf 1414164371881812018) (lf 8781325793804024987656) (lf 1414164371881812018) (lf 1414164371881812018)) (node (lf 14564270233) (lf 91270471270436) (lf 14564270233) (lf 14564270233)) (lf 3260709)) (node (node (lf 52228882915351) (lf 1144050655733727352) (lf 52228882915351) (lf 52228882915351)) (node (lf 1630403) (lf 8781316788803793485836) (lf 1630403) (lf 1630403)) (node (lf 1056857) (lf 127556905664586) (lf 1056857) (lf 1056857)) (lf 3391835))) (node (node (node (lf 40133852274697) (lf 819744752580083736) (lf 40133852274697) (lf 40133852274697)) (node (lf 8560118009301034107016) (lf 9297996769550045495326) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 112713566560397) (lf 1044913185855258638) (lf 112713566560397) (lf 112713566560397)) (lf 16913465556)) (node (node (lf 82209907429036952849072136) (lf 981877088682983464) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93089501971846011145191444) (lf 2105426) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6107619411) (lf 693636811490279446) (lf 6107619411) (lf 6107619411)) (lf 3350935)) (node (node (lf 119307280507017) (lf 981886984287633466) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107741) (lf 7305658325498614562824) (lf 8389107741) (lf 8389107741)) (node (lf 999920078253801626) (lf 1044925280483164196) (lf 999920078253801626) (lf 999920078253801626)) (lf 3473719)) (node (node (lf 8191075032088930599054) (lf 6420178589958019465240) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 47834058006599) (lf 107761535320076) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 108857154650162) (lf 66528037642313) (lf 66528037642313)) (lf 3195245))) (node (node (node (lf 10403045515) (lf 783715955829489692) (lf 10403045515) (lf 10403045515)) (node (lf 34637770711055) (lf 7379481350381815316524) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028197523471) (lf 1071934784022396942) (lf 61028197523471) (lf 61028197523471)) (lf 13872528070709319761976)) (node (node (lf 7674638256168252833928) (lf 963864889196724268) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437260579666835947542) (lf 76974940848136) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 48934106587207) (lf 10067214358) (lf 48934106587207) (lf 48934106587207)) (lf 3408145)) (node (node (lf 120407060603027) (lf 954875282128011340) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341883) (lf 1044909887320375304) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 1071946878650515492) (lf 14832804045) (lf 14832804045)) (lf 3293509)) (node (node (lf 29140078370853) (lf 8043492070646436053020) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 909804096046317580) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621220008) (lf 909834882371895364) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3375481))) (node (node (node (lf 95118293082253) (lf 756694358199435294) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 88520619204628) (lf 1450033) (lf 1450033)) (node (lf 131406606491791) (lf 7231871355800711905300) (lf 131406606491791) (lf 131406606491791)) (lf 139653681987770)) (node (node (lf 117110136348821) (lf 1116988376039227438) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825639449) (lf 8781289765007005958152) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 90170288537626) (lf 5973401673) (lf 5973401673)) (lf 3522841)) (node (node (lf 85837127663781805736280084) (lf 1117009266760155220) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114325151) (lf 1044909887589253128) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 13556596786) (lf 6375989279) (lf 6375989279)) (lf 3391821)) (node (node (lf 100066833784994) (lf 7822257242551085383708) (lf 100066833784994) (lf 100066833784994)) (node (lf 119310502109321) (lf 7453160223793056235534) (lf 119310502109321) (lf 119310502109321)) (node (lf 1648379043718479918) (lf 1071967769371230282) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3359103)))) (node (node (node (node (lf 4630585349) (lf 963859940119330832) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402121) (lf 8043564129339985739806) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132458688581) (lf 9529868302) (lf 51132458688581) (lf 51132458688581)) (lf 132507191877809)) (node (node (lf 113810124972175) (lf 810740302842593320) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686353) (lf 10805788698) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 8560172037099036901396) (lf 16174948559) (lf 16174948559)) (lf 1056889)) (node (node (lf 819742003801809042) (lf 954863187500105782) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819325083) (lf 8559982879317617229832) (lf 12819325083) (lf 12819325083)) (node (lf 51133398278171) (lf 8781397866791225835556) (lf 51133398278171) (lf 51133398278171)) (lf 3227943)) (node (node (lf 86440483642843358226989070) (lf 7600743184681767469072) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 42336097181701) (lf 84671790792716) (lf 42336097181701) (lf 42336097181701)) (node (lf 1827033) (lf 884818) (lf 1827033) (lf 1827033)) (lf 3375457))) (node (node (node (lf 9740205152083657170948) (lf 927831143637172248) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 59926403915789) (lf 8043708244528061857822) (lf 59926403915789) (lf 59926403915789)) (node (lf 990906280989769924) (lf 7453367389375915655182) (lf 990906280989769924) (lf 990906280989769924)) (lf 17114800343)) (node (node (lf 114908697059469) (lf 1144006675268616232) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416622757) (lf 127550328553505) (lf 12416622757) (lf 12416622757)) (node (lf 46734814781461) (lf 738672807764066326) (lf 46734814781461) (lf 46734814781461)) (lf 3514795)) (node (node (lf 7969822190145161576596) (lf 1144016570873266234) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091067) (lf 8781397851398063046664) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 8560172045895129923620) (lf 8389369947) (lf 8389369947)) (lf 3522875)) (node (node (lf 1318945) (lf 7822176175558769311768) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 9396125708) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621361844068098120) (lf 111056177938482) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3211631))) (node (node (node (lf 1155085) (lf 878304192388087836) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 8043618185729653817398) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300615) (lf 675621313469136916) (lf 114912858300615) (lf 114912858300615)) (lf 2039993)) (node (node (lf 84672462880915) (lf 1135001675037114412) (lf 84672462880915) (lf 84672462880915)) (node (lf 12416639127) (lf 630578720125583368) (lf 12416639127) (lf 12416639127)) (node (lf 12617996333166656897046) (lf 909809593067388950) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3522833)) (node (node (lf 8043492070650799079562) (lf 1117004868713644108) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228243487) (lf 7453367386077380771848) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 882796790993535014) (lf 14832738461) (lf 14832738461)) (lf 3227975)) (node (node (lf 1315079681447600132) (lf 9371657643955939688476) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 114912455614661) (lf 1071933684510982156) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930637) (lf 1044942872938086468) (lf 68727060930637) (lf 68727060930637)) (lf 3473785))) (node (node (node (lf 774704907479523466) (lf 819744752982736926) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7583703087) (lf 88519813513224) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297806) (lf 8781397857995132813332) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1711438235534327868)) (node (node (lf 954862087519248530) (lf 900818892459933748) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8120639513) (lf 666607514997129224) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 10335436826) (lf 5973385241) (lf 5973385241)) (lf 3391773)) (node (node (lf 103914386186389) (lf 1080981569252753494) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564861) (lf 78074720927756) (lf 1564861) (lf 1564861)) (node (lf 14967070879) (lf 15972810802) (lf 14967070879) (lf 14967070879)) (lf 3195219)) (node (node (lf 31338833174565) (lf 9297996768450533867548) (lf 31338833174565) (lf 31338833174565)) (node (lf 7969930299079227113608) (lf 693632411296284686) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203907735759) (lf 1071984262045827154) (lf 140203907735759) (lf 140203907735759)) (lf 3473791)))) (node (node (node (node (lf 2483200005) (lf 1134996725959720976) (lf 2483200005) (lf 2483200005)) (node (lf 128104447385737) (lf 8043600158137004769310) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551710733) (lf 9530130446) (lf 59928551710733) (lf 59928551710733)) (lf 1153054011731607728)) (node (node (lf 927828394321764490) (lf 900812295390167080) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3959857203) (lf 1044926379994693665) (lf 3959857203) (lf 3959857203)) (node (lf 14027432081) (lf 8560199058696801173524) (lf 14027432081) (lf 14027432081)) (lf 3162371)) (node (node (lf 963870386419851410) (lf 1116992774085738550) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094124077) (lf 7231862342004387381256) (lf 4094124077) (lf 4094124077)) (node (lf 50033349713947) (lf 11006525476) (lf 50033349713947) (lf 50033349713947)) (lf 3457321)) (node (node (lf 86441664369572614550765582) (lf 6198817656675055681552) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1459212463588810756) (lf 7453223273088327909388) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1810593) (lf 15972810860) (lf 1810593) (lf 1810593)) (lf 3490145))) (node (node (node (lf 110512261243017) (lf 1080953530968047640) (lf 110512261243017) (lf 110512261243017)) (node (lf 103365905588388) (lf 9150566932148176764958) (lf 103365905588388) (lf 103365905588388)) (node (lf 990904631520952460) (lf 891790797048430606) (lf 990904631520952460) (lf 990904631520952460)) (lf 17047683286)) (node (node (lf 97316510998665) (lf 837764099630121004) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685058197) (lf 107759387836449) (lf 12685058197) (lf 12685058197)) (node (lf 119311307415701) (lf 7453232285785140805654) (lf 119311307415701) (lf 119311307415701)) (lf 3211529)) (node (node (lf 32437673631771) (lf 954873083104755784) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 111059801817096) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 909817290185850916) (lf 6241820701) (lf 6241820701)) (lf 3440961)) (node (node (lf 270353) (lf 9372062965723380514840) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 76971317280780) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 127550328815666) (lf 136905372803273) (lf 136905372803273)) (lf 3342703))) (node (node (node (lf 42333143932933) (lf 954852741669879836) (lf 42333143932933) (lf 42333143932933)) (node (lf 131404458746023) (lf 9150566947541339553850) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858267791) (lf 6125057704176870785044) (lf 114912858267791) (lf 114912858267791)) (lf 17114833115)) (node (node (lf 46732801155093) (lf 837765199141748782) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282290327) (lf 5534662808028219293704) (lf 12282290327) (lf 12282290327)) (node (lf 14564384919) (lf 1071939182068645910) (lf 14564384919) (lf 14564384919)) (lf 3211543)) (node (node (lf 8043618172539877081226) (lf 963883580894396494) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325103) (lf 891787498513547272) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 8560181054193896308774) (lf 6376087639) (lf 6376087639)) (lf 3457353)) (node (node (lf 98967590576290) (lf 9297933718055750565916) (lf 98967590576290) (lf 98967590576290)) (node (lf 128107132035271) (lf 7453151216593801478158) (lf 128107132035271) (lf 128107132035271)) (node (lf 1639378441600868428) (lf 1044943972181098566) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3219847))) (node (node (node (lf 918828892453732493) (lf 918823944785068062) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3288670225) (lf 78073983025166) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 9932783636) (lf 5436465229) (lf 5436465229)) (lf 2072765)) (node (node (lf 47830836387863) (lf 927840490224205876) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622761) (lf 8781316786604770230280) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 1044919782925025306) (lf 14564384981) (lf 14564384981)) (lf 3408159)) (node (node (lf 121508719730837) (lf 1080983768276009050) (lf 121508719730837) (lf 121508719730837)) (node (lf 1548473) (lf 639588120148426764) (lf 1548473) (lf 1548473)) (node (lf 17114587343) (lf 127556503011396) (lf 17114587343) (lf 17114587343)) (lf 3391829)) (node (node (lf 57727112224777) (lf 8043699236229295472668) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443753096) (lf 8781343811501069385742) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1144046262788374734) (lf 734172510832263184))))) (node (node (node (node (node (lf 1597579) (lf 810737552788455440) (lf 1597579) (lf 1597579)) (node (lf 101716168335525) (lf 9150566931048665137180) (lf 101716168335525) (lf 101716168335525)) (node (lf 181425459003467) (lf 738668409717555214) (lf 181425459003467) (lf 181425459003467)) (lf 1974385)) (node (node (lf 43433863667727) (lf 981891931754414110) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702673) (lf 1044916484390002708) (lf 11879702673) (lf 11879702673)) (node (lf 7583965261) (lf 891794094777843732) (lf 7583965261) (lf 7583965261)) (lf 14093889002892771967038)) (node (node (lf 1252047979033067543) (lf 1080962877555081268) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16711622809) (lf 7305586267904576503816) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 909811792627712026) (lf 16711885013) (lf 16711885013)) (lf 3178789)) (node (node (lf 1302559) (lf 1135039058432458864) (lf 1302559) (lf 1302559)) (node (lf 1450145) (lf 666609714020384780) (lf 1450145) (lf 1450145)) (node (lf 778321) (lf 13288439878) (lf 778321) (lf 778321)) (lf 3424599))) (node (node (node (lf 40133852209157) (lf 774708756306296856) (lf 40133852209157) (lf 40133852209157)) (node (lf 8560081976655523119240) (lf 8043618172535514284062) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912724082885) (lf 891790796242960398) (lf 114912724082885) (lf 114912724082885)) (lf 16980582581)) (node (node (lf 9346855575561) (lf 954855490918711336) (lf 9346855575561) (lf 9346855575561)) (node (lf 29140480991253) (lf 671777) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033618231379) (lf 1071938082557280276) (lf 50033618231379) (lf 50033618231379)) (lf 3293443)) (node (node (lf 84628054252200188107194376) (lf 927843788759089210) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107765) (lf 8781388844198808289288) (lf 8389107765) (lf 8389107765)) (node (lf 14967070923) (lf 891802890870865956) (lf 14967070923) (lf 14967070923)) (lf 3391797)) (node (node (lf 122606218076303) (lf 5829873772398985314328) (lf 122606218076303) (lf 122606218076303)) (node (lf 116561655931074) (lf 747674511205515276) (lf 116561655931074) (lf 116561655931074)) (node (lf 1597603) (lf 107759387836466) (lf 1597603) (lf 1597603)) (lf 3309929))) (node (node (node (lf 9597722763) (lf 878288799225069596) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 7822338313941447966760) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 909805197302775822) (lf 43435743043599) (lf 43435743043599)) (lf 2039929)) (node (node (lf 7674566190327676371080) (lf 927836092177694764) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 34638307680295) (lf 5460866824533992112136) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295802005) (lf 108861718052886) (lf 14295802005) (lf 14295802005)) (lf 3244303)) (node (node (lf 87421711769739) (lf 1135017068199903304) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228341815) (lf 891787497708077064) (lf 4228341815) (lf 4228341815)) (node (lf 14832853197) (lf 1071946878650302500) (lf 14832853197) (lf 14832853197)) (lf 3178821)) (node (node (lf 1351843) (lf 7526983236581629083676) (lf 1351843) (lf 1351843)) (node (lf 44535120453641) (lf 882782500026875916) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355549880488) (lf 130849266565170) (lf 136355549880488) (lf 136355549880488)) (lf 3506545))) (node (node (node (lf 112709673787531) (lf 1116982328255512604) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071953480082833550) (lf 8043735291414593568844) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131406606491847) (lf 738671708252438548) (lf 131406606491847) (lf 131406606491847)) (lf 139654890078394)) (node (node (lf 99516339658901) (lf 963865988708352046) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825655833) (lf 7305550239107557474312) (lf 3825655833) (lf 3825655833)) (node (lf 999917878962077846) (lf 8560199059796312801302) (lf 999917878962077846) (lf 999917878962077846)) (lf 3424537)) (node (node (lf 33537051025421) (lf 1144027565989544014) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325175) (lf 8560199052099731406856) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 8781695105466144456742) (lf 8523604055) (lf 8523604055)) (lf 3293515)) (node (node (lf 161631833538599) (lf 8043600157037493141532) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107132035269) (lf 82472901722126) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826572574767) (lf 1071965570348187718) (lf 69826572574767) (lf 69826572574767)) (lf 3473789)))) (node (node (node (node (lf 872488965) (lf 918823943845543952) (lf 872488965) (lf 872488965)) (node (lf 128104984289447) (lf 8043537107742221467678) (lf 128104984289447) (lf 128104984289447)) (node (lf 8634058123378647646346) (lf 7453232281387094294542) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 111225898279994892218925104)) (node (node (lf 87420906365067) (lf 1144003926154002462) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174686381) (lf 1157552657650221078) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 81371108622356) (lf 7583965201) (lf 7583965201)) (lf 17114718399)) (node (node (lf 118208171548823) (lf 900819991971561526) (lf 118208171548823) (lf 118208171548823)) (node (lf 11584834534455804051482) (lf 693629112761401352) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711884953) (lf 747687701452734500) (lf 16711884953) (lf 16711884953)) (lf 3309861)) (node (node (lf 34636696870927) (lf 1144052854756982908) (lf 34636696870927) (lf 34636696870927)) (node (lf 1663171) (lf 675616917167456268) (lf 1663171) (lf 1663171)) (node (lf 729121) (lf 13556875338) (lf 729121) (lf 729121)) (lf 3440987))) (node (node (node (lf 40134926016521) (lf 837759151089598488) (lf 40134926016521) (lf 40134926016521)) (node (lf 1417261) (lf 9371783745845017919518) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 78072573739022) (lf 121509793849485) (lf 121509793849485)) (lf 16913465524)) (node (node (lf 82209907429036952849055752) (lf 1080956280485314600) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11363464596172608782356) (lf 15570575464) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1522266157846528083) (lf 6125057705276382412822) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3416479)) (node (node (lf 101715094446217) (lf 981891933633462330) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685107381) (lf 7453232278088559411208) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 90167201644580) (lf 1810525) (lf 1810525)) (lf 3359035)) (node (node (lf 8191210140627843104918) (lf 6862900447727854010392) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 179225630408775) (lf 108861046964236) (lf 179225630408775) (lf 179225630408775)) (node (lf 66528037642281) (lf 1044943972181000242) (lf 66528037642281) (lf 66528037642281)) (lf 3244397))) (node (node (node (lf 13624270987) (lf 810737553593761820) (lf 13624270987) (lf 13624270987)) (node (lf 61027123585063) (lf 8043618180232095678508) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929465414) (lf 8781695092272004923406) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13872528070709319761976)) (node (node (lf 10134659219) (lf 981879287706239020) (lf 10134659219) (lf 10134659219)) (node (lf 11437260579666835849238) (lf 630578717978099720) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 48934106587159) (lf 130851950936086) (lf 48934106587159) (lf 48934106587159)) (lf 3440913)) (node (node (lf 120409073885339) (lf 963882481382768716) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309039) (lf 74774038855688) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 11140481062) (lf 16980353237) (lf 16980353237)) (lf 3342661)) (node (node (lf 24741763391493) (lf 8855148809891132719132) (lf 24741763391493) (lf 24741763391493)) (node (lf 57729259970569) (lf 76973062373388) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958123) (lf 909834884116725828) (lf 1958123) (lf 1958123)) (lf 3408249))) (node (node (node (lf 112710479126669) (lf 774708756708950046) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719405) (lf 630578723279699976) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297862) (lf 7453232284685629177876) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2072701)) (node (node (lf 810733705035423890) (lf 1135002774548742190) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8120639541) (lf 6051198663690790535176) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 7231862351899992031258) (lf 8120901719) (lf 8120901719)) (lf 3244315)) (node (node (lf 85837127663781805736280076) (lf 1135023665269669972) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516153) (lf 8781695088973470040072) (lf 516153) (lf 516153)) (node (lf 8523603999) (lf 671794) (lf 8523603999) (lf 8523603999)) (lf 3359055)) (node (node (lf 100067236438178) (lf 8043618171436002656284) (lf 100067236438178) (lf 100067236438178)) (node (lf 128106595131529) (lf 675618014934253582) (lf 128106595131529) (lf 128106595131529)) (node (lf 13503584177088541343790) (lf 8781695125257353756746) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3383707)))) (node (node (node (node (lf 1409392645) (lf 981874338628845584) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289445) (lf 6862999530218191224862) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928551710789) (lf 107761669537806) (lf 59928551710789) (lf 59928551710789)) (lf 132506789224625)) (node (node (lf 113811198713999) (lf 878300894658461736) (lf 113811198713999) (lf 113811198713999)) (node (lf 8855234388183685070992) (lf 891797397272313882) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448465) (lf 891794095583313940) (lf 14027448465) (lf 14027448465)) (lf 1056881)) (node (node (lf 963857191877664914) (lf 963870386754863158) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 104466222637210) (lf 6125057697579801018376) (lf 104466222637210) (lf 104466222637210)) (node (lf 51133398212635) (lf 11006263332) (lf 51133398212635) (lf 51133398212635)) (lf 3309863)) (node (node (lf 86441664234464075638292494) (lf 5829873768000938803216) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 46734143692805) (lf 8781343810401557757964) (lf 46734143692805) (lf 46734143692805)) (node (lf 1827025) (lf 15972810834) (lf 1827025) (lf 1827025)) (lf 3408225))) (node (node (node (lf 92919001391241) (lf 954852741401444376) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318390243469) (lf 8043735266125826129950) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 882783597793673230) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114800311)) (node (node (lf 97316511015049) (lf 783720904101576748) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416622741) (lf 127554154201138) (lf 12416622741) (lf 12416622741)) (node (lf 12544200349672429731860) (lf 8560027923010472411158) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3547567)) (node (node (lf 7969822190145161576584) (lf 918844286085726280) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685058221) (lf 9127215112) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 882795694166409252) (lf 6241869853) (lf 6241869853)) (lf 3350935)) (node (node (lf 270367) (lf 8855193843688383250456) (lf 270367) (lf 270367)) (node (lf 113263121064130) (lf 130851279847436) (lf 113263121064130) (lf 113263121064130)) (node (lf 1621361844068098088) (lf 1044946171204288562) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3244399))) (node (node (node (lf 24740957921293) (lf 900809546141335580) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403519221927) (lf 8043699252721969889338) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967755) (lf 8781325800401094754324) (lf 131405666967755) (lf 131405666967755)) (lf 16712016089)) (node (node (lf 1220629) (lf 1144008874291871788) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 8559919828922833928200) (lf 105015642742935) (lf 105015642742935)) (node (lf 12617996333166656798742) (lf 82468875419670) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3277077)) (node (node (lf 8043618172539944263826) (lf 1135019267223158860) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 8523341871) (lf 882780299258789896) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 1044926379994791974) (lf 16980353181) (lf 16980353181)) (lf 3293511)) (node (node (lf 99517413531813) (lf 8043537106642709839900) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502125765) (lf 81373390077966) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930605) (lf 909835981883523142) (lf 68727060930605) (lf 68727060930605)) (lf 3506553))) (node (node (node (lf 918820095555379338) (lf 837759151492251678) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3288703017) (lf 1044909887320236040) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125265038) (lf 9932521492) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 14020102025498287898684)) (node (node (lf 954862087519273109) (lf 900827139937992756) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416639157) (lf 7231790284410349322248) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 10335649818) (lf 8120901705) (lf 8120901705)) (lf 3473693)) (node (node (lf 121506572230805) (lf 1117010366271782998) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564857) (lf 639588116256112652) (lf 1564857) (lf 1564857)) (node (lf 14967038159) (lf 108864805060676) (lf 14967038159) (lf 14967038159)) (lf 3227987)) (node (node (lf 22542605918217) (lf 9371783744745506291740) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560226109437932765320) (lf 7305604285601620901902) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203907735727) (lf 1071984262045859944) (lf 140203907735727) (lf 140203907735727)) (lf 3506559)))) (node (node (node (node (lf 4630683653) (lf 1144003925214478352) (lf 4630683653) (lf 4630683653)) (node (lf 128104984289417) (lf 7379535385880762466334) (lf 128104984289417) (lf 128104984289417)) (node (lf 59929625468997) (lf 127552879132686) (lf 59929625468997) (lf 59929625468997)) (lf 9445818464106941382832)) (node (node (lf 927837190414786698) (lf 900827139132686376) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3959873587) (lf 409633) (lf 3959873587) (lf 3959873587)) (node (lf 16174948553) (lf 909808495837659156) (lf 16174948553) (lf 16174948553)) (lf 3195139)) (node (node (lf 1253401) (lf 1135007172595253302) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 7305649318299359805448) (lf 4094124061) (lf 4094124061)) (node (lf 12765570287955625000986) (lf 127554355527716) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3522857)) (node (node (lf 87421577519247) (lf 6862900443329807499280) (lf 87421577519247) (lf 87421577519247)) (node (lf 1459212463857246212) (lf 738667310205927436) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1777873) (lf 891820483057057842) (lf 1777873) (lf 1777873)) (lf 3514795))) (node (node (node (lf 92369178460297) (lf 1116982327987077144) (lf 92369178460297) (lf 92369178460297)) (node (lf 96768634421388) (lf 9298140884738121613342) (lf 96768634421388) (lf 96768634421388)) (node (lf 990906280989720716) (lf 8560181040999756775438) (lf 990906280989720716) (lf 990906280989720716)) (lf 17047683254)) (node (node (lf 114908697043081) (lf 900814494413422636) (lf 114908697043081) (lf 114908697043081)) (node (lf 12148056213) (lf 111061479604298) (lf 12148056213) (lf 12148056213)) (node (lf 14564368533) (lf 747680007018823702) (lf 14564368533) (lf 14564368533)) (lf 3293449)) (node (node (lf 50029859676187) (lf 963880282359513160) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091053) (lf 9127477256) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 8560199067492894195748) (lf 8389369933) (lf 8389369933)) (lf 3473729)) (node (node (lf 1319071) (lf 6346391615862070296604) (lf 1319071) (lf 1319071)) (node (lf 44535120453701) (lf 1044912086343630860) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905372803241) (lf 7248429106) (lf 136905372803241) (lf 136905372803241)) (lf 3375473))) (node (node (node (lf 42334217805837) (lf 963859940924637212) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384938639) (lf 9298140900131284402234) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967695) (lf 90169885884436) (lf 131405666967695) (lf 131405666967695)) (lf 17114833083)) (node (node (lf 46732801187861) (lf 900815593925050414) (lf 46732801187861) (lf 46732801187861)) (node (lf 855785096552431766) (lf 6051171642093026263048) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14967038151) (lf 7305793441184017317910) (lf 14967038151) (lf 14967038151)) (lf 3277079)) (node (node (lf 1286173) (lf 981897979403911246) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 8560181037701221892104) (lf 12819325087) (lf 12819325087)) (node (lf 6376087631) (lf 909818389697478694) (lf 6376087631) (lf 6376087631)) (lf 3539273)) (node (node (lf 1368103) (lf 8043564128240474112028) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 666610815679496206) (lf 114912455614601) (lf 114912455614601)) (node (lf 1639371844329504812) (lf 108858899578950) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3375485))) (node (node (node (lf 1171471) (lf 927831144039825438) (lf 1171471) (lf 1171471)) (node (lf 7583703081) (lf 78073983287310) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 127553281785876) (lf 5436465225) (lf 5436465225)) (lf 2089087)) (node (node (lf 47832447000599) (lf 954862087988478004) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622745) (lf 6051207670890045292552) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 84669643505690) (lf 14564384969) (lf 14564384969)) (lf 3440927)) (node (node (lf 8117288054694580748428) (lf 1117012565295038554) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1548465) (lf 8781289767206029213708) (lf 1548465) (lf 1548465)) (node (lf 14966972575) (lf 13154222148) (lf 14966972575) (lf 14966972575)) (lf 3424597)) (node (node (lf 89462576903014139050622984) (lf 9298077833243826683932) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1663051) (lf 6125057700878335901710) (lf 1663051) (lf 1663051)) (lf 1144046262788374702) (lf 734173610343907344))))))
set_option maxRecDepth 524288 in
private def p30927 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ce41b94f2d86e61d143a14f2b833e02726a8c46b077511e602380b100f111ce1288d5084d711e42cb847284cf099c1bc826a8e431fbc39047099c021c22794ce1508111a9635280009e4f00841ce4f258586132c78846c98f261b22791c1fb03c93c86010839e9e3f0ecc2f68f1d8f6e1d520f3ce3903cd1ede3e587b68d4f000435387169e3700640e84f1989a23c5278bc0d3033e047278ac3b30ea700043a987dd0d3d3c4e3b185f10f6b1f743da4f119c7a079a787c4cb07653c361e1839a94cb14b43324a638106021450a4a5194ca29442eb8a629c57062404686c7800238ac3634eef8372036c17881268ddb3bbc3764f0b805a09e402b8ee69e131a5c13f85b10c1d3c1e2f684051e0b1d9c3dd43f989460a5406543f787ee167c1fc4f038932151c2d1460d8d2e1832780c1c3021e06ca0c2c1c103093bfe14682409dfb0cb433b411182220bec7784efb89fe15dc24985a29df316f42df80429def0e4c24284248da31644368819c87a313cc1c983d08f2306e418f814102d91c160cc851f0f221c1277ac1bd00b215040b84ef383720ca402b81708cf31a4c29d86789de3140c09a46ad8d5a0792101c2f304051b5636a8eef8e8a1d7a3e3c7c70da71e7c3694edb8502123c0554a61899218b2211c533084528be2a18edb13aa19e2505c38d07b60e92327c1bb05ea13ec0918edf0c9d27de2a1832d0cf205b44eac7e90df31e7c37c40e581ca00323f0c7e1141627dc0a189d48fc31f84517813f14c13bb61d0843e8d6f1adc3824e498b5e0bcc520ce490c1d1f860a0813d14811abe19685430cea1abc3f04ec9809a3b2238ec7c50e393bae0698ea68dcf1f4c3734ee981a2003239ec73d06e53b9e0dd8127015e3b9637387d30d9d1cae3f7872a9dc71bd40b74ee185ea192c0938edf8fae1bae3cf86ea9dbb013c0064edb865a05c2368c6fb0f291ace35986d08f231adc3c84ed98f7e1bee3f786fa87530e2c1d44ed78412076a76ac129019e0462769c5c504490196032800c83b7071c0ed4ed181da18b2767c3ef07493af675e81d28fa31adc36a46b186e61cf435887d10c953b3607682c08f871acc3e14ecb8faa1d763e2875c8f831d6c3e987c08e3f1adc38f4ec981a60032763c3b1073a3b163a387509d8703ac3174ec18502123c3074ebf8fc61f8271fce3f03c93af6387874d8f261d3275dc6b70dd93ae672687ce8ef300043bc87b90d493ade09089dd800200d435d869c8e331c4435dc7db0d751ab638c86ad07611a66026800c8afb1a642be85a283df3a640f749d993b20c8418e89dc93b3276419589f49d6b0dcc3268e770e790eee1c683ba9d5312647544eb3809201e23cec5910f3a12e2758c5911ca23a243ca41598382152c0ac4eaf86c60a140f482629d5b0704199835b071137ee1c183771bf526b6042808313593aae19783169d530e841fa4ea780920032752c011001e2e1c3118b8a82b315cc2d1415782b2000c0ab4e958716124c2b98ea11d2a168c20585050751188634d849f0c413a8e34d86209d4315142a383a89373034407749b1936202044dc473b8e760dca74fc6090bd93a562498e950b453a7626f83fa83df07bc1114e9b87160e9a745ce8b06e53a660e381c904453a5e0e481ee9d2b0f5c2384e93809201d24dec6910d2a26f2748c6b70f4139de35887d08deb164437a87e30f2d05ae73b816a855b0d1c15647ed8382155403981828f3b1e5c3bec7e30ef91ad635a879d0b211ae62c887950d721fb43424e8f8b2a11c2746c3731ca23a2e39c8e898fde1fb2393c40b0a591b763ee86dc855b0c6c171829906e60ab439387e30e751abe35787cf0c951bbe3e586ee9d0f1a3431f4e85874216a42e984349d07075c11e47298fa61ca2740c37506f208f273fc28b047939f619b828b071104c60e181309cf7141424c83a107f939e622383ae9cef1be41b986b50e8139d634786049ce72a9455083889ce30d6c18b4e6f871e39b62e985a89cd70e340064e6987160032733c1c70566081c0ed4e6581de03d42848e62826f070c28681369cc7070c09b46c58d8a1f743b14e61811a397e72c87549cbb1c4c3b14e5b8e2a39663e586c68d430ebc3a986a10ec6101272bc6890c89395634486048e5f1fbc3974e538b9e16a2211c40108451a1e348856b0d0d394634886869c9f1a4c2a1837302e21cec726c7e30de9392e34b860d1c930dcc3e187c50e7d391e2c8878b0fde1e523c1c7ef0f0539163df876f8fde1dba3d5c7db0f55390e15f81dc8dbf1ee436f4e399c720eba3abc7930ead38b671684088d471a8c0004e4183c6074c71fc7070e211aa600086a78d521a9a71ec71907661ab635687589c771f743624e398eae1e4c38b47658f961d9271bc02103a938d61c7842d0751381e0008e0703a938ce3dc87789c6309440f347078fb61c1a361c7db0d8538be2038e2d80021d94715c7cb0d4538a60588e27808e027a712c71303c5388e01081d09c43105c01084071c3f38441cd47678f261d9a70ec417080d386e2228e198812385e1d98e159c021d8a709c407073e38463b087478fb61d1a707c01f073d38361d084349c17074c704c0011c0f1c1c3ed869c9c0b011c0064e03882e0e7a700c7dd0ea51c4e3ee87129bff11141d94dfd899612ba6fdc1c904c537e6245827f0b6218321dac3b507e5) (ReplayFast.packedGroup 6 0x3a565528e9482b32a940ac4745954a1d12756caa51d59168e55285a287132a941c45041827e27d275ec0211d7a0e727acc5b91eb2177a81fc2dd03d9295e27283ba946722cc45785d711211ae62b783590d71284e1ac8e50942327f4519813d14ad26fe4df8a130282284281ec5a50cca0544333503b81620102819d03302d940e61968543206605c281bc6b30ded40d6196854302de40ce37c87e90ce940c617a84fb205f1934306902d8f861f52815c4450d4140a62638e9aa04f004c7044a5f94be04f45045025826a010236ac6d507a5408e010839aa04339dc3ca501f8d6a1f5c325501d809205cc03d501b82e6034407a5019809610b42065017805a3b9a80ac4470d41404e7ae839ca023132c1d8500f89ca0ee2806c3590d093d0e7a18740a017173c2ff4ee3865a0164771500984120112803c1b90652017c771500583321adc2c8500383f2078a556c20903b12a965568623154940060c4808c9fff07e40f24ffd84a2078a7fdc8af116a179c4494ff991e217944754ff7871a3fd60e485a89fe73afc3a04ff19d521f1c7604fef9d1239427f6c6a703c93fae00786aa8d831b043ac4fe985ba3a5a7f3c20903d53f963b684249fc70f0c1cd8fe19d8a0eba0bfc17f03060ce40794fdf8aa20ccc0c14fdd81323f5a7edc33d04813f66144861c9faf0da40d84fd5807a0c0c09c4fd387ae3a6a7e8c753075d3f3e1de85c89f9b028c04e8fcb850e03327e4c44508092a3e2228f14951b2a3c54683889f8f19d475f873a9f8b08741f28f9f03b20edc1478f849f870d7c18b4fc18c0a12547514f59845e3d627dfc3170cd93ef619b828307113eee2298e450c193ee6315866a9f6f126c7514fb580021d1c7014fb3851e18727d8cc25078a2b927d7ce470a3d3eb61e28b149f5712541db4fa9841607aa7d3c3cf1e793c2e1ed8f0a9f4b180414a809e9f47007c7ae8e0e9f43086c15ac2b503b53e7e10e83e50b913e76323862c9f371a8c7c487651e6d3e6670481d09f2f3e5c03b4e4f888e393c1d74f97867a08f2382c5630e093e562588f939eba0e7a79bc3bd1e6d3e460fc8ad69f1f0f641d24f8d816601d27c5c2b70c613e267ae839a9f0f126c30e4f85892a18727c1c5cf1ded3e0630485b89eff095c7bec20f03d53dee1a0866a9ef30fbc74d4f7787760ee422083bd1c3f387c2024f75850e09927b9c3d5076d3dc61ec83b69edf004c3544f6d8dba04227b5ce770fe53da63b987969ecf0f641dc4f659d360e9427e854d0b453d8e398873a9ec304a40224f5f9c2210127aec74700013d6e1e683b09eb307c40ec4f57879e2c4270bc4471c2e10127aaced704120aec0f581ed06c60e227a9c0110d553d2e1898f4a9ea3173c336866b0d1e19f41c44f4f856a081c0ed4f4d893a032a7a5c31507113d2628780f29e8f155c1a081849e8b1f3c7a1cebf0ce93d0612b820503d53cfe21983a89e7b105c00a839a9e770f141d84f39892a3cd279bce7d076d3cd61498ea29c1f105c25a8e0e9e6707c40e84f3183fa004c0e84f2f84be07aa785c441076d3c2633d866a9dfb01247344ef7871616a24fbc5cf071a27da777c12901e13ba633786070bb93b861c681c71dd539f622084049c9f1014724c3bd08260e92517c69f1c020ec24fbc1c70b5126c602480d102e6056a4d6c41d08091fbe22383b28fc71f0c3cb47dd898e0ea2382c1b70e091f6e13f8e4882d706e40b547d3891a3c2a357c6930d5d1f2e0dc8a2e8f8b1a5477047b98372393a3d7c1b913ed1e964d689b08f4713d4777464f8d2a193a1e8c48507a11e7e29c8ef68f271a4c77e478980923ba23a2c2fd1cf9193634a864c8c931a54324416f837205ba0b6c1b902d905c60dc81708d0b1a4434246818d221a02341c6910d0502a60de80a88c971a5432546738d2619ca057c1bd015d02ae0de80aa8c1f1a5c30741278376049a091c1bb024504960dd81248ceb1a4c33a46718d2619c233bc6930ced182e34b860a8e6b1d1439a47378f3e1e22381c79f0e051aae39b86aa8d831cdc36046e18f261b8236cc7930db11afe3c986be8ee71f143b947238f8a1c8a3c3c7d30f0d1dfe3e9877e8eb71f4c3ad478d8fc61e323b6c7e30ed91cc63f187308f171fbc3c546f18f721bc236bc7b90dad1e863e587ae8f371f743d246bd8fba1af23ccc7db0f4516463d085908f2f1e6c2c847958f3216423a0c7970b211cfe3ca859086e71d041b9469d8e7e0dca000c69d00011aae35580008d3f1a7c0004f01871638120cbc1b7032d06660db8198833706dc0cd4195836e0652056c1bd015906760db819c9de3122c7844edb8af63c02767c1c31de119e619386789d8306f476d47918a6e1e42754c6971d813a861c58ea08d37141475440cd838a0332063c1c5018d03160e280c4819707140654181838206021d2c38b074903260e280c882ff07040bf41838382060a206c38f081906ce0df81b2835f06fc0d7461f8d36187a30ec69b0c39186e34d861a8c331a6c30c4df98d2e37e21d1c38b07450ee61c683b8876f0e341db4411871e104209cc1c3027104ce0e18132826b070c09a41eb839207aa207c38f081d07b60e481ec83b3071c0ec41dd838e07720d6c1bf035906c60df81b087f307141fc4e9187163b3a088c1c302211fb619e87ec8e371f4c38d474386e6164474887428e73)) (q (ReplayFast.packedGroup 6 0x49c12286e903961c7410145f385e209f4015837310c61b4c4e640a1838a06fc4d081b50b420e1c30e85f50be628d40508a150906298c1a48a6b21fd1abe4d582f1038a06fc09e89a104fa00ac18f81b50b420e1c348834d10c63cb41b981610ff21b4c0578587091e394451d85e30c390c2e0df822d027a07144d089ab036a07044cd830b06de0b9c17a82ed143a28f450c91011476123c31b87e10c7228e42b386850fee1ad431389b2861708b409e81bf110a221c0e0830b068e0d3450e87e113ce28fc0df86370d5e28f22f9c5a1070e17dc30e430b845a04f40e281bf134216841c3830b04e60a0450a8a3b0be618742fb866c861708b409e81bf061628644d581c5134206d44cd831f0e7a1b9c1b986d313ae1be479687810fd6278c3158a370a7a0092185c1b5045a04f44cd831f0e7a1b9c4d580d90616049a012c0db024e3bd425c80251f11278e116831f027a06fc4d989df8cea28fa4edc5a1070e170475149d7805a123409389cd82c202ba4cdc1bf0d2e1a5451d910114790c2e0df822d027a221444385a1070e0c2c34b904314750c2e11681bf027a26ac0e289a1005a28c406c8885110e0c7c0da81c10b42167479683730f021be477a8a1106163a1451b430b8b42167429e817100aa10fc1c884b8845b26ac1c281c5037e06d40e08387038627344cd834b13be282418586270c4a278c07b8a0106360bb406e84f514da218c4eb9101140a0a0439e86e70e52049c1588023005a072c11689f890c700ac13e90d3024d0c2e0e081bf139a0d2c4d585a1070e281c17a84fb10c63a8c5028ab1063a0c6c18589db13c62acc4eb85af156d2ace1c083871d052ac60e081c513360a0427d82f50d2a06d479687d921592abe5598aaf0c122ac2431c1c1140e1a541c081bf139a0d2c0e2899b10c621840da85a1070e16ac729864d0c3a1f6450282811e5a0c7418d89db13c63a0c2e349e78cb616a24efc1bf038227341a589ab0642279c50382f509f6277a544c4fb2159277e34981c1038a266c0df81b50b422a242d5864d0f9a1f647448f2d04f209cc14089db13be28147d985f70bc61a0c3f04a898d2607040e2899b036a16841c38ea3220a28124f3c66f0cd206fc0e089cd1356070c31b863513ce046c07d8a88a2171cac16651098f2a440e3c384d4a08306d480f4a2b838a06fc4cf8281145127ce0df81c1145604fc4f949af837e070482049a9837e07040e189a9027e26ba0c5c32d05ea13ec14091030fa23aec796818f0316441e76081610245441614086b0a2071f6432549b3827a150c51f49ab837e07040e189b3027a26aa880c5a1070e16fc75150ff815a43f6359869ca083410451650fb8eb20eba54ec5471e110ff687783fc94ef15c42734a71953a29dc0fc8a70953b07dc0fe8a9ca1f3153c1a080e90309109600c8021084943de2a58182a1eb011406544bb897613042d150f3877641ec1db50f185ba422a362c44b04a21b12877c3b909260eea876c3370581040e0c48102a1d70cfc141823aa1d3103c2488410a1cf151c21d50e587b60ee2840c0152101438e2258e2ca1c312c407a5077847e230a386c35b03ba41dc0ed46d78dae1c3286fc573081d43761ec85c89543188c5504f1b846a3c6a86dc6890bf943661de81f10b95435e0e281bf08c6027286ac6510c5d434e373873ca1a315bc1ac819aa19f0cb433a50cd8c9a432e73b86cea19319442e550c78d7a1a7a862c2fb03d9430e17e82f703d943062a285710a59090e1f283b6847f08fc1bf8242a17f111c78a50bd808a00fc27f84a10b4542ee14282890b8d42e6140848f0c193b9617a84fb024a3b9405650b787160e342cc859b07e542d60408355033942ce24485390f2942c61c5838d0b2e16541f950af8aa610d2856c2f50c9542ae2c081b2a153141427e83b8846f08dc11c83888c77013c231840c8c070eec31d86028c4318847d58ea2a14f0b5c74b50a5892a1862851c1ed06c60bdc55243fd87fa0ee284fd09f2146112c2268daaa14736ec2238db2a1430db42c081b0a13f30c4613844518510e9e2858507074d42762fe860521370a2475150998752103c1d285050ae6151424985a2a0f715c483d50978c12177a84ac57b1fad424e2aa8184a123077417e81d8a11f127c30f508d8412421a845c25f1d2d42266d783c51b49421e0ec833703b542162728118a107082c0ec443d892211d221cc43d0b3610e2840c3c5073541fe0908034a0fb419c2dd422d8b8608b283dc4ff1e0541e62258408885710ac1eb85a2a0ef0be4837507586ca044c839c57b03651b1620486c5011941c62bf85810c0941be1458331071141b610585caa0d707140e18209007d41a624a85f90512187a833c7570f4d419624f8618a0c715ec0d6506187b6282c74d83b9076e10cc24884fd20bf15dc2d1505d8d1218f279cc5ff0c0a3ce40f5505b882e101282cc2c91fd9415e2fe80970bfd3f1e2c5858d0b1e0d347e35055868e0b8c39d50538a86017c2ed816f13aa19da828c10d0269413e177864aa09b09ec305504b838e0032824c50f060e04e2320c50f0a061902823c4ff0a1a0462822c50f026917ce2f9861ca087394c30e4fbd81ea03c417f8e628427084c16981ec954b2a947de4f55954a3d527a8caa51ea13d965528f649e972a947a54f03954a3c0a77dcaa51df5) (ReplayFast.packedGroup 6 0x712116c1bd045902860dd80a08d7306dc35c492f8a82401a3edc6950fb512e61a384b8910f06f4859486386364152215c3d50855215684c840c804b00947a847d389f21f4a3e5c32d0f951f160dd87c48d5f124435745f3850217ca1c3c275070d214e0e39076908f033c00647e38656414a3d7c6930f5d108e23e8422836b123c0da42298a86433a113c2290706089a3f0c5cf21b51ee617d90508f27150c3c947b7809e435a3d1c36d21550e9e1c583a68f030c1c822473b8a1a3f5239ac1c71c851c7600a83cf07391ba6006804101a2034c18181348dcb0f0c81146af89260e9234ec37907060b7a2f9c48f01561f1c0da459d8f6e1c522c5c4f70b5a193229ac28304c5146613a860c89730c6c171869c870f17a43064385987e313c2228c4487030e0c1bf82c086f7109c1d2849308190c9e17a864c8617049c25c877d0dc9091600d8f9283d307a4132422d8502123c52041c5891e1f8c75441c38096103a0e0c7350fd506fe16f8644836b0a0430541938d12064a0c8d037015d063610e81d8831719442e241638ca2171a050c2f509f63ad2012c1bf0382055c54a802503261a24012c18b038202840128143038a06fc0a0899702c6273c24782810d2e070c4d381b5031a274c29a83210cea1fa435a84f509e213ec4e489cb13a218a431a89c30fc20bb47e3418d831607040508025028607140df8141132e058c4e7848f0d2e070c4d381b5031a189c31589d113920bd427d85310f2a39dc32685ab155d06362ce8381031607040508025028607140df8141132e058c4e782810d2e070c4d381b50b420e1c1bd89c306360bb40c687e10cda0d342e983731e5a1b4c3fc8e510bce2704134807f1d82015421d8241138e016c4df418d838206fc423884513cd062e0508025028607040df8141108e211428d85190315058e01281bf0142050c0a081c1108e21140c64025838a06fc2d0838702c621e44cf8877004a123c8218a28804b02844d4802513e613ec17a822d037e07040b189c50a6e06d480f80a102c6146c28c81bf10ee21e40c5ce6d157d009611681bf02c602840e08191031600942ae8561144a18d43f0422d837e058c43b887903821a4434987e113ce28b20c5c1bf02c607044e280a1135213d427884f91446289450f86350fc2062c515822d0c5218e43128a17143626bc19380d905da0d4c3dc422d837e07144cf81c1138a16842ce805500b23bb4510418b8b420e1c0c54191837e07144cf85a1070e123c2468a29143e062e2de8ea2804b02840df81c102c6271429b81c5133e26a40da85a1070e1ad43a085910fd239343be87d11d7600945148ea3220216f45068a1f04fa0bc44eb4025814206fc0e08163138a14dc0e2899f13520a040df81c5133e07044e290cf145a18943138a23142e0bb419289d70049058e05089a9038a06fc0da81c1038604fc2b1899902c61f84348819113e2123c116866d0ba6062c4f986250c4e27b44f080f70a6213d406e874115061df428e84b6831716740b1866d0ba607140e080a1027e26640c889f1091e06fc3f086910ac626a42d082f509f60c2c1c285ad13d209140e080a1027e06440c589f0870b06d4560864d0a2e4082185c647038a07044cc89f1091e06d42d0859d0b56171432687d70d6a0916299853113d638344f6422d82c619a20c9c5cf0cd906460e080a1027e2154429818d8b420e1c821416985ea13ec32641638382028409f885510a616841c38163208627c20b1c689014204fc0e0816913e6062c29a89f50cb6058a0c5c0a1135213ec17a81c5038204fc4cc848f0d2e158c820416986f6070409f89a9070a06fc1c08387038618dc31a89e5023603ec5488a930c12194454641638382215442985a881430284497892d0b420e1c0b1904314b5059e2b78a1282cb3d143264163838602844dd822d14ba13ec17a8245038227bc0e289a3037e289c0da8381070e0a04247818b14be05a40b283250652058c0b38a53149e3b9c0158e83148505a6496892f037e289c0e0835913ce1f820b2c18d091e0a043a1837302ca05a436986eb1d820624091418d8502064c0c8818d06e61b4c3759106845b091405081c3137607040e289a3037e289c2c5822d05e20b9c1768a4314aa294c880863714b61f84247856f038626ec0e089ef037e289c0da86290c4e296452f853d09ea3d0a122c0a1125a24bc0df8a2703821a4434987e113ce297a116c0a10be6162c11681c3137607044f781c5134606fc51381b506e61cec3758ebf0616290c01587a3048a2962185c0a10be6162c11681c513464404185848f14b517ce0df8a2703820d641a887e10c6e29522c5c1c1014227bc0df8a27064a0cb4529862714bd0c2e0e189bb038227bc0df8a27036a0dcc39d86eb1d7e091452c853d09ea036c3a1818d024509163128a5f0a8619d2116c1c5134609f41408a432202296a050c1c5037e06d44d5822d027a0c7c4d080a10b1a162c27a84f909f628dc5188a3d048a0c2c2f98f2d04fa0a0450789db147517ce0df82ed0c522862185c1bf0fd618944ef4245837e07041a3834d143a18dc3f040a1837e08b409e81c513420c7c4d581b503820c2c507802b04fa0bc435787e1014228ec34b848f0be60d1c50e8637147a16bc12290cd015d0916178827d005606fc0e08381070e015402b8161137e))) (q (q (ReplayFast.packedGroup 6 0x2f5c0678be68cdf417c33747b78ca218c231dc7b708c6266431d466f94ea19bc55f8b030c462962581c01f1606105c7bb8c718c463312581c6231d512afe3378abf14ea31c400580090c4616a466a841720ee173c51f84171606033c57a8fc509ca323430490529607314c58190551f8a2902638c01f096a31568228b128cdf29d43378c5518cf188c7f04c559f462c4e3118d6c8cdf2afc53a8009001616a4311866f0b9e35d2562c4c50c6519be3118f431ada105c65587610f560afc39a9055045e1784337862f0ca235c255fca751517188c68b4a858c4634c253ad05f1626416c55f8b131fce416c62a8ac514ea31c47d48a85019e2a2a53ac0f92132038c53a4ac5a1322b1262acb1320b6351468990991646090c1f2821518aa07ac2fc85c898ab0f9410a81eb0b92010c2518fd89627417c5894c07994e033c6754b13980e3f9c82d8c551a1632d407c841718ce2c4c071c21d07ca038c84089ec962741dc5894c679a1e33c2603d05b2166301c2f190a31b25038e10e81db01c627b2603cfe720b6319c6a28d2b1a7a0b2420b90771646090c4d5844108d6132c60350b3a0b634746c98fc51b1627cc00a8b3e957f2afc69e50a3a14642ae00580091ca5428e6f68fc516d6426620b90769fcf417c7f34d5f8c622cc6317867b099129d653a8fa916612b165628d611eaa2da255fcde9157e3ea46af50818f02172a2d0c20b1f5207642d08fb302c541de00a8f9aa083194431e4f37882e3cda7d4cfa90416076c85181d8954b430c5524fd786ce0b7a589cb1301a22be2301c46b04be180c8454f9d8cde3e727b6cf6d1fd2410452b857f1fad419e00580090b51277609083cf13b93cde79b839aa0b7416c82fc00b001239b282dcfe71b163474005800920b6394c6cb505b8c12414c272841720b6034463e505b81aa415630482bf0e6a076c11781f10bbe1eb43d8879b0ece3cdc7c05053882e0ee41dd83bd088210143b187610f361eac7ac4fe7a0a6362a7aacf4f155a3f9c1418f54a0a7105c00f8f9a9eef13947bb50518c46375a822c51d082e384a820ca571eda02647f44d5189ca354238ec4b50e3a3d4c3a7503783f2401a704ce091519273e16889ce9edb0b74272900f03da1cec08d4b9f80362e7a603c405180e1d8c0c48f6ca04700541e78f88a0431934765cecb07a5384682d8e111c05407e1e7907e88d311a422e85a2a027137c23483baa00f1a9c7fe4f5f9ebe408a7f0ccf301a231da374c6e90085119e26f846707753f56295840e8bdf19fc2f74fc78c4636aa7ccc6a720053d466208609187d3d362258f069e533ca467c4f45816201da7a1c0f902760352794c0d1190d3c3e1b182629deb0b247184eed89b20ee2668ccd1019e321270ec1fb03c532ae28e8e1c94b332ac52c4ec78a5a19b275ec41d1351294e20b8a529d77101c70a8a0c9d6b111c7164cd599aa033c6444ea999aa034c67d4cab81a2033c6554e8586be06ba741c447143d39860fc8f989c8733140698cf29c7f3ca450b4e19888e38622cec6090b3938be67d80d11911336e66d8cc8997f33840678c9298e332fc0678c709c57395c6674ce999d2033c6514d0b9a1603446514e0d82d23b7c0924ce59936033c6724cb5993603446834c6798ce033c65a4d0f81a2319a3bfc77f096d336e0678c7c995b1aac22387690809322e3b48fc898b72e045cd4ac180362b0262cccd7019e322a62acc5501a2033c6564c5598aa034c62d4bfd88823c3a5fcca5b03f21c443838a8c97ef08d47034b818032005c6314ac1803e2e0255bccff01a6336a508c4b514212ace1478ea28f9337e4100871f0f912ac62108f0c955f1414284903a952b39841d74a93889a09447154a918a561042546c01d054e074a541c6530c7929b671f81d2946f0f1451b4a6b8cde1e82531c2a71901297e32385ba94bb0bdc3214a5b85923ffa52ccc5301a63162529c3c314a5295600f84b51f25294e00f8f88949f137482e4a439a02034c66e4a4199b2033c6464a3f99ba033c6484a3d991e033c66d4a3b878628e63118b4c946f3f848404a3587862c92518c6530a2128b669681fb1a1d28ae32e863c94530ebc8338f80944f188c613470b8e16177a512c4b52025283e1e284b5141d288e1e283ae94430f347e84a1f8a3a38b250ec131007d286e35583c521f51b961e18fe10dc916762f6859d200528661438388942f13441d94a158caa18fa509cf5d0e391de628e8779095d1d4e3a98a0c9423007c507c39d1d8a283626883b0941312d426883c3003e3b1a098c131026a14340214a0789fa1322502c5930b32139a4fcc07500f215540c049f582e603c24f9c4171f3527c6147829500f127be03a8f4d00f527b61f2804493d70cdc11e49e98a0613fc078806300811e860ea85e10e171e8438549e787863f424f2c3c51f11278e20b89a893c3053c4e949df86d618fa4edc35b0711266e214899a93af0f7c02049d3866606024e8c41121d2417a4e7c21103d927365fc8bfd088a2fda4e5c28701952726344863e938f147420349c5882243cc20649c387c2136c1dc49c18a8a153420749bf87860ec24ddc11f006926ce12381e2935f191c82e49ab87ca0ee24d4c51d1c5d269e20b8c2e93470eb420449a183f20f0c75e499f8586190a4cdc42f0b45266683d8410932f0a2413141c58d2e) (ReplayFast.packedGroup 6 0x2a8488246bf95421afa8a0caa12281447e550911ea1672a848594fa995423ea24e2caa1138911a6550846893372a844cd44bb954212ea11bcaa1046d42f655090bca0f72a8483d470d95421c32837caa120dd4186550906088572a842154855954221527b2caa11ec93d2e5508f4a9e072a847814efb95423bea74acaa11d2915f6550857c8e8b2a843a245a39542168a1c4caa10711456e1ea84270749173631485cca2b30b7c72b5157888e10128aac4c71ef11a6606886988d8f1b1c04550c7a18e00ca8a9c413135145462258408a29f00840e94dfd896237f28a6c01d1e29452e0e48ef6a2930b046af4aa9899628ba115d0d504552a865508aa8a28f055418b514589863cfc7e985a2898712f426185a2a287155c0c24305860a0a2c1154f498a0e3d228a0d13f1d2e0da41c4513f83da0a1474b40eb8a1203aa1dac4ff076944f614880cc981b303c6098445181944ee27e854f0b4544e61bb8375058144de1b28119035944d62b58691050217947465133823206ba09ac2ff01ce04d2157c2e305320aba36ac4f7005e16cc36a80aca263168c237850f20b944be20085330e8244b63c6852087a70eb41e9512b875a114a894c04b0019051e0a381b08403080438fc71f0fb1449e0e482de94330d8c50c5125893a10da43cc28d04751ca6253851e85631f9439482b090ef21dc43c800ca22b0e94264502186660c5a55ac06f22292a6e1d69020950f2a6c54382a71569448e24e806f0aaa10ea0a2c51d0289443e251910ea243155c319511f867a0e24145911e9fb70a2c7ed511f851a00fa553ca9f154d4476010869e9f3b0f6c8144a9f8c462a7a791c3390309279e01089e693b70d540cd46bf85ee276a12ec25d214d00d635f874d006a0e7408f84b101e51c6679181fb0e323e72720c01303ee3902075c0eb0269441e4e09106a23712542fc8fd8a2270c6c88951198aae060a88bc551030144562aa8182a2270bac39c51118afe02540d6510f852a0322886c36305120e22836c65720d9441e27e89d0a20b151427e85710b45440624b83b6a1ff18b419d82c0a1f7106420350f382f6156286dc5cb0b8a0a4c74c4ecd8c5e18b4321833905ee3b32867c1c9213334c46a7507f8af219b282fc2fd0602172a812c8f511fa0eb44814fd587ba3eac2e24fcf8c46353a7e2c42d07493ed647588b70bae23ba7aec1c900193c761288d749dbb15fc23b4ea9830e0232736c2bf03b52ac600d8ab093d313f44f44a0f803e283a0e2c1bd038908b634b822c8d731a4435c4e2f802241fa3e5c6930f952e0600d8b80870f12041c3439980a20e621cbc051072d385605880429c230e34702462185261882675c38d1ca5334e145833f0481323e198831698ab127c7d94ab7871e2a460e48e6c951f08540f64a43843a076a51ec24307ca33c231dc65120b9118e02784630c751dde1c78edc8cff19fc67543958eee0e543118a59096a407c669905f1d52296400f800b0012394c52184451c222ada4f6c9ed0ef11dde31183950eee12d468747778eee28f400f905f18a928f631183951a1d278e17e863093473a7c78e83ae8eef188c1ca8777147a278c00f89a293c7002c0048fcf0b51268e7ae84b50a3a0e74355877b0ed2268c25747799c021c4c1d78fc503c50e563118779003e0e5482f8e2f203e3ca4268800b0012394c36f8dff0eaa1d947e48417191d1de61ca862320be1de426890670b9e2a3c50483950c46417c3bc84d120ce173c54784b513c52a3e7178a8f0dbd278e82f8623072a278c5488db71f6a370a548c77914220ef450780d720ce173c268905f0c4603e41c88a911e2a3e8c2228dc695232d24328818b2132172c149861d05fa40924f1ce2f1f6a323a3bcd05f0c460e5480f8f291b5612d47da8db08733174c7ea43978ba62a421cad0670ba61de44f184d10c4635b41ca83970732271e5068e15138d278e31185dc8ef3278c83386230ef2433a86bc651042a172a3bcc4d113521de41c98752a19f174c6b649e3a0ce174c80f86230eee278c6d547778c46407c6d845dda03e35aa2dac6090bba16d21cac51d095e1dd43bb8e010eca0ec41ca89c6a19b188c6b84cf98e5e0c42669ccf901a6334a861c4fd0c8542ce0ed81dd040e08da851c2d904b63a5a5c9cb9301a22e0a84cc6510f6e2cc4282859f2103062c83bc5cb20d70a4c30e505b80361aaa82ac6510c5940962cf84a32049414e2228a1e9c7f14742228e3ea03f3d643378d729fcf112c50f4e259c4a1a7a7e7c5d31b71102628e840899ff0a440654c8f99fe03446474cfd991a034467e4fc583e23f3a7cec01f203d3566319862f138235627bbc04500820a4411249ed8c0e17b2085c6a71c61041e090810681c7038c4d5821d021627b27b6c4c90c651f1627d87c49eb319bc7aac6231b293d0e3c184d69e6f033c0698f6c9ab3141c2644d3d851a27aa337d05f0cdd1c2e38581d08bbb3e742ee4d318c46354a337cd310cde35b2698c6230cde362a695c74f0ed23cda598c65116621eda689c73709ad343e66280cf18ed342e5ec80d117e919be20b866f00423e6a084c18902121a9231dc3b70c760eea535c2a114d533c6328818b0b960a4c7c246df9922034468041098dbe0422675c6510c7d32d68358f549607188c6ac4abf8c123d6253ace51033a1ade35b87f89333)) (q (ReplayFast.packedGroup 6 0x156429288c30b32148c8bc8eb88b330cdc33d852511aa2604425832d0de622f402e88c911861694002807b0c5a0c042cd85990a5e199c11487e50fd21d6c37c816f02e204f45da80d701b621bc2ea916f104e2344751861d0f0204e408785bd0bea008c46688bf118e327e1d683d08a4b0cdc33d8005130201ec02e855907521494434895700be2ed42918b9d975a105c5d847219736105c5ce45258de63504492898110b214bc02e867b0ab233dc195862d0b36166429282290fbe1fa439086f92072175c4a98c9f02de05c409e80d7073a21f48b787b921423a8c30e891100fe16fc2f185f7068e2284470827704a540e66ca8dcf8c4635ca6a0c3370cf600144c0807b00ba15641d485db0a4634f675c916a99ef169433347eb8bb61eba379c32f066e19ec02e89810ab2166c3318525062e0de41af835d0de6235442588d710de22dc11487df1d12059c2f185e70c3a2342379c32f0cf601744c085590a4a0c5c1ae8379068a39c42918009038e18b418082c101e20cdc002807b0752166c3798c9f1d7221644ab891111c206e4194879300b21a4c13787eb101e3cb406682e5006e228264fc1c722e91bce197867b00ba26042ac8525062e0d7c1bc83450cc6071c31683010582035c19b800500f6166c297916b22da0ca40b886f30df23a243f48c9f0452255a64fc5d90bb6261c4c7888d0c3a15bc2f18e50930319ec02e862d060216940e383390a960b040bb87cb062e0d8433247cb8b4a19aa3d0c85d072621623bfcb95046a33da3a6c03d1d3110be464805f12990e764a680db1065016602b805911850cde0e383370aa6155c3a64337866e01740e3862d06020b044c08513073a43cc69b439d838e27ac69e81b9193e01740e383370c5a0c0416080090aaa03c4209898101ae1dfc11782a10b3616642c9852f0b4a0a34141828b1a6e3cfc21787cb1b9e35040218e63201e40e44b789870f421a5c247846f02ca0e742ff4dcfa07220726a0c05d0efe071c19b862d06020b0406b8981193e34f41468283051634dc3e581b9082608bc81c805d1e7e0a842cd852f12de261c34b848f02ca25e46a087a191de261c2d281c70c02259471380850bd2302c61d80210f411f2e79f81b90a5e16943e5896f130e20744778697091e05944bc90ad1b9e18044b28e27010a17a462850ad916620744c389470086172401785b116d9373e2cd8d4182c60ed269ec555193e2194434869300ba21740e383370c5a0c0416089810a26035c297823f00e21ff40de848f02ca217c2d286350cc9327e0e3828f13d526064c08c9f0aaa151c4304c9f838e0cdc02e862d06020b0469b817b03a926060e3833700ba18b418082c101ae057c64f89810a8e075469bc1c7047d327e81c877f838e015411f439d8c6a25e20b2c55d094e13ac3bf879480bb071c0b2839d00aa08fc02e439d873a15442a681c722ce1d360ea823e8db3157c23e912e873b15442a6916b03ab00140e380771a7a01ea0b2c59b0b2612ea02ec1650a9a230c8b38d41038e169400289c10a9a459c0b288c31a6e1544425805d09620a846e781d50e1e1b643a6839d0b4a153c00289c122ce15440b2884b11aa0cb425882a10a5e13143148677193e234c3f280e109ee39dc85651678aa205942a788d50a9a230c2d2800500f615144e0859b0baa2344262916f0c52459c30e917722f3108420e8d78a2ef45dc46a85d511a2233c2d28401118e17d43325177979a188c5dd5175846a45ce5458d1ca2e3188c5d54eb99b1e350620c8d7e9a6f34dc20c8d4082cb16942a291711d7218a4262854f0aa214bc0e382c105fe0594434886710420cac33b87e51cee2a220b2c1c7098a0b0417e8eb922de18a42a7854d000a154403d859b0a5e0ca48b9916b00be25540b288a10b5616bc7518952a2e7255c784c05f22d53ae6262916f0c52153c2a685510b3614bc0e3916d065245cc4ab898b00be17644c38ea30b563c2419782c106ee0b8417f8317108204ec27d816f1d721932784c5450b4a3c228b9c54d0a9e15448b68329098a45bc31485a50a8a166c29785db0bae25544a98ea30b5605948b8c32f1e1105960e382c105c20bfc41984fb02c945be0e38380a2db21a42ed8858a2d72f3c3118bc0a2cf166c2c984bb0752154c31647918f2205b445e813b1d570d7c75549f589b242a40e481c70772142c1f18227112218c432183b90a1a209c28588d305ea0f8c1dd90a909d216542cf800905ee459c07c811706ca27d4401802b22d3049437587d7151127d600481c7012a06c406580c706fe27d4160516783920b7c1b3863ca2cb0bcc2d7864ca2c70a040565111877643bc2b985a28423033c0948116841b08341088388a203155c1a0818093d312441f2c3e7074901961c681c7031a0874071806502b30f9402140638afe025424b91110362033c1bc83650196032476a812902b2018c4f480f1098a168a0acc4970196032488084970192033c065812908ee11c42e8915f220a03c426e8158a20304a4067910102f6131407851619052193c476515fa20e103c03780f0a20304a426d85a307be44044eb44638ba6118a8aece3d03c52a96249849f0fc124e649b89390b512a865508aa494332a8450c44c39542130a89dcaa122754436550910ca28b2a848a251079542441a4e8caa113a144c65509130a20b) (ReplayFast.packedGroup 6 0x5ba2b6c3510ada06728e5c35b20dd3cae24684f9005a0bb406c8ee68f8f42e43e39162800f001c79551c98d22179c2438eb09d9706e42a18ff30f251e7627983930f392ad61a08ab48b1716b4765858aa38f0bbc32651c58ace3ac28e1c6570b4533b61a5819a94cf0eb426b477f8efe33b2500c08104e602b24feca67140227ec29889fc940314cc29c8a0094cf14f42a0853714cd470607d82e702494426253855d221124be09e8569125d0c1e183850f1cc5221e443875b07a146fe1af81b298672f6c61984b5187946f608691bb8b0206ba8dcc04708f20cf403b51b7890e182a895c5652255458e24791629a3334646c38235175d35061768d40a36b123417690168747104c2ed839307462f1a8d9c019046a1074304870aa36307ac0f681db03b22a861b18aa090ab10b442a51af802a006c56451ad8a16124c2d151ab83c22362634d17b18d21fea343c843104e208c34883530d0e0c8c13b81b71d1546a613f827711a1469e47189610bce259a8d2c5a5000a10444af9185213d468e00481150af604628d0c91303c2238a8cfd1371059467626f83baa1a31fdc38190d09db33b640ce519b807e12840225199806245ec46f84a30bd2250a8cbc835006224ea8cac829005620126b3cd6703fa34528bac82d22ea00ac25088088c23169430885fc95bb200401f88a5104a22640048005022a21b404e80fb01062b728c9c49709264646400918f805a22728c6c8a1115e200400280791122016c2ec8ad8a3170a9c5924aff8392071c5858aff03f22c02660c1fd1981462649d84a1102128b651681f703fa355a634c02f1061317662e81fb18d1461e2098005038e08bc0e6805b0bb601e45d151859232241414c892c964307e4590517d838e45f28c1cb4507862d1a8c0c1f916560f0c596517f83f22bc251acb1f146a2c728becb29163545ee0158031101945e62bc86649a4f349c6968b2983922ca2844cd2d168a2d1c1e18b4c9a5b42241e683cf1b3d349e0e38b1b1a4e0f346964b29965207e45a651779126073445b5175913200c44875171918e0eb4466516da2da245c07d888299bf002408a83b7074a20b44188833106e20e441a882307260eb40808cdea2db03f407f8874a2d7337c67183cf160d459e42b885f075a216a06ec0dd01b2217289bc82503c220a2890c1990d6f1adc34250f38d2e09fc39c50518ad215bc4bd40e7838e039c1605039a2de07240e3913904c940ce14282629ab3170c1134d3d891214fc05586771d7e1b3263dc05d000a01dc0b9852c825b071c0e4822700ba001401b8303025a08942d1828b092201e2562c22711292a768288daa93ab037c06e88208f9700142d28429081a125c03b459b8b3622e22c9c1c705fe43fa2acc009000a24b409f88768aaf126424d85c48aa707240e38c5d18c62bbc63483cf03f622722a8c1c707ee15242a88b1d163e0f0c2a745518392071c2a481fb1a220f3c2a7c9450b5e250a2a4c8af116216b444e45458082071c41f8831104a16cc592802f0ff514be1458e98898b071c4f5823d067e18ba180c963075a25120bdd1370361017602e81c71a2e071c2cc805d898a0c040bd805d000a16940e385530a92153c2ac88f9081e0ea411f88b9046a2e72262c30100ba131454e88f8898b01742a2830180ba155c31984c50aae164c3e58301054e0a940bd805d0a5e18cc26084b10aa231e463e8021082e41144ab903310b1242e4ea816c8aaf1f2c18082a702f6017400485530a9e155c2ac80f5066e2e123e5c301054e017400480050b4a1f2c2a985490a9e155c20780f518f51f2e18082a700ba00142d287cb138218ca3e5c05d158a31ea2c9c05d15390c0600285a50602164c2a98549081e35b22a2c17b038e242c2ea85db120e22e4147823d06621f2c2a28632860305ec69e830117560cde11a841d10a50c0669e80050b4a071c2ac83010a8a154403d8077051a0cdc11e4559800a071c2ab807b00ee0cfc2ac4d3d80ba154c54e459b9192037c42545939a7a035c02e859b0b2600142d28633097635646b64d3d80ba18cc2628c768a470084701417b8a4613140bd4a638c4631f20bdca6302f5148e0bd852314c7298c6b9452380ba002489080f482f7017400480050b4a148c81c80f502f615542a588f90752103c69e503980ba148c47f86330aa632041d48d95096a35fa291c05d000a15342a785510a8a23e442787cb0a4622e403d8f088a471694198866506c2148a6a0c0dd024d2a762a6863293030cfc3c8c1c7051e08f2291c3170276148a379c005038e0cc469b80770ab30a3411e445188fa1004228452583920a0c132452380ba23e4485832d0a5e1f8c3c988b90fd234dc37c805502dd0cde198866a860318cc02ec6f30ab2148c2d28a9d065e19ec02e862d0602151c3328361071214944c08337000a433c6a08bb300ea365414a8291017a1e440fb8b3e9a83373c2ac9171219e1bcc02e89810cf618b418085230b4a2a7419785470cca0d841c48525066e001403a8295052202f43c881f719ef188c59b47919166175c45746f3838e45ca2acc525038e15648b945998c4634722acc2352071149619b867b11aa2604425832d0a46151c467805d0c5a0c042978009000a16940e38a9d0cca08a419783610fd20b0418b86f901ae1e440aa4523930219ec19b805d0752)))) (q (q (q (ReplayFast.packedGroup 6 0x42223cfc465071a0e2c32983f30c4e23dc79a81db113e3a8c1478289052a23040f58043039a347c68681fb16311c8614a8ea28e0b359c68844678d223ac2232c6271496195402e80090392079c7a486250b4603cc34584650af61914086836505bd119632a80091e9201742d1862501ea1a2c2ad80f301ae169430c84670e420fcc38288ff121a23d44398691036e1e7447c843508ca4272390c05d0b46119c2d283a91d363edc1fd909d06f204a477d91271cad1c1602e85a308ce1a2c312855b07e634ec83485770ae6119421a86450bc60d040e381c90caa07fc4c080050b4a3a8c3368379052a1a744f88317008603e409d87050d021db458b879f119e254440b872112812c5e0e481c7127a1cf446446818fe21bf4340888f11e242d440f479f8a62071c3b6878d0a3e129c466894f127e2054390c1cd00b61c843cf4705916a229c4558a47115a21b44498357094e1c1256ec90d11fa21cc48288d894eb45dc0e6886f11ae231c482c35514e9079e52581e700ba1fe6329868b0b451cf60e68d1083cf292c0f386530e7a191408f81c900ba00242d285a31d460a24838869c8f7307240e3917b15dd1cf602e85010b4615dc69d46b781b2036c47f4687823e464456e41e794960174343850f0f02168c27181e68d0f292c0e381c90caa07fc4c0882b104e20940e6868705120a5435b803f104a01740e481c70c8a467c3298b170b463a746344687949620ac0e381c90caa07fc41282eb1302017430f85e30e7a1ee4322882d0ca6168c2bb857b0d0e20d23dcc8430c7235042b388388e7b292c35b873780ba468c38dc6530b451ade31c81e683ff0a4c11241e78c8a260432a805d0ca618942d1855b1a8203e475182950512079c403890311fe243441588d909d61ee41ab8873216a29d437f88fd0f0e15cc26a84a71209079e751828905260a5413680f900ba168c2ad8981000a071c0f388d7116a23c440f88430646073417581bd0f72026c4478355216a020437d8a7b0e71079e3488ea305260a5413680f900ba168c2ad82c313021fe48bb88b711ce224c472880510520c8c27582eb037a1ee409c88710046010c1ac83bd06e61cf435b87370e36067426b81ff0106079a3fcc6911d460a5413680f900ba168c2ad8981000a071c1ab917f0f7204e40118aa70136424c17586b724320c8c0e692171e5a1c6c3fc81ff1ca20944600521990de42d4401509385260a541bf826d11224864400886d0e02020435980ad0152122402a80571142424c4245219852a0a4c40090b510d945fe004805d0b461694838c11720e218626a0c6550392071c3c091270d3a20ac4218827068a0d8c1b2861f044a1a4419188291046178c412826f036e39441758e8a9a77169484e86189a232bec51a83cf078a34ea526c27704e2293227ac4f51a812bee58e8d3503f63442577cafb22fe2bba7fbc3930a720c2a569cac915ae2b440fc83c315963fdc569479d890a14e43ce52178d220d5c39e4e8d8d223a324dac4f309f226d290ac04302710aae24284f30a721e741558742960b0f0c582521383ee07e45a0521184a22f9a6b3cfef1ace2cd27f7c1f703f22dba522d09f1a5a28b45224a4b9ca61862524c691069a3fbc8894a47948e14cc29c8a4a948f29242988a46a41f073415651c58d224712906c40d0a4e46b2786c5970b3e139a762cf0d1d8a26fa905c49b0b4521562e98854a4132cec1c88b19219e07245a0822707ee07e41e1889ca40f19440c585cb0526088a902c4e505ba1912182c2bf0e6a39b41828630a40705cc077419184f206421c0c3810d7d0c2e27a830aa4030f542d151ff8926128404e51fd9d36062c24d84baa3f7116420649e987720edc4f490c2a3f307c47124115825204528e3c3bd205105160dc81b70289429e52f86429397125c4e54f0f8d3e1b7408246db8d761b6a38fc5cf0fc218141448f0e840716cc27b91c70e3e080a12dc25b214d47de1c6904aa3eb2ba43118ae4a3e700548f8cb3723df188c59f51ed889a268a7c6c0471f1947ae8f5801f002a188c57a4af795ee007c00d8015158d2bde8f68af7001e2e228f6c01700222b42649d1eb16ae004464951eb803e005457c51e9883a385a789cf1320f13a3e2cf8e8ea3cf1d5c3b38e4ea3cb061c265811c90c70c6c14c88630e620c3a8f1c27706460dca771c2790a86064235fc32f0d7d19e6349847d1dc50ac62b984910b45037e33c80df0561430e2bb8f648a9b26ac7bc8a0b048613f42a6857713d2168a7c5c50721853d7e20c8f5e8cb3196425f8f8aa3c33d9c7b883d923af15dc8eb51df82ba055419990929397025c4e551cda39a078a8eec2910189476e34485cf0fc2427430a8fb6a3b3195416a8642a3af0e9474d84910985411e2e98ff69f5b411c1fe4f57a14e0b5c1b481149a0b34141e18fac9a0b3d5c68251d582aa46fc0ad5015882e40528e9c445082e3f8a8e8c17f01e1473e28180f0a39b0214019457d877643bc2be51bb86da46ea2a5d1010302152c3345165821a06ca895c29305f20e220c8cef300ae0642805c68920153eee75f8228859f0b940f082ce940312345004f6b88fe44aa76cc0950f4508062d7820122c929d62b780870bd629d2722c387010e0d5476c456189023eea229c4810bd20e1c722845286a715841a986851ed619320b7c543065a) (ReplayFast.packedGroup 6 0x18f41d186510661185627984ed12d1156602e81c920161f841318573089f117c2d143a38c7a19542d286670cca19141ad83c90012449c08b80f920820e8a1e4cc8f029e1bca1d1c3bd07720e942d286650cce0e8c82884b3089e13b44bc88cd0bb6372c1e48dd4896725644ab835902ce1fc43fb8ebf0e0608a40cc885902764082227c05d091214e429f846712de03a44f043a3877a0e94437888d1106223c43e85db09da159c55e8740866318f432286550b4a199c1ad83bd0772072400281c707460e241128ead0d7e0c64198807b089e119c1e0848910de21144468d1900be176c1e18bd0891312140db90510d72235c4c785db0e810f061de83b9038e0f042768d191199119e29f854110d1113e43e8959114223e446181b720a20d6417582771d190e8e31e80090c8a19542d2866706b6449c08b850f077a0e94332805d000a0dfc18b813b073214a40a785a308f6185480586f3050e0a1403c80432092035c1d1880f114200bc84443a3877a06d48568b2b0f5e41443fe885f0a7e1a4c7988670836b10845ce4191883e1a241d1905d0caa06441dc83a90cfa189c259846720160a14021844f0cc212245ac81b5129a21f4407895912a213cc24685310d71122645088a7133a291c45588b5090a1562227d05d08ce402c142826d0d120ea4244844f16b21214453899d115622d429c855989e64712259c6890b4a0e241b18fc120151226344905d04da119c80581b5050a113a233c61508c9113e43e894f12b2249445088f9036e15a4524441f83220ee41d4800900ba071c233841f0d161a3431b86310c5a0bdc515867d0cbe449c16081170422035c09580e70b4627f423d844f127a203449f8945128206f434a8164889f0014004815d1a0a1e842ac8141027a221220fc3b90746107c24489691102253444f897109da15a480681b50d721fd430c8495082a1dcc227895a89130e4c27984b310fa253c4078959036e228a20fcdf5078637820dac485072625a4409888112d625c427681bd0ad240348e287f5083e1f0c0da44679ba6188c6d443a3926e24f4406887b127e252429c81bd091215a4275846683230ee4004805d023a395c32286430d161a3432985a307460644487887b127e040471543a38caa002408e81c9038e07fc24a8043060e337a0c8c47b0caa0ea400281c7094a14ec0c8823f00ee0cf41c4828b00862d6c5b18a3b16d5064632a83a90012072400281c700f206441d18041008604d4112863306fe197432f815d22310e8e0e481c7074514ee0e481c70046089c1838c69232620920c8c3a90392071c0c880d70f0201041d1c227146a359c8c641918caa07240e383a3060e0644021826d04490e8e004804101e22bf20c8c00500f2195400481c9038e1e0418380f50086189c15e82250a760a1404d826b07320c5c0c888031026207440787fd00be0e8a0c8d0890322212c4ec884d10ca21a442285d700b6020469e41918322016445e886f027a2e5a844c95711863b8c42c5073903216b440d4d5b8d2e1a544c24b59838e07246888b5903fa07dc6ad4b598392071c8348b58a0e300142d2847721be09aa66fc0430012047466f868722da3ba23cfc36b0f3d41a68c08a349fc715d41af815103613f5e13f860e9e9317a40428be10f8e304c15f81f718152f862f4808517c1114e1d68452933b06dc0de899c9e6b00c42d88a3994722da258acad702c22c52798cebf11893ba66348afe98bb30d41ca8c4295df2b8459a844d165923de57788f718b93b7e432916710ae213442d85e90b623792760c081189d3ac648c89151d3b14c40b24e93830e132c8b6810110593506435884d120a216a595c88d0f5e21124cac56f0f391d0634984850a7e1d0475f8670918b06f427688c48a8f151c2b885a29327142c1f9499194060b023d2c7a5132a264404389928e4f151c2b9872695f700c457d8b5903f22caa0b4c16909f6048e76f81229a674154774818a9a1b0fb474d8509008127fe80782dd207e170c4ff42d385b20b4c1c44c738cb63bda55dd0c3077103ae17f80ea8f9316c43e44ab983920e347ac800c8e330b2438c41e9850a0d8c0f44a698ca24104525cfd70c85280e0b98e9293ff1394321443b8c463072165c67b087500ce00981fb079a134450686ad0ea20b2c16286bb0e0e1e640198f3103a616e413c8ec1064643f2215c42b075127a61ec89e893f70944223860923da392478349a582520102480c4411fc50e7e361874700c20e7c0af90e091f70da483948f783ee07f463948cb8fe61e1c26b411b8236046406981b0918b12343a0444f875a11fc22748c1875a45aa454ce970449228e24691c48a77228c454853b0a7a27fa454c8a313f6150c53448a38a7214fc2a08a02913f121424489a486270c4c3334897812642523cfc35d0ccd1c860de86b488cb194c232867b0b451196232838b0ca63cd41c683f30f3e1c84021479f88ca0e3c1c590af0c4a231479a8ab30f3e189c0ee838d113e232c44b88c11469225e2ad838b112e188c5ab489787160e340fe83cd1152225c4518ab915760a9c3ce48cb8c463742462c6531e6a1e7c232838d07160fcc3138ab303ba23dc4628ea305120a540f580431a21231647b88c5039a24041c988fa918b232c1c988c491ef22a41c988a291830e2c1c683cd079e34ca44fc38b071a)) (q (ReplayFast.packedGroup 6 0x16ac2df8387111102a62d286050caa07240e3905101523a6411280230b56170c2df8681033a40343f987f50eb61f0c14e88e3127625842458518853b150447388df09da11fc1e9419da0a225ec4b388f1129226240438452815341440db85a50c0a189c198897b126a259c48688b511e20c6c1758271010e0a748898f2d06e61bec3af86d319da067409d813d01fa21ac421910121ee0c1c0748055004625c4054881f00722ad44a48c9f12b10a7614e8a7c866306dc348900d1d120cc42a0827684ff0a8c39c427791b2224c398827f04ee23ac4c088b68a83021c2f58c228663249c47e88a511c609c4889415f81be198431e86270caa19140e4912701f2057c19881b720a215042c3869106b240343fb8e890e06067403f871f04ce350456e8341071209b43988905124e444c452473191ba444c4494587800a071c49a8967121a21ac45a834b06360d04175856b1302443447880a314ea021c600456b92ce06dc0e487e1131243cc37d819d00fe021c13388f08a830cc406f863d0caa1914002854112ce21ac1a0838922560a143f0868111e2028c0438c228a8341443228655224e03e40e481c709120d64806813b0fee1c0c0ce807f1d5e350488082110a53194411343318c7a037c31386550c8a002400288771106223c422887f10e60d342b383410d0a0e24744833110da44ac14282910fc2028c34088710ffe0214611433184da1a441a68aa722250c7e0e481c71ab1057e00486450c7a1954893811701f2037c3308627000a057c19885290ad6159c18f854110ee0d3434287f50d66161c34dc62501e915060e48359201a04f43fb89270e0624140ce88dd00fe1c7c133431f81f215ac2b383310012045c1dd863d0c8a00142448877063e0d3434287f10fea3934359858701ae08440b685410a7a21f434d88808b0f21fc0e4800520921cec011803910da1ffc04e848304fa1c7c13380ad010a21c2294c0df0c7a25ec44785290b0b13ac2acc62512e114a63308935027a0d2c18f86450c7a195489380f912f615a40cc86fd0e620c3c37f87870c461352198c33112f6223c49a8967129215a41a5813d075a13b40cc84d70f0e1bfa198c5590ad60cc4491852910f515ae441892b0a5304f4244433180120014276833110ee21fc1a683ad11961a12198c4ed0912403409e87f3124e1e1c53340df8c7a1954322805d00121694333866506b6449c07c81170a1e0cc415883bb01be053c29485590b0a15ac4a38979111a259427683ad119640322c2c84510be15648b38857201a13b4465414f829e40822acc5850ab115ae06f805d0b4a199431e80090c8a1954333835b224e045c287833105620eec0af85430a521d042acc5870ace15ac2ac893e8e8318f42d286670cca19141ad80090caa449c08b850f0662017415883bb02be14a42a181b901be1a4407c8741201a3eec3f84741910621fc39f887a8a53017415884991e0614a42938317191e0dfc197874113260e843194741893201740e480050b7a1f8413290e7086a028c1d08f7913dd037e02e85a50cca18f400486450caa199c1ad9127022e143c19882b1077603e44bd888f131e259c2b481b70d261d0418b8c8f06fe0c64197833311ae243443585430e7e252424c874d116a0bac0e687a101be25c41d0904113251e862eb89890b7a3eda39fc4ed075a11fc39f47418d26017415889670a52053c78185a310d6252423d854309da0eb439fcf430e7d0cc6322863d0caa1694333835b224e03e433283c906620dfc18b813b029e1cf43d0848911ae21ac3f1898e8e7b21f44ac8489a0a20d6489043318662178c2d2863d0caa199c332864506b60f240049127022e143c02e81c90d7e09943a086810ae6168c8d690ef092e194424444b38bb2176c4c34489874a07240e3822500861c1424485e712b212cc486448989122382382c1c9038e22bc4a188d10e7a241a340d1a71ff217ac2f489888ab3257443f896709da1ae2259c8b511ae263c8c3881e8913224c46c88b7100a461c47743fd98a22dfc2108c3a87831ffc40f890523110e8e05284970942462443d8949120a237a198c63d0b4a199c322835b0caa449c07c866507920cc42448009022e143c0e48005074641041fe83c1062e0dfc2ac8ea3092a128c04e871e8783017409d8529029e168c55290ef074a0f0488a43fd80120d6c8938117038e0ea4319832f0702039c18b821102760ff41e043a387460ea41d2863d0b4a199c322835b0caa449c07c86650792122400481170a1e01740e480052082131c832904913c20fa401c84670b46156c2b98529013a0c5c13383190d023afc33a886911aa261c40e896511de017c2ec80850be50e8e31e85a50cce19141ad8655224e03e433283c90662122400481170a1e01740e3904107460c5c09d8529029e168c87783c107023db21e0c0d704220fdc45f89470fd6215a1d1c05d000a0cbc199863300f6132410883fd07ee22fc4a3885700be176c5ea43318c7a002432286550b4a199c1ad9127022e143c07c8665066241041d183c1091321f482884b287830f240028705062e04ec0a7807b08ce0f0424487a190de22343f188448e0b0ef41dc83a500ba072400281c706fe0cbc19982250c6601ec233911507821224108870510d91d0602e80050b4a3d2c30e8f850b2e19c6206852c8663) (ReplayFast.packedGroup 6 0x11ec16181c9000a091c13381e904ca0a1c144807f23fe0274455826d102a25d449f844105e61b5427b802f1e2208020cac41f219d04f6002830c826b02a400480a1023a0d9c08b82fb0d1203ec47382110c6e25dc07c8883038e04d44958195027604f442f81c1a2023b320cad0cf06aa071c0ca890305820ce418c833b10be0c444bc81c1045106561aa8695036e0bbc18d83110e661cbc38187390492065209ac1c70cbe0e0431740fb83920e8c13240a1910602a402e813512560284345868d0d12449c48b864306e603ec41c850f060e168c14f82c5219d0c3605c809a858b220c1a581b7000a0b1418680c30746026c473841f9e3a3052186cd751546072473982650632239c186824b1ec50e8e06181c9000a099c14291ff00850dce662813512560284054868d224e0a7c48b4357838e0ce476882c0814319540508a5d120502861ab88390caa25dc34a838306ee220c09a892b069602a40e4831b06c20be434488ab04ca239c13880a10b5616bc2d98975211e24fa1b0c6550c850d5e32a834d85f6190a152c65d0c5d0a760048005065e039c8a341358662220c05483610cc625cc152865f039204d44cf89170d3a0a7209ad0cf0012001432a9127122e45b4164883919e6143c3c08155026a03a4319433198e23322152c13b027e0c5c199885e853b1afc317427799f21ce20ccc009022e065e09581918a12143c0afc5930c6104b625185fc81bf26042ff40a980120014322863d0caa037c054812d1106223c2b3869102be220427581910cc221dc1a686850fee194c2b9805d0562168c43e847b092e14e439087fe832313ac44785670b4a19b4442833506b60c5c29884a7224e04ec28f80f922061e3a0afc0df0c4a18f2096c0a901be18f432a864500ba00240968363224e03e408b850f032e06440cc85730b46057c31289710a5a04ec24441998c8a18f432a80df015204b40048363224e045c2878197032203e42d2866d066a0c5c09d84890ab1065e1b1912701f201742d2847b0b4615cc3368335062e2864886813b09122624247881e8323191431e8655025a0d8c89380f9036e037c2d281910cda0cd418b910d027612244bd8983131213ac298869722110646004863d0c8a19540968363224e045c28780f920a206dc05480df00ba19842b982b10b4612540af852d0276122439e897b126a262429c84eb06961a5c802415f8392115c22c8266825b037c33e90510152037c31e86550c8a0024002815f032204b4330835b062e449c1c4813b02aa03e408b826d053a12244c188f1116a0d5489582910332262404d881f0dfa1c041358081091e1e3435983ff0156148402a853121f225c2096c1910c7a037c054815f00ba00142d2866d0ae646b41dc86530b460ac424a8497013609ac295862504ee194405485a50cda15cc02e85a3092a11ec158863d235a037c32a86450012065c07c811705b60e24145812d22320a944bd89351312235c4ac897110d613ac34b892e854b12241528929027a2172152c2a50d720bae2758615127d0a9629e853910b109de82881b7113622d44558893113a229c45788a1069613b429c91c8832f125c24a86550392071c34e853b044a08f4021918c832302a406f863d0caa191402e81c90b4a064407c82df06b619b42b98197092a470c2324197815218f402e85a50c8a072432a819101f20b7c1ad866d0ae646b41dc83450d3a07c406f815f20a206dc0e386270b92065c24884970c4a0e94021841f054a08f4348900d0e0a3a242f38276832f18f402e85a50cda15cc38d41918c7a037c054815f0c4e1954322805d000a169414e819100fe026c24b90410ca611942d181970ae619b20cbd051036e0d6c18b838902760a342448197121a23c44c488d70e060bac1aa869723c5057e0af900a853b414405480df0c7a191402e85a507560ee48d685730cda0d6c18b813b091225ec478835503321bfc3c3858509ad064631e80df0152057c0f89051036e189c02e80050b4a09ac14e840f20e2198490684970b92010c31282a50d220d6480681910fee3a243818277216a179c40c42a5874a25644a4897105470e4c5ac429da0a206dc05481c70c7a037c3138645001200142d2840b0cda0d6c18b813b02aa122448688f113120bac1aa869703321c0c8f188d704ff01cc11f415f892a194423240a9838e18f406f86270caa191402e8009000a16941dd80a90cda160c208833506b60c5c893813b01f2045c28785a3053a1814051815f15ba06dc828848912ce23c484f8355010e066437d870304fe22d417582a31302235c53a8a7b23c50a8e175896711e2021c1aa85a50c0a071c340856b054a302a13fc5a50c0a0d6c1c4826d038e472c89588d70d020c8c540827f1815057e00280a30b4a18141ad912701f20e2420883bb038e2214441888f10fe21cc2ae887102be427c1ab85eb10da472c895829110de22243ff8323037a021489a82a318150a760e480051432443404e819d8fc2099a0afc87f111e11ec13681c9000a16940e38605014621c41ab85eb0d0a1fd435987c302be1ffc04280ad181607dc609415f852a0e8c6fc8888815318f406f86270c8a0024002866102be0d141ba837905b60d8c05180a910ee220c447887f10e621c42b386850bd61fd43e1819d10da09c45538a48833b19540e481c7044a))) (q (q (ReplayFast.packedGroup 6 0x4fc021849309320fc42c3840d053e164c1a184c90a7a2f8c0fc8bf08a7b021c0418804899332f42238be48687072440888e3234202045f2413f822e03f409a80a121de02a4344863702021a342ac84d323361e0406b80fb0caa07240e384a1093a125c06180bf0b9213241c4867d057a18cc11f80e90686150433181b90a7a0a7c2c99025027e0eb48b891a1039a32ba09fc5a51282251c49c88bf027e1faa2c9c1c9038e32ec65981f919c514f644e88af114a228434b84670e7d134e18384d30942127424b85c9074a092444e88c11149134e0e480050b4a134c8ff84930932099c20685870b2616fc29e802b232a20442f488188a7b07245808b070a7a2c222dfc1c9233e1e945f245938392071c6618cb903ee2c322c3c1c904ce21b440088af114a224c2f4808317e5134e2e48ee9104a200444e84d3005a12445858b07074a2c122acc1c9000a169424a849b0946127c244840d02be0c1c20f84d318d22c045838b09161a14f622291a089a71a1c412441f8caa07240e384d282bf128c32a81c9038e054c77c81fe820302a407e86370d121a3432a8117026a43bc05081c9038e057c183802301f604f420f803d006e0404269c5bf03fd0406080887110f61ffc44484ed09a621fc2f483ad010a3102269c69704e606f423d8009039200142d2849104d621f4874865d0cc6223443b853f0baa0c8433b87e70fd21acc3e186b5015a46dc2698472820311ec00285a5036e15a408088db1236243c404869709da020450086cb0d661dbc3cb851512261244135891121d214fc32e891e8a2b17a47b5441f827a008c23d851502a60a7c08088db1236107c021890f092e13b42d8891307a61f041c3441f839200142d281c70942124c24c88091226103404085e90f8e30341b7c1f918150a7e43a887103c2433a0a9c4a3093e010a07ec117026a43bc05080a90392054c1b7868d0d12190c133912705f20bec186841f233614f407e886d053e1254251849f10fe31a43ff887b075a0214573453da3360c340e48825053e125424d84a3093e20d41d28c690a8a20c41d6918116bd0dbe08b813506de02a228ac899020221b20a9c117026a02a40a9836f853a0dac1b741538392054c08b813501521a343448643224e0be417d830d2336092444990cf2422333a1b7d05d06950d9e24e83a486970724132869d0c850a76002809b092e028a0a9d05d04cd045e09a90ef014202a400480f9023a045c1b382fb0d1218dc0a9829d0b4a0014874836708f600240e481c70cbe05742ac8515092a124c24b826b1ab60e942e2856b00fe026c0f4852504ca03ec03c837f223214f42ae836f069621f443d87ff10de21b42c2c05b0afb00bc569436f8a6e14cc42c434b836e1e543688e7706de0d2c32589328a7b22144968951119e24bc43045158ab20014004815d0b4a43a423d8489014614f4251849f130201e428a888512be250440b8951119e0eb4041805b16f1145600280a309921454445887d10f621fc3ff86950a6606f439f45158ad6145434a89330602050c54b453d89920014004815d0b4a43a423d853d094215f4277897f111624cc476896312aa26140a184010bd234222becd5b000a028c004815d0afa22144af897d102e23a484f85e90106160e3118c4c8afb0014051851510fa21fc44487ff10e210042b9c5e9010a312229ecd5b000a028c264800902ba15ac2b9853d0a2a21f443d887f111221c429984010bd22b0c39f4515836e1454493894b02860d2c29990048a2b06dc28a88dd11c2050c8974573800a028c4bf888b11da14544b145598b4a0014874847b0922126424d849d0aae12242ac856b89de13b44a245599ab6001405184c9001205742b5897f111615644b1456b800a028c264800902ba14f42b5887b10fe22243ff88710b5a0eb40428c3e8ad71564493881111c6258449d8143010216b45fd45598a2a237440281430106273228ac1b706aa021c36889cd0a2e1454621453d910a257c4a0897d0a7a23a22a0cedf10910a762d2866b053a18ba0a9c0a90012047408b8637026a197433181530c5914f62d68e44899315a42b2887e82a7165c02e8009000a071c264852d1d9a054a264cec306f7167c02e80050b4a0dec264451981022f9a143c28704c512260e4800504ca099c143809c88cb017434591c30c8504d6054805d0ff204d2229c1c9038e3dda09ac1350c850f8e02e83e30af909260e48aff08ca09220afce9322da208a09ac0a101520174004813507060b8432a82f905ee0bec08b868b0d12168c0af81990b95057e30f815f053e0664022429f88a60a7a232c1f71981114e90990ce883f21c407e8828853f071c12483a301fa222c14f88888747071c41f883d053f16bc68f42498392071c57f8caf03f632da0afc1c710da209407e8cb1104a2254458815f0a920666282863082bf33641538168826b02a41b3805d0012072416f81170d1618dc2d1812b0a12057a050c0a900ba028434581350332168a09ac0a90012028408e8367022e0bec31b89770d1204d41248373061a0a7c74c4373a19e07240e382271156484c58c81fb1a3d0c362e5849f0b8d0b160e481c7058a07ec0fe8bfe858b07240e38c0903ee304214fc37f11ce220c0e48005038e44ac148828b044e25d440a809b119a155c040894f00f2176402d8b7c8493) (ReplayFast.packedGroup 6 0x2a409d90a100fe02ec0498389057a1c1429488cd118e22fc28a88b68a53017c2eb8ef1126d05c62a1832d0cea1fa437c836d0b3e165c81a81710276035c8509133017204e208bc1f10caa43bc2cf847b000a124424c849d0086045c8d480750b0e1a1c2ea86930a8608a43f387e91d7e1acc37c84cd00ae3bcc05780d7027231a2266c8cd0d6a231a08bc1f10b920db400281c70a4a08fc04f8edf00aa428409d90350a7a261c4b28947123e23bc2f4811682eb169400285290cc643a43218655027a1a24050836d21de167c2cb84cd0922126424e8661013e42843d1811b02763d2c07c826d02de01d4145804302ea035c09c416fa1de11ec0e3823f0d0e161c0dc85d50d26150c0b788cd118e22fc30ac5650e7d05be0e38d1900ae05bc5d845d5838e08fc30d896482df015c0b786f70df21acc3f480ab0f26111c2eb8960899b1954877847b000a071c379807b006e17544078953129e255c42c895110a61a5c2eb80590aba34645e784cd1d95175632a800500f600dc2d290e921de175430a826b00fe1c84425886904f212cc02d832b1a79185632a800500f600dc2d290e9094a170c4528849115a100402c8bb08b87195400481c9000a071c2e1831f044a00f414281190c2900de1b690ef0b2e128424b853f0cee1e8c08d803723b9175640c881d0ffa205c40185d500be2ec43f1851d179d14a6321813d0d120284877805d000a169433585290942124c24c920d00ee1bf639286fd0e37071c11f871b1096216c68c84b300b61b5238dc1c7047e016438d872f91aa259468c84b30da91c6e0e3823f03921c6c03f8267214204ec3f188c7010a22da392c1c7000a01dc11f880f12a6252c4ab885910a6175c02c8d190dab2ec42228bd48a531694335813d0d1243bc0508005038e14a4248849700ee08fc36a807f0e4a203c4a9895710b2214c2eb805917691c960e3800500ee08fc37e872510962764434805b0dfd1c960e3823f0e43016438d88d509662ed238dc1c7047e016419686ff11a217545da46ff84f212cc69e46fd838e08fc40c881d0ffa200c2ea8f088ddb200c01688268dab4284295826a8a53190c32a813d01420db42cb8529093a14fc3d1811b01f21b4c45788ab1142229444e88490d2e159423381b90e7d1b4e0e481c7052200dc111453fa1de071c05d80b9016a3a6411f86768a5343bc050836d0d121984002809f214204ec050800521de0db4344813d0cc2027c3d185970236190c32a81c9038e14a402181290a7e1b46328822484e702bc140827311d514fe02190ef000a09b4145916f00ea14fc0de84c90c361a4c34390350a8608a402b8ebf119a1ad645f856511891a1e0e3884b22ce3462330c1c904ca099c29282851f1a19da294c6430caa02841b6859f0b2e072400281c7013e1e8c08d813901ae14a40ba461b838e25e446a8569128d05d642488b302bf0cb4054413d8d1202841b6859f0b2e002400284950936128c24f861f013e428409d87a30b1a47641c48f4b0cc2190c08d815f083e04e40ba815b0cba186c45588011142229444e8849116613b40de84670279198600284a3092a0db4344861f013e165c31b91650cc1186e0f8868901420db430f858d0c36194418646178b4a22fc49c88570fc6251a2c6c0050946125404f849b093e0e942d2840d21de27c414782930c2e161c0a986770d0a22fc49c893b0b1a237a342c1c7005e48245ac46798b662d0233bc1c711562244452856911391986251849f00823a64186861a8c3f0724144826485ab0db40e4800507060b541328615813e1e8a2f9c05b0bb217ca2dfc1c9038e16fa2f5c1490cd516fe18185938082089a2c7c8d10baa235209ac4a30269163602d8085173a2df22c3c1c7102a200c408880d0ad30eb468c455989de16bc326902d217103fe0048119102a202440087fb01fe092229fc8151012206440e8811101620344018807075a175c14c8db08a7b1ff481a881c86372024403880b055f0c6c1574519861e23321a1c91112a624941a188f8861f234446788c311921a5c2998164826b169424b813501261802157c347055e0a64392872f061d134e2c6858f03dd13264898961124e23f41a1c69703df0d1c431413d8aca19e208bc28103c20b9408b41358392169424b82870c01045e01787c882030b1c87e40fd88a214cc7b440fb88be00142d2809f09461802054c2290a86242a050c0fd0caa045c09a90ef014202a40e4868d0d1218dc080855901f604f40f78321850a09920f7c4970926124423d80050b4a0a7413590e90cba198c0f7888910fa22342ea8ccc83df0d0c26481ef0a3223720f7c569036e2f9c04088df11c223bc276832103dd132628c88ea868715a40db880f101a207440584ed064220640f7c53f0d2e17547f98676827b122414e813d10fe238c4b0869704ea07bc28c881083df244c471834f036e071c0528291231207bc1c484ed004600dc18c883523820b9c869413d89120a7423d81c7027a04fc250829103de22a41c48023006e16ac18c8343010e236c46f882909da0f4c37691c0868721d4438888910460d3c13a85e903760b9c725413f8a7a21c404287fe827b072400285a517d62f945f983ad088a48445f688df0932103207dc13521de045c07e80a90d1a1a2431b81010ab202840e480050b4a071c26980fb027a)) (q (ReplayFast.packedGroup 6 0x149419f809f07121894249828b01ea4852187c5a5000a43a4175827f0922216c4088961124e244c4af88fd037209e434b814103dd0bae46888bb109622f440188b9119e1a5c140834703720504431427f800a01d4004815b038e1dfc156827e859f25444be85d9176909fe5d88bab176614748c240e981420db42cb8009000a016432e865f006e056c89990a10b4a43a40e386430c4e195409e868921de167c23d81c90882027c1328525050a3e3431280f50272010c24c80e91a3209fc156c2ad00ae15f2156c7fd00b6216213fcbb1088a2eda074c8cd1096166c0dc830e806f169400280590cba43a432186270cbe195409e868901420db487781c906820e2413680e904ce4284135813b234a05d434b8037051a1894155909f01fe09fc15181bd06861b64200857311ce13ac47242a390120a64405427f9206201c47c88ff09d6046e0de86d881ff071c13f4037a1de1a2409e80590cbe190c31385a5000a197487480e902ea09ac8d280a1214204ec3d1836d0b2e046c0e482670caa0d041c4826d006e0a442e18625094a3a6c15580ff0872194450182a3100e409446c80851ea103fe09e80590cbe071c32186270caa02841b68341071209b42d280050cba43a4877868901d209ac850813b0392099c3d185970236469401b8291055618942e1817508f603fc2d5822702520a8c481902511fe129c6ef42ab902206f426442a39d360724133909f05560a6448b8809121e236c151891485573a6c405892b11ba248c49482a3810a0eb4619417584d6258448d8931120e0a6484f40ff8d2e183c3df87c30f1605d407f88fe82eb14c41758175037a1624394881482eb13242af879681ff204c4948915037a12e201bc65506da0d041c4862721de11ec02e82970942127406080c30b920e9401b818521f21c142c780d70d2e03fc58b88fe81ff07240e38e9d094e29c454c40e98c861954050836d00b20d041c4826d0cba071c313865f027a1a24877847b00ba0724002807f017605d409d819f0c4a03a40c2878100aa29a41558491093201cc218809f00820a1407f8705037a02ac36786b30dce0a8c47b8c6922fa0ab48128b1709ea0a9c6888830855b2d8c5b0860916bd0aae05d807f04da1954877847b000a01e41d485250516447c1fb809f01fe14ec0de80ad06861b2c35987d10f160a8c124858f22fa46142ae85330a3e13442678a730b210a8e45788991136225434b84b881d3190c02c80090c4a189c07986430caa02841b6805906820e2405d80d70d1204f432e865f02ea04ec313831b02e6067c03f826d0b3e11ec73180e9004602b4366876d038e190c02c86270cbe0c6c0de85a5000a1974874813d0d1211ec0e4823f05463a6c021843903e214641a1805b173a2ec45c78bc1174e2e8c5e38415084a4162151c1c7047e06f42d2800521d243bc23d849309320fa426485190686346402d8b9d0da905d6321865506da0d041c480bb00fe09b431390ef0b2e11ec004800523764464899910101f2015406b80e9025205d429287ed0516027c24986510556163c15181bd01561b2c359872b055a1a5c1b888eb059e246a151c3a9101e203415188128b1f0ea44a7893f054625a2156c3a91d620ab474e895105462502156c929097223fa155c893100222bc45588991136227444a88a1114e22b41a781bd0d2e157415682e3055505d605d826d000a190c31390ef08f601e424884990862027c14286510e0a1a5c0ba88011156229c45681bd1d3905d634b81c9038e05d42c2cb591a22349c2d881cf06570f140fb8d5c839f188c5b44175901a243c45f892311ea06f490740598c86195434480a106da169402c8171214205d40e790210cd5073e2cb805d000a16940e7849d092e19c20e7c59700ba072400281cf00f2060c1bf82650a5a116404f41cf8b2e01740e480050922027c132837f030610a42964175814205c4850868906da165c02e80050b4a149419e8389051a323c0c0809f08b219ac3f68c7b1a6d05c62d2814b0bd5045e6f183c516d901663218655027a1a24050836d21de002400281c702ea07c408b80590a4a08fc02a80770942125c05a85c91dbe1e8c0dc80f902e225e44c3895712ca251c34b84670c2901660508689027a190c0ba811703e2001403d81cf0926125c2e4832b0a5201642bec42f101d14a60f880430b920e942d281c707a212cc528857d101d12ce259858e87a307240e38ba7174607dc56c432b83e2010c1d2800500f616940e387fd109621642c28856839f0284344813d0c8605d408b800500f643bc2d281c7081a0f441de84a10e4a073c3fe884b10b621a468c805b06562ec422386fe839f1694002840d0e4a01ec0e3842f0e5e1694002840d0e4a10bc03d81c70a5234645d885db17aa2e8c22281cf1fa114a62d28005081a1c9403d871b100510be02c805f10050f460508689027a190c0ba8117000a01ec0f8865521de167c02e8009094a1754343832d0a8619d43f287e70eb61f0c0b8861b004602e485087a302763d8430b9115085e0f444a9852911850f463f1917107a1186e00480a10c861954344813d02ea045c25290ef000a01ec2ea86870b3e07c42e48171074a01740e481c70a2a23dc09c81610c2e2d6488a839d072610ba28ac543065a19d43f387c30fbe1dbc0f885c9074a12941b690ef01ae) (q (ReplayFast.packedGroup 6 0x16940e385b1101a24e445f8d19152a17ca190c0370c790bc604c826685ab179c46f41e983920da47ba413d8392071c6b381c70aa2352a056c1c906d20c8202cc059130a16c44a240598b5e16cc4a14037a1de028402e81c9000a0db4344813d006e18dc02c82d5237642848de80f923b207a42e3919b015a1104178809f04ca14941bf8183030201e406b8499085210e4275c8b1104a152432744398392071c634834b074611145968b5f03f22c7a1d1c1c9038e2d9c5908b2e869707240e38b271fde2cd2178c05d016a08060c18339068218ba0f4c1c9038e07a410084a105223b4a100c1c9000a071c04f84930b8a164a056c20100fe11ec00285c7233613d4178809f015a22c440088af23260a0477242f180ba0724132809906fe05a406b8180815b01fc877847b039200140e3809f0922124c1d2917b015a2034688807f08f60724002809f092645ec056880d20e6484c59940ad85e209f40568ee50d9e25dc373856b024908060e481c7107220fc41e883509de124c24b85c500821fec1138281104a151463482f32426080216ac059006e18dc09e868901420db487781c90276052c0b883410872067c16f834b0d3a0be417b82fb0b8e13ac28a82d5104a209c1d181cd105514560b88341038e08f216ac2fb05f2466c31b85c70682017400284f505aa12442498079074a061406b853b18d214543e289448a77124428cd1932319145663486850f8a206a27ac5c7014a125c8c48963114a13c6018867889d70bec17c919b0c6e171c17b8d5b21de11ec02e81c708820b54250849d016a0e940c2823b0e0a035c33b91a9099e06ec0748031233225142d79030899f071c41c88310ad2209a21cc059014205c41a085a5000a052c8748149027604f401b86370d120db4877859708f6072413387a322ca09ac07c91d9071210e414680ff223e0a2c25285c7099e0fda0b4c963106a258445282f30b5e05a2267c3a90b4a071c2638fb9047e015427588351022133c45244eb8b8e356c0e3811b09d6206c40788151032205c40387fb09f615942d78a87225d13ae2678839107e20f441482f30bd21562267c2f1005609cc3678e770dce2a2409284f112ed046e4588801104a228445684fb023513360e48267038e23dc40088af11262f84452443980b202840b8834106da1e8c8ec8389006e18dc2cf81c70872030475981730862452221cc059014205c41a0836d0f4647641c48597006e45940a5813b0c6e04f4344805d030a035c2d2800521d243bc13581c904ce356c213816f045216ac8cd829709420e942a48551154e07e40fe80e915de20d2213c499205210e2114c1c9038e05bc2d5822700462a9c0748839107e20d441d8229106503a63e2897712c603a44aa416f81f22a9c0b789550c9e20ca0b7c16f107220fc41a883b045313bc36c416f8c9e25dc4b180e992fe13c436c40a99266193c4174059806e18dc09e868921de02840028059015203a42ab830d0b8a07a4249809f214208a40b0c009000a133a074c0a9038e08fc07480a900b200dc09e868901420db487781c9038e13342488499084e0b5474d8687224e043402082270cee46a4634816f09d607240e384c711ee058456644eb838e1dfc5889171117d05be01b80a106da1a2402c82d5224e03e4054813d0012001409d816f099f197432f815a899b18dc344836d08f600240e48005074a124c1f482d5224e1334132809f21423d2c0ad865d0451133608680f90392071c11383a904da0a5c133807f068e197431584c7085e255440788a1106600ac772442f8392071c113832d176a109447b842f0993212c45c80d9104d10be2d28005081a0b3c5d885d908022582212c8af0bb222421a3c5a5000a103439284b3065a1c6c1e8880081d302a402c80370c6e04f434480a106da43bc2cf81c9000a071c074849309320fdc16a9127021a466c0f48225013e0a2c85083471372357a1a3c5a5000a103400481c9038e0a848b780f1096218ac39284b3065a2f445d38ba3178e26845e5432d855a10bc425430f988e30e420c8b7c84531694002840d0df903a601b863701420db42cf8009000a03a43178d5f0cba197c077815b237903a60548059027a00dc31b8d5b0d1202841b690ef0b3e11ec00481c9038e0bdc893810d0082089c074830f07120b0414b80d701e2099c04c862b0cc2161c34385d518d23b8c2a182291d7e1332187c05d0cfa0af453040e9838e08fc054c059006e18dc09e868901420db4877859f0b2e00240e48005038e015403a80770a4a124424c85570862389c16a90a122ca04ec02082270a8240d405490ed01ae03c4315853d130e262c4b288ef116616bc7a440a98012480c6af4059806e18dc09e80a100b2197431785a5000a127424b840d21de12842e2836d0b2e01740e481c705ee075489385d5047e04343438453044e19dc2968497093a128409d819f018a45bc28a903480b300dc31b84a1093a125c050836d21de00142d281c700b219ac379807b0d0e1754196862f07020cbc06b8317027602a202cc00901420db4002865f02b646ec85091d9017619f41c4403781420db42cf859700120014321865500b2197432f8627006e056c850913301d202e434d813881d302841b685970012001402c865d0cbe00dc0ad91332142190c3138655027a1a242cf80e9061e) (ReplayFast.packedGroup 6 0x99c31b80f9072e0eec01b805d0346168c00281c70c6212ec25f862f0cfa141421a81611e8e0e244f885c508a6089c27584ef0a2a0a9c26645158392071c113909f148a2ca445244ef8392071c11385511a6a35246a28fa31a7d13ae0e485c5038e089c47b84ea869b00dc02e81a31506168a0dfc0dd0d6e20aa0cbc009032e04620d1c203014207242d285750b021454332835f066a0c5c0d181be840719541a6820287e731a4400918f10490f4e0e481c71a5a28b444e41658a62123c0b24387909240d445942038caa0e0c01b820320ba18721b0c91d1232244434a86d91225080e1b0837d06ee0284004820305f20e1c2a18fc30a2a44ca1c3c65505fa18c400482f902320df401b80a100ba07240e385810f46168c32c8505030a171481d82268407195452e86550b8e0d840e3837d070608f431786310a7e0eec1f980450a9e01648d4865505c20e1c27782030c9a25d44a18961107a1f54018847f0eba0f4a277c4ef09ee24fa1c3c3bb12ee251441f830100622d7a101c387127623f44639197039a080a1c3c2e10c9a1f543e1875d07060ddc0e48481070e40bc2f1826511be239c414803107a5153e32a82e1104a229444888b1115e1524240827b09f6153c81743f3806e028402e850507e6168c26385810acd153e1c183770392178c2f48265112514fe32a86310b8e0d840e3837d070608f401b80a100ba15fc2d184bb09d219648548505030a011429f80550e0a153c4128891112a152444e880104f600b48da8a35054e2d322a7c0450b8e31a48be81cf0b8e07242a891810a9d150641e88270bae210229fc09521e9146621288a086c30df41bb80a106c23f0c28a91d9035d14562d285750b0219b206ec9d501ba20da1b0c36105ee195431e84cf82c218ba266c1c9038e23f446c8895120e17a46b3432181de357a0f4cacb1f222b2201bc32103d2133c2d280050936125420680370b2e017426686670cca3d2c29644cd864207a42678037014219f426644cf85121632266c38906ca1912196c6270d350c8601b86550c790c7e2d2866706be0cb20f4c03721de165c05080090392071c19086550a2a0c7c250849d092e07a434084cd0c4e14642e486d30522088c05c80bf02f6150c4dc86250b4a001420683a519a61a1c29484cf0d6e32a465083371719133e26788348a53071c6a68d431a72351c7d18c6a8a33133401b80a10642145418f81e9092e1a04250865521de07240e386450cfa0d94893810d0712114c14680c105220f2433b44cd806e02841908515063e07a424b8681094219540e485a5038e199c3328fe30a7e02e40f885c90793359c1a58d1503f6352a18fc0a1006e0c8428a8655039200142d281c7063e16ac3228365224e043426685410cce1994196814f0792124c03b82ad08a614a411385191049150626680a1006e0c8432a831f0b5619141b29127021a145487781c90c4a19f41c48573033e0e64133826b0a8115ce01b85970142017400285a503623f0c33691fb0a59159e2a191008a830ea42cb8005094a1a0404f83f70362466c2a1828b00ea0ab45db44cd814200dc1908655063e16ac3228365224e043428a90ef0012072400281c7092212642298227065a189c312867d1d3603cc1c48567050603fc04f8541099a1adc41887fb104a00bc8344567801203cc74d81c90b56071c11380050e0a0a5c133819f13f2440433b868711ee16c435b8830865b072400285a50cce19940a88fe31f86027c1bf8264863f0c7c24c8491014200dc19085150caa001419684290ace01d42b4856b0a4a17243408d9a8ad71694837828b0cce0cfc1c44569838e3a022b3c491006e165c050805d000a16942a18567013e06c41af8ec68acf028401b85430a2a165c02e81c90b4a0da4132837f0ac33f0c763432d863e126424880a1006e0c8428a865521de071c11f8587065a15841b480ad0b92010c33b86450ab2449c343810d00ae31a446b88d1118e17945b74561814243bc01b8515063e124424c832d038e08fc2c3859700ba001404f856100ae1a1c2a1818306ea06c22b0c68111ae233446888c7117e22dc2b3828122e202142b0432d865a02b43408bb6865b071c11f81c90b92010c33b8ba115ae07dc5d2431f806e0c7c32242ad855a0cb4461455980ba16942a181830cfa0ccc333431f806e165c050805d000a16940e38365063e156411f8077067a150c73881b10cda11642964559814200dc28a8365063e14942cb8005038e027c0d8854300ee08fa2a2c4471fa1150e2d2814b029219b218fc3210caa02841b29127006e14542cb805d039200142d28543081a0c7c04f819f04ca0dfc7388ec6863f16940028543081a129403c80a1006e14540e481c704ce1a0418f83f11bde37dc6a5833717a50c7e05083650b2e06c401b81c90642145413386550b4a0c7c14b83891e9619f4333454381420d9401b851521de165c2a1826b073206c22a1c0a1064219541b29127021a00dc22c90410747124c020800500f207240e382270a7631a42a183a285e307241784515a1de165c0c381c9000a16940e385e30bfe17f422f8457048e0da422084910926125c1318535036601e414285c900861914086853b18d20e8c28a8543964a2b5c19b8b6c8a2b31a41d281c9038e145483489428a77124c24b80430a76209228ac00500f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a942508265013d021601b811303920d9416f82f70af6017431c9075010a168c050c4e7013311741db408589fa18c201bc05d006e068c2d1865320ba02840d1803700ba168c042800901ce0ee41dd90a907c21434285817b0c7a118c04a852d037a03fc34a810d01ae02640b78839106e1fec41d81651079043610181a3006e01742d180e70772142c854827681ff080c0d1803700ba168c07383b90a1618f428690a9107e02640f380ff1211039e0d1803700ba168c1a680e7021a12fc04c419380120c5c199832f01dd04ae06b805d068203b41c48183121209b40598055236a206a04cc0d7014202140d1803700ba168c0c98009013203e4274862d0cba048c4bf896d0a6225dc2ae84a70255048e17a81231511043606b80a106da02140d1803700ba168c0c980090132190c8de80f909d220e40868505106e18b432e883b0aba129c298812b89aa12dc3be8784821b0db48de805d0b4612fc28840e781420d341b680850406068c01b805d0b46002404c8643237a428427481c9038e039c07f8839107e0bbc0868511106204ac09285cb104a23dc2d98199145a0a9c25d8d108333071c8c5917c825720c4011804108a602542d5883508fe2a6a086c2a1033103fe15080a1010a080c0d1803700ba168c0c98009013218c41b6805d0b46002404c8643237a428407c84e90a0a03fc0928453043e0432092c1c9038e3a6411382930b8903fe0e481c7008a172c07f889d11ee03640e0885681ff0a840e481c7024a00c447b80ff01b218bc8808866824b22c445580ff005a200404a88a5075a159426b87830f9a413a07fc2ed22d1039e050834d06da021410181a3006e01742d181930012026432191bd01f213a40e481c701ce03fc282812b121220ac47a82f50372049437587d70c9a16ac2d98453158906e60118031005a225440382911d3104ae01b805d0346168c28280a106da021410181930012026432191bd01f213a40e390ed05820e048b7903906320ce419d812b008a172c0b78d5b03720bc44a288b11e6a2612178c1bb15120bd43e787d70fb23afc375812505e228cc7da8031149a248c1a48f2c85e319cc4a389871e6a22ca0dcc83f105220c44108825107a20bc2a081b909160d243ed412b8392071c112810d8c3a171207fc1e711fd039e050834d010a080c0d1803700ba168c0048099096209da04cc36d0a1e18dc8994085806e01740d185a30142021404c80e701fe0e64095819f05e211bc1dc850b02190bc60e480a101ce150c1b682030256067c8ac412b8142039c04c80ff0732150c042803703461a2423a40e7813200dc02e81a30b46080c00481c701ce04ac285850501e243b4318412b806e01740d185a3077204ac283810d010a068c01b80a1033e417423b412b81ce00dc02e81a31462168a073c099006e01740d185a30406071c28780e721da04ac08640e7806e01740d185a30a12002407a80e68133068c0508193033e00dc042809908ee01742d1865320b9026604c803700ba068c2d1820300120ee4854850d0a1603c413bc63103cf071c87f4193806e01740d185a30ca604320c8c821104e015c3fd410d84060724525863c81cf00dc02e81a30322168a04cc03700ba068c2d1820301420d1c04c850f0a12039c31840998142150c1b68203068e0e2413681490296021409d803700ba068c2d184e90392071c04c850b0a0a04343d1819301f20eac4e183e313ea089c34482f108ea0ffc0f383f707d60c741a4827706220dcc4bf87330aba344a1f5c92b12520fac4964277863a0d2413b43f791ce23a447283eb8aba14c426b85210f1a1e1213bc2f50d2a06ec13684e90d61079e41f8829105e209434a8349063a0bcc5538276821b00dc02e81a30b46026428580a10a860db410181c9021906f60de83ea813302842a1836d04060d1c0b881490296021401b805d0346168c0e483b90326067c16f8f8b0a22189c0e480a106da080c16f803700ba068c2d185a70012144407981852076026423281e681330724050836d04060e2401b805d0346168c0e380990cae089a1f5c1bb0ff5064e0d18037032611da04cc09501320a5a042c03700ba068c2d1865301090d1e1a08170862700141468283013d06962d281978cfa0c4a042c1c9014202140d28203021b067c16f864281d300142d282591f49021601b805d0346168c050834d0f4602140868196810b0d3401b8689099a03a40b785ab010a035c8b7861c8603262c81a886682df00dc30c4085806e068c1a680a10f4603e40e4800902321a2431b8267077601742d19161068e25dc0428511060212fc64c847317b5021600480a1069a1e8c08c81c90c6e03e401b81a3072e1a24074834712c625dc1339161027601742d185050c5a25b4832861d14560fac14a897f215e206c253816f010a29fa1a3c03700ba068c2d184e90c92193c3e68839106a1e0c2b284d509ae0eb441885050c5a20dc51584a7107508a612890ce81d30024050834d0f46046410186371ab613343448397077604ec01b805d0346168c0e383470a2218b40b08a2b0cbe0d0416080d713620b2c1d4822902de171c1fb8023154e03a441f88250b5e20f21a3c1c90c6e01742d18005038e141431584bb097e17141ab916f21da114c11280cb13de10dc1a344cd83920d3410180a106da00243d181190d12) (ReplayFast.packedGroup 6 0x71c11385ab05260df4120823b052e002407781bd0d2a13dc13f82a50ff60644415827903de20bc0a8883b06a6210c0b0810c854b00b43fe880701b231dc0f490ce852f20b4404885111e603643e9427fa19e2cdc27b8695037a09d43fd8821091a040213ac2c91c1908ee00480ef0082072445d88d3117e132441386ed15e22bd40f4c2c90c9d06b602081bd038e22c444c889d104a2004424869505ea00b42468101047e2242080c1c9065209e402b80af15960404567419d81ce01040e381f118d2172c07f819d034616cc42b880d00ae08fc45f41a3838e206c4338057047e234a0cec0e7008207c42e58c69168105fe0738141839201040e385c5044e08fc0a0889d104a22444008549109200b402b8ad6828317140208c69022701645a040ff8392071c0f440e78282044c01b817f0476039c2d2805d1df615ec27f85a30932127c0e3823f055a03fc3008bb7099e1a0207fc0370af6017427f85a301fe05040cf849f1df607240ce414182fe0a5c11d80370af6017427f85a3093e039c08980ff021e16940028efb0932103404281c702823f0c335866d2142027c875827f05d5050600480ef0af6017427f85a30932127c77d81c9038e0dfc1be81a31d320c3411f82ad170a13240a083350c5d05060e3877f047e0ab400480ef085e0b3c42c8141124905fe14b823b022600dc07f810f00ba16940bf81ad03063f7c7bd41ad806e03fc087811304760a5c2bd805d09fe168c24f80e71df61264042813b033e05243f08d5b037a1694002840d0392099c27281ad234a05d413a834305561b6427d882d1056134c417417f80ba00240bf80f3068e061214bc0e702260a940738277810a18fa13ac2750502201211dc005006e15ec02e84ff0b46126403c8077067a0154073811301fe043c0de849f1df602142d281c70ad208f41368313050606c4300813b02e6052c0a48343055613946af91a50722157c2008533084614843c5876a81cf001402e80371df615ec27f85a30932071c073807700f20cf42b4823d062606c431a854281cf00dc07f85a5000a017477d857b09fe168c24c840d093e07240e3823f01ce0dfc08d85fd0ab20ab45db868104ce067c2b0421f918e23442f288d6823718d401b40e7806e18d40e3823f006e15ec02e84ff0b46126424f8efb0b4a17f4073831f0d022edc15685430682060a089c0370b4a071c08d86550c4e044c160832f040718d433341a389fe168c85e83f10449044e00280370af6017427f85a309323bec08d8655093e1694089807901fe043c20681a30406087c34785fc8227071c2b4823f13d643b418981130361046e08d80370af6017427f85a309323bec00281c7047601e42b489eb062606c211dc0370af6017427f85a302363bec24f87e10405087e01b805d0012169410f4203806e03fc08785a5000a017477d857b09fe168c24c840d0012080c04f81a92072087e8e8819321823ee2101c03701fe043c02e8efb0af600240e381b121420dd41bb831f03060b040dfc62b01e1046e01b80ff021e1694002805d1df615ec27f85a30932103424f83bd0392071c0d0819f037e035c08d8023217a0fa41f889d705fa1d141128079050a180410181ad0f8a209c419805b0ff506b62d28601035a23b2101c1c1175a2ec45d7901516e907060e38b7d17aa2e8c5e88bc7179611344f341bf81fe067c0d0813b006e043c2d2800500ba3bec2bd84ff0b461264206849f08f602140e481c722de098c4f5860100f23c8c15681bf0c5a0c0408682f509f613943258a070e4a1f3c1c884b308ce3f920dfc1610c7d046e06b80ff034200dc02e857b09fe168c24c82b7057a0e2408981c7047e03fc0cf8037021e03e42d2800500ba3bec2bd84ff0b461264206849f010a0724552863f04ce0a5c11385ab22c2046c0a581ad0c9e20d4413883b10661fec02d8401176106b60e3823f12c6234c4c289551036016c2f48bb6823704ec15681610602193c086411382e6075207fc0370af6017427f85a30932127c23d8efb010a00140e380ff06f209b41bf8383035e06cc09d807f01d2027c18980ad02360b0406b8f0d07aa0f7c73181a31ab618fc015814b0cba0ab429e810d060202ac8658a88805706f400280790b4a103408981ad005605bc40d87fb102e204427d86d88057234c413802b100506b64aa8833101e00ae01587c483470024314862702e203c208dc005006e15ec02e84ff0b46126407f8efb06f206cc1898079035e0e0c004811b0346398c31a8543207a0ab47328625170a037606e81bf109d068e02e803709fe05942d1411b806e15ec02e84ff0b46046c0b2c3df09cd046e01b857b00ba13fc2d1849f1ab6001424c80ff1df60de40d9831300f21694074809f015a06bc09d838306fe09b420680850012398c0de811b068605940a581850226035c079831b098e05bc45c88bd03de22ea0b7c05b173a0f420b2c03709fe01742d180091cca3c341ea8d5e8237021431f865f0c5d044e08d88a4821b210481a882081ff00dc2bd805d09fe168c24c849f1df6021400481c9000a071c55280e7013e06b43d181b30a8640f431f868106ea01dc313823b1e1a189415683d507be0f7407a8b91171a2f4c5e18adb17521c645e440e783920da41324085806e15ec02e81c9000a044c83a83650d3a021477d84ff0b46)) (q (ReplayFast.packedGroup 6 0x19541838043013e06bc1bc86d0813f00dc015810f0c6a00b431387810012150c34d402da07a00dc2bd85a523763a14333402b806e1694016802b0152027c08086271d56080a054c33900ba03b40c0862b02e1027e042809f06da18fa04fc0850c7e039c74d81c90082071c01580ad044e0fcc01b857b00ba00142d280a90b46027c0a0868900ae126c24a812b081a10e449d405780ba168c02b8122828315ec02e85a3013213940d9412b806e15ec02e85a301ce072402081c7044e0fcc04280050b4a126c24a840d076e41a43448b330872187c8d0409f9d3600dc2bd805d0b46048c0e481c7044e021400285a5113a229c4da809f0936125420688a1076e22941c98b5516a61a242228b5a824707240e3822722fa2d3444e85491f56460a054c0e7039201040e3802b015a089c1f980a9166d02b682f90da815313a42cf80e7008202145a080a90d121862054c059013f07240e38227104a2264458854905ea09d4599405780b2073a015c02d006e015c2a1802b0c6a18c203ac0a90c9e20b4157882a805700dc00285a5005a015c0a591070af601d489d84fd0a860db40a4813b0682039c020808500ba07240e38625013e061411f80d72052109c18d80ad092a0edc27380f9033e1a24133802b044e16ac8b080a9032a048c327812b1059048e48e8299121100ae1db81c7047e01042e5802b021a1a1434a8944815b01040e481c70b8a1294113853b00b20e8a04fc13b068201040de81c9000a071c0b980ad00f2126c24885571ab60edc1138309071209b4155809f0d1210e2056c041037a07240e38981047a0a0c6ad85c504da0a2c04f8c6911ee01640cc8b33235623ca04fc899112a07bc44d4057805a01d41a080370af6002400285a52202015c88c80f32276027c1b6866d218210a42b48078813f00dc2bd8075001200b488080f301ce06c40d780f900ae010404281c9000a071c312863f0d12048c11380ad19e2027a091c009220203cc06b80410612172c0868c6922fa048c416882f02570a644154123a202035c3e2894509f204aa086c825024622c203ac02d006e16940b8862f0406015e02e835f0326274a016c0370af60024002802d00ee015c07780750c6600dc02e84fd0b4610c4503407580ae0014016807500ee01540738041010a00dc2bd85a5038e260419f8569047a09b414582830b92043489d8625086212441db83130c0206c40b08681027a15246cd410d8b92002407780410392071c06e88f7104a2264457889d100226d4173848b202d015e002802d00ea01dc00480570c4e13140df916e80af015401b857b00ba071c0a0813b020240f431684fd0b46015c4f587a322de03e406b810d0602048e27d8122828300dc2bd805d0b4a3aac333866b2142015c2d19105023714043164057838e124418989ea805b00b408d80e7008205ac02b822f001200142d281510c4e18ac0a085cb1d3603c48b78fb71d460ab424a8b85176a10345ce839d10b1054601b802d02363aac07380050b4a199c33581510c6a18b488290c102db125424d840c82a318d40a0411b80ae00240e380ef023603745c28c81046a317a08dc0370af6017427e85a302360024077802d01ce16940a086250c6a19941bd90c08237002407780e7006e15ec02e811b09fa168c24d9114823700240778057045e00dc2bd805d01ba18c45c2850124160ab206cc4fd0a0218c202bc1c7047e015c01680e70082021401b857b00ba002445d88bf1006212c37682e709f2123406c816b112209f408d80d723a23b9c27e82ad0b46126c31481408237224445f8af301b6232431485cb11a616cc58a40d9801203bc2648af280af00b40738085006e15ec0e3882d023620c43fd848d104201040de805702a205ac4128c6905ca03620b5c05d001207240e382fd024a088c8b7862923a105463fd882100ae09e4418848d008206f400480ef1056068c634882502a23a641bb837d0caa06c47e1883f00fe20bc34a80ab0d6612e20a8c37f1f8620bc14c8baa805b039c0208085001207240e3813b02fe195408080ef005a20b43fd882110560b8c1928151045e09e402b81a318d2209420f8223044e0a1441e85ab10521a5c1a7816b045a0374312854082a300b40e3811b847e209a016c00901ce05fc08080ef006e0104042802d023640f431280dd0392071c328823f044e1ee44484101806e189c31a903c805b15ec02e85010b4611ec32a8041037a00b447a88f3109e201c0dc82e700ae03665378100805b195409d8041032200b442b8057101900b62bd805d0a02168c11782ad0922126c19182ed001203bc23d81bd052e13e406c802d00ae2cdc867885b10ca0b1c31a913510d50366191813b0ffa206440880d90d2e31dc1518151102e14dc2af86f502d9064619182ed001203bc02081c9038e067414b81a3006200b440087fd0446036413681908347071c59b8ac9054e2b1a0cec32305da07244878857101a036413c819194f231dc5c182c702d505fe0738041010a00240e481c702fe06740d68125044e0a4c1be82fd0b560904077823b03222514418890f10ae203447a805701b231dc0f48b8283230214073817f033a06b4020812505fa07240e382270b560a4c1be82410476064441f881b10ce068c48482791e55064604280e7008204ec0bf819d035a049417082fd0392) (ReplayFast.packedGroup 6 0x25601b84ff0129017e05b805e817713642d140b78086171c002809b010a02a444988af0bd22292054c05900c5028601b85a50ae245e204ac03700ba169424c907b22f2168a049c13f10fe204404088e2810b04fc11488e280eb07240e383c880c70b14575405f8b92010c0e481c700be01646b38d4a80bf1724002809b10da200444985491d81015e2cf812902c900b60158009000a197c32e815c8057071c031823f005a00ac02e80370af6024c0318075093a12841db859f221e015c04a813b0296139c08781a10fc202cc04281610c6a185c2e2805e810b00ac049803700ae00b4031809500ba15ec03a859f09420edc27381a10166443c3f0810f02961694002849d081a0e94042903d0d0218fc5db86270c4a26e406e852919420cdc65440958b4a001402e857b00ea12743384063805a024c02b8fe30056021401b857b00ba002400285a500c6168c24e840d012a01ec0a5906303624284860810f06ea199c31f854b0c4e03ca04ac0370af6024c04a856903610256015806d005a00dc2bd805d00c6168c25083b70182015c04284e70342025432e833f0c7e19541c44095806e018c2bd802d005601742d184a1076e139c087849d207a18d40ea80fe80c7024c04280370a021374054402d8126015c7f1802b006e15ec02e80050b4a125c2d18075005a418c44b81b12142018c26d83750cce0604393847701be01ea016c05d006e15ec0158093092e01d477d90c30b46015c00285a50a56052c23a8e8f09b63b6401688fb0bfe2604857807a80af024c01580370af601740048057092e168c27e85010a06025407880a1019645bc318409580ba00dc2bd802b0126015c24b80750b4602542d2854300de3b640e184db1d1d028602e80370af600ac0498057092e01d405e85a30a0642f428084fd012a0024002815b13c63d2a04fc0d90b4501d62d18503016d015e04a813b012600ac01b857b00ba002400285a500ae05c481e866b23aa0db408780b300ea168c250849d094604d41db86350de6171403d861700bf017c85e845305fa18ba03ac05701b200da02bc5a5000a104404a802b006e15ec02e80a102c2015c24e806f0b4644ec89284ff1d35015e04980a100560db401b8edb012a15ec02e805709460fe414a85a3227642f404f850113c5015e04a80a102c20d1c04987a301f200ac1b680b3006e3b6c32f85a5000a1044042857b00ba180431a84dd09ca168c25083a50b8a015c0c280d700ea030c14880fb02d2043402c813d23322d0203ac0d7012600dc76d8095027600ac042809f018a0adc011817501761f1403a85ad106102ee48e8933055e242202bc0370af602841b6802b012602cc2d286010c6a01743d184dd0b4612842e284e5012a058476d80850392071c06080bf00da027c11380fb09ea153c02b9199027902862d28005082202540158085006e15ec02e866d0142168c05d80c1018d02ee015809306be02cc25186810b4a181401b8edb0a8602145db80bb018f28547a540bb894612742d2868109420e94302800901860a4431f85c90c4e189407980dd1952154c19b8ca0816f03240638291217902ce0e482868143024c01b85a50cda15ec26e91be812b024c01b857b0b4a06c4850835f0cd9024e0158037014202ec05b80e7012601bc0b084dd2375024e01b80a1016e140c27f903b0a0213f404980ad0c61024e01580950b4a001405d80e70cba104401b80a10a0613fc05b903b0af6167c7b284fd0392071c1138093113a229445388a1115a0e4c2008d788127072401b80a10a0613fc05b903b038e089c042802b012602ec05980e70202167c28084fd00ba18c447b833b03aa3a8c07d8181033e0924090811282030db428184fd001203c40798179056e0e2207dd19f219d039e01b80a101b313f408d40b7806e028428084fd0c5a00dc2bd80a101760db4015809509fe0edc2cf8f650a02039c06c867d07120a4405b85cb07a62cda06cc0e7005600dc05084ff0af6167c7b2805d012a169400280bb0cba1044892836d0a06140427e84e9010a002406c81e70676035c8e883890276067c14880b70b9603ec08082c9219d0406124810c81f720b40dd836081b300dc06c80a081cf00ac01b80a10af6167c02e85030a0213f41c180cd13c642f205dc0370142140413b40a18056024c04a8085006e15ec02e8009039200142d281c70b46128424e84a3017602d405c80fb074a103405086810c7e195474c85590b92039c1c4835f0352199c18386270c4a03bc06e8af7192231d462b88f720b1039e02e85a50cfa069453240a18b4a00140158095006e15ec02e85a3093a103425083a5012603ec04c80b9016a02ec25180850392071c1b686350b8a089c050810f033e14b407380ff1d5619ac19d838910f2153c02b813d232e45d48cc9137219d03fe1d280090641039e02e8200814300dc2bd84e680bf128c24e81c9038e12842e28227074a028407380ff1092228402f889081ff171402c811716b1039e0e481c70942128c2e28227093a150451984b31f6a13d4018834b0bd2254a050c1c9038e171411380a10a8228cc01880fe814307240e385c5044e0f442a48bd0813f002400283891e960d1c0ad402b806e15ec02e80e70056043c28185a30142027c01b802b021e0214054c7a30c7d027e01b857b0056043c07381c9038e))) (q (q (ReplayFast.packedGroup 6 0xb406e88b701fa00ac02e85a3053a045c250849d0946125c47088eb11c60edc2ec8135825a04d46f3844b1bb504d622684471be1045e14e8117087a12644718093076e04b660c8c23088a306a08bc805116e07c40e48005038e01e4470805b176e045c1d283e907ce089a08bc05b0392071c5ce8b7d17462e9c5e38ffd00421a9a06ec0fd005601740e48005038e099c14280dd04ca0ddc1ae8225013e168c8ff80b919e2027207ec02b006e01740e480050b4a071c34480fd0aee168c09684950bfe0a146fd82251df6062a07ec6890bc600ac01b805d000a169430285fd050a107c0a185a30ab615c404f8101021a04d41ae83170712427403f80b70276088407e913d00de045a0a1c5a50bfa181402e81c9000a071c09686111bf607fa0a0c01d003e316a09fc1b70376208a09ac1c9026904b622f812d016d04d61ae9032821b00dc2d285770202043407f412b89fa473a091c65f1135046e07e811790fa2564868816681fb045c07e819b0e021c0c3b987f71ca2259c2288982822f21fc442853308a21004896877081fb06dc1b8835906a2259c4c68983124211f407e82fb09f6210a089c5770af217f2087c4950c0903fe0158037001200142b880fe821b0d74302410181420cd404f40ffa28e027a07dc2db1e1903c60188a38812f072404b826681cf08a45ba40dd8392071c142822306ee099206dc2351b39036643780811005031e0e38c00818313fc25085a2813f00dc2d2857120fd0256280863e80db236447e808710e5015e00480f51d9e0374641402d806e01742d28d37005a01c4036805709fe128404a405f90ea244c04388da80af00b414681c700ae017c04f845306fa08f204fcd37005a01b402b80bf00be027c015803700ba002400285a50a06168c2b88579014219b40aa833f1ce218fa04fc03700ba002432a850108a6168c27180a1065a3b3a02fcd37005a015c05f807100da00dc02e85a500be171428080958b4615c42bc86f30cd9017e69b802d00ae02fc01b805d1302028404f405780be14bc02b80c680bf34dc016805f1396025405a803700ba03042e485cb1302140405085a28183017c06085690a49030669b802d00be272c04a80b500e20e94036803700ba00242d280c11092227445080d920ae15e42d184fd0a02140c07888a700b2209406d83931929036669b802d00be272c04a80b5051a3a8a060c02d1396025469b80b5051a3a8c69b802d016a01b4038803700ba00240e485a5038e415c2bc85a309fa140c07880d8812b072404a826680bf34dc0168071074a0a340158037099607242d281c700be0fe406580c1018e172424b83b70c02037c46f88eb0b0a224a06fc22900ea0326452808710d9017e69b802d00da01c4015803700ba00240e48005038e0a7405185770b4613f4280850301e2017c2e580c901b323dc0ea80dc8193002407883a51092229c412889d1142036c1c98c78818301c41d2806d051a08bc0e485a5038e0fe406584970f960edc30080c1018a237c4718c0d018e224c2e4806303f641a2063c1c9038e089c29786550b8903161db8ae3018a30641e28c16818b250c2f4893a81832bb46058c13187631040fb8e230e123cea016c037005a13fc28180410a0213f402f85cb07e62d0402c89810c5902a61b189de80b301642a440958392169429a879f0d1e26042fe407391be23b42d9889280bf13fc28081c9038e089c29785c500af0df43c8402d805a017c19f8981038e08f41458162805b017c19f81c71cfe15a4060809500be0cfc4c08d37005600dc00480050b4a14940548085008600fc016805700e641ec0aa8fbe80af0304292805f130202540548d37067e00ac0428043007e00b4340800500aa00dc02e85a500ee103402b85a30ab615c43368c8f027605cc088919d010a008c06280c70d961bec06488e310fe02044ed40c9800a026c0e481c7027e30341b78c4e818b001404d81c9100a031440840c784e6120c247896080af34dc292805f13020cfc021803f005a00ac02a8057006d031640481e1027e303202bc04307be165c23d8681077a00fc01180571e1a044407c829f018a1b2c13983c11009031674486fb02ce24844b3813f0ad900b601b805d000a15e401685a3093201dc02b8180815300ac002809b006e017477d85770086168c03a8491015203141628229100a00bc46f40c5874a07240e38b4100b2189406188891032254c4a1898912d615bc834869109e60eac44340c38b620b544a440a980ba00dc2bb85a308f601d477d802b000a026c2d2865d0c6a2744054826b04520eac475880511be23b401782f309ee162a060c05f130200ac02e81c9000a15a405b8535201502de04e846d089d025602f833f130234dc02a81c710020254141823c812b22bc2478281005621b4449808101561b2c74486fb012a197c32e889b115a158c0a189da812b3fec0b388b480bf34dc02e8005038e02842d1805f093627c47cb40858392001404e8267038e01d404282c500c62b7c0fc8ae080bf017405085a31a6e01540158037039200142d28569016e01cc04a8491013a14d4300805f0caa18d4333856b0d02323c02185c9027601d41c3405f8922169430081c9038e155c02f828b0b7e089205bcd370ad200dc00281c700ee0cf411e8383016e18d41ab862e816f1694332814f0ccd) (ReplayFast.packedGroup 6 0x27402080ad044e0fcc021809315c5010e0e481c709fe140405682270b3e00e684d8059168100be016802b006e132c00285a5038e032c031802f0072010c20680570946054c24f8079076e0e9402f8d1900b601d475c8bb107a2111c4524075929621f4041880e80b7071c68c85a5000a103402d823523d2346a02fc86f118e020c401405b8b4a001420681c71a322e745d884471295015e01c802f00c601fc015803700ba16942d1809f00ae01b404982950c39015e0e480c4808700e4017806300fe032c015803700ba072400285a50936151c2d189d10af2028404f90af1a76010c1fc80c50125010e7bc83ef0c4a172a01cc02f00c601fc02f80cb005a00ac01b805d039200142d280430b4615c42bc80a1022627441338893116e21c447188eb01261a0447891a90902059c3fa87c31bf2182c30688df0bb216ac2d788e100ea23b489180390caa18e431286270e6e015a021c02f0b2e1f84040402f80c601fc02f80cb005a00dc265805d0392001477d85770b46125c24a849100f2010c0178267112622dc47088eb100a176402d83d0805f12441d284950b92125c021800500f2110422d8457010a224445f880311a2230c5ac802f0b6206d45b640858b92010c0028079038e346404290cf2426348468d91e9173102162e48043000a01e40e4889d100246348ae80a7079a2e92031c05f019600b401b805d000a021477d85770b46125c248807900c6115c22f80bc80c712542e484970086072404c8267112623ac46f85b100c5026624883a5092a172424b804300ba11642348099112222fc342880281331724021800500f2071c68c80ab013222bc44e8801114246341e6805b1fe102661d283d11d720262055c3a50b92010c00280790a3202640b785d9103102661d285a512721a144074085805600dc00280bf015602042bc809f010a028c1ae8488810b072413380c88103017c065802d005600dc02e81c9000a168c0408499093a010c2e4809d010a099c4494081800a0204051809d23fe026424480b9016a17241b580c11122087c03a40c1874a1694002840d018222944b0894b0bb23ae41e840c18b920e9406088a112a625642f280748183071c68c85c9018210942ec8b9d128610845ac40c19d721b52040c5a5000a103402e81c904ce22dc47188e111d6176409a8f73076e0f7c0608080815702fc02f80cb005a00ac02e81c9000a169405585a30946054c24f849b013a0e942068267010102ae05f805f005600dc02e80050b4a165c2ad85710af2028404f810113a23f6430e88710146238c478837904da0a541ac8317100a04ec241819b0e021acc0558055059602f205fc02b006e01740e480050b4a02fc3f0849b0b46151c2bc809f021a01b44e8835d22460a2405b8262817f1f84002802b017e028c130805d016e03a42f18037094617dc2d1855b0ae2027c0808317071204ec32a811a817f00dc02e81c90b4a02fc2d1809f022601b4062c35d132d02fe01687e10b4a001420684a300f202f2040c00500f2224c45b88e102de201202fc5a5048e020472a80050056091c04080a300be032c01b805d0b4a02fc2d185710af2028404f810113a2031406380c98d02308a063c101014200b4002861d06f227c407f80e70fba450a062c0050056091c051802d00ba071c1658435018a0e8406386811f0e18641bc8383052a16f418b89910c61031e2c18194818b3a6c31285cb1a76030e02c8c1e817f001401582470102028c02f80c7019600b42cb80bf0936126424e85c9076e010c0428891114a22bc08b812d0bd2266c5bf40bf800a169420680bd00f202fc25084a3074a0314611408180be091c065802d005600dc02e80051df615dc2d1829d092e125424880790b920e940648195183e039c02c80810c6a160c0618ffa817b071c6008c1b18420cdc5ba405f848e00ac01b805d0b4a017c03685a3017a032624a900a817b169430084a3012501b62bb85790c09017e0888229019600b4015805d000a017c2d1806d092e124403c80d901b62eda036d0cf022208a412380930192128425181f90b92366a02fd0cf022208a4123802d005600dc2bb809f019207840fb805f168601b44378087118d01b604980db176e073403680bd0d7d032e016802b006e132c02e80050b4a03f406e82470292165c2bb85710af2028c4e8906b0d02308c0498291019600ec1db8d911b3a36242238961118e176470b414981ba091c07e802b00ba168c14e81950876065411481438c46365a088c229038e348a073c0c70222039c08b88c3061e10742108c34822f08d4610411198a2312419b8bb68103091c14e805d000a16942068efb092e12541d280791112234440c89530102016c07383fc81bb03f4016802b006e017400285a501ba045c4e885270b4604440b688ea822301742d1829d000a16944e888b70c0e04444718efb0562125c22a83a511c2201403c85d900b6062c0e041118c0e01742d18871039200142d281c70882103424c849d076e201404984e7031603e41138023008204a48b181110d96236c37d856c822f00ac06e8871005a22dc07e8037022e165c2ad85770af2238c478835920d623ac340827b090239443fa86b30f8618342d58143209a176447041438392071c1138023020202842cb82cb00aa02bc402829100de08941bb80fe822f)) (q (ReplayFast.packedGroup 6 0xf3471c8e1c825b31f400e8d1c8257139408e4127813615fc23741259aa6094460e412388620e92083c1070db638ba039c0731ec902ee26f80ba82370ea483d8e9a822f0fa42d141138ed21d3c20384ab1c0504462688e18821b1704310410580422e7a080c235176503fe07f8019001e2c7207fcb9b00262b4207ec021002a2c8a07bc1fb0b7103c60518d6881df0814103838881d3081410390b301cf0aec1c440e5816246e206fc7b714d6415206ec67d0c5d036e4e085050b45023e26590a6808b04a44d280450522023c112837705fa051c07740d985360792066c2511dea032e72d90008193001472940c7841a07aa062c38f2251030e1db91d7077103062e98ef6817f004c00c8ace817b0f5c77640b98606431205ac6231b0902ce83290a5076d02b60fc801d1c1102ae3b184088147188c6bd40a18896454404fcf051d3d02663118dc880e3409c038409781e603dc06887ec812b105c701839b012712c41de8d32810f139452b8211025215fc0bd408584a23d32041c6130b8d020632881630b96127c1fa4079a1ca0f6c03ac07321860eda039c6af1ee501c60fe801303a5012e025885480df00544f2406388963c4a02fc0d702810176068920280b715bc8064059804246ba02bc2bf0e19010e24983b4807711ac1db4039802a284a01bc6510c5a0cec3db4031894200ec67f402f874a47f40c586510b2e41da013c003004d00b63118d68804f028c04e802706ce3f2a015cf0d220900a6322863f140a3c342bd85010b4500263bd80090d55009e00191ff1f9900263ba8e0109a23d6c36e8023072a0044009800f215600ac6ff83b3141a110422683bd004e04140c38031005a00240148c6d18de3f145c94029800600bc1d280290146027412a849d019a3f1464e85a118c900263ba84d10dba3804855802b141a009c0828187076611346ff8f5b01f21c4c068800880631dd436e84d11c0242ac0158a0d004e04140c383b3089a37fc7ad80f90e2604ec004c623001100a60148fc516e62dec7d48b70805330146228fa9181d0026014800f00260ef42208023072a000c06a80091b4a3ec46928fa9014626cc6aa400988820eac005800900063a6c1d280e50062028c04e849d1f9601c47e281dd1a5100c684f8fc516ed00be01780d11a063ea4677402f992a3ea4631402d80221c4c36e8e0100060ec41d98029004e11040f281e3020a0b241238187010e028c685402b802200ac31186de80571dd4268802d00562c0a016c7751c0213447ad802d0c463712016c0131f522a12015c7130dba380400183b1076600a4013844103ca078c08282c9048e061c0c480a31861001601b802f09fa14043188043000a00ac81c81e70bf60bdc31f402b800a010c01b802f0a0213f431884ff0b3e140c32c802d139604941f9802a805b010422980970bf21712015c0ad024a00e2002c043006e00bc28084fd0c5a19f4318802d0b2a13fc2cf8f650a0613a402e8009000a16940e3802b116e23b441488df05ea00c44708435087e102c02a80570582035c8af8805091a09e480b405791be20a402e82fd20be42f4449807301e100c601b802f09fe00ac46f8503105213f447285010c6216542cf8f6500ba07240e383930062079c17e905f217a2bec4494031806e00bc27e802b11ca14e427f88df0726140c414850111da0bd406b86590616008c0188125112500ae0218037005e140427e862d0cfa00ac281813f0c6200b42ca84ff0b3e3d94274805d0012071c02b82fd0582049406b812b0046010422982910b5617147c283890bc617d41a2805b00be01641ad8063118621f44aa8959124a09bc0b3869500e9018e0318949131a01bc4b840638d22018c43d88bf128a248c0b3826f00eb0bd418e8e8a80c7018c445888100df0bd47fb40638d2215bc0b3879d0fe625b473b832680bf04fc4118831106e26f442189951065016e037843e80b3016409386e30dd63a243eb86830c9a263202cc2e705ea247202bc037005e136401b802f0a0213fc2e5859f00ae402c75189c9006e00bc28081c9149e1a7202bc037005e140427f85cb0056140c09f84fd0c5a00b4274859f0c32356c02c805710da224444e88b1104a22bc1aa826f05ea193424587d9205e3cb47fd831d0245015e017859f0b2a00dc28084ff0b9600b430c80590a06017485e8f65027a015c45f80f1104d015e1388037005e140427f80590a06165402e90bd0b96167c7b281c700b62d6402b920880b700dc01785011ab600ac281813f09fa18b427f84e910f6250c4a2883106aa179c17a864d12921f6432f8f2d063a248a02bc1c9038e2d641958d10808700dc017850109fa18c42ca84ff0a0600ac02e85a50086015c03f805b00be172c85e83f900c6180406f40638b9623b441488df09e2224a02fc05b006e00ac017850109fa18c4316867d008613fc2cf81c90b4a071c17e8291044a0e242e28e7520d5016e01b802f0056140427e86310c5a19f4021805700fe07241338dfb01662864347809480af00dc015802f0b2a140427e86310c5a19f402184ff0b3e140c2d280570b8a172c82f829320d60e243478605221a025202bc2a100ba015c85e82fd08a5015e0e48005038e089c02b80a3048e426c02c81c71a3e433c7208b4080af07240e3822707f2030a021c4ff0a0614040e48005038e) (ReplayFast.packedGroup 6 0x846128bd71f3a3062033c54d07de0a12029c65120823c9431f4045808a042c0098b3f034e042c0228159004235ec6c58053088e00640968bb300ce021e0da8d9680cf0e2c12880cd1992003409a80671b25014e0d3810b008a00846bd838b019200846bd812d027636146cb808700a505660228d6e822b111c7488413080a1d8c055c1151b2d014e6c58251089633248008e591c761c543b19003080a104c7488d92808b188c08581590512063c0d380ab002600740da8b430a3a04440d381df19223374223838b027600340298067008a0ef473c87550eca1022108c2512002397c50b40679d220fbc0334201834e35b2055c62300423684223851d031e36a4100822d015508063448da11c32132c820415982b2042c0d885cf0042066410041f58c4636820acc10b0026007401081a702b207d40c7824d1b0107d60108d790422360a0acc0130042069c0ac818f03e90566009802102b1063e311818e849b36246418f9d168508460098d8d1b222cf46c782511e1616720facd891b0215345a1418f8a3a004c00c915104a2112c36287630312063c71d87130f6a022c7fe8e310bda123c0fa81f3015e442c36541599b062cf42a68d788217042c60e8159034e042c6c5824d0421088e81b8dbc84231a7c6c98223042109361268d8a838b09440dc90790bda022c20a84170a360712126d0bf099618ec108c545217e13b434f8e3b0d561ef42238d971d6a32b4128808d0be2121428b86b8826b07e4801813522ba1c5c59f84cb0d923aa4108410b82b2069c085827b049a1a7c31181e7185a088c618424d84f61aac3d9874f0ed210242228623185e30c404a85cf03323092085c159049a3a0c085422d9b52088c6d2410b8d3e069c08586231b6e088c6dd410b8d3e38ec2268251152640dc0858f15011a08b4673424d834e0564741869f0ca208cc126868902bb417431f84cb02b909363118dba84671aa43dd869f089a09440858f150ef20b0c26586070bde1912116c2c323c90456128811482b308b460e81a7045a05646b78231830a364a0accd851b160e34136869f1c76094422581ff200e022c59f81f1014a0562116c22d0462307c0c28c14846308b40d38c1b144e0a3410789a9082e3082116c283041a1aac3b486a50de21aa43d387170e1e069c143814522a208b41478409088611244d484130836282c90981d1046208cc2ec90cd200606142db85b903ca093455184f705d21d0a147c1b51b3908b60d382870d561da41478cab045a35a2147cd99030a35ca143cd8d030a35b2141c1a7050e0a24141828da2a63e3a141c6ab0ed245441c682830d561da48a8828c850732ac141428d81923672144c1a716250a1e3558769050e360c8a8838b01923622143c6ab0ed23f1c3118d9f195636c2142d029192d0a0e1c680c91b0109fe72e8ffc843f087c000427d883226a213dc6231851091620c84b504890426164810884f33a547e242778c0e058a13acc7d04e702b46c9427197be02b4625426d8192365a135c9af0b75099e0648da884c708bc7998e1484ab00846b4424994b6336a11fc62318ed08f60648dd2847703246e0422d830a35f2114c02103ee288c1e291cc843f087c7034225819237d2111c1f903a508862e98164843f0a841cf420f8c463092106c6231ad5080e61381ff168d08063118d9e83ff004c0fb900683df008400c8bac83cf11140f341e9888a00740f3ce2d095a3c520f1c4c720520ea41de84130d4104ae7f482dd1e6e295c095857f1fb9030e1de80c28227105c089410d84aa3df201dc03b0c06043479741e1888a1b920adc3f102b507563d5809483a71c4c70086890b9e07940f182c3048e395c5fe8604839f0e2c0b2863d0d16196c25d862c837706ec32141cd8c1226da0e4c3cd038f111451441c389a211148a641c18ea207dc35d8e2e837f1b0471741bd8a9a0f6404b41bb877a297a0dcc6ab1915062e2548a2e8183062c67a4005800a03020dbc0051cd106d60028f828367001434c41b1800a33aa0d7c0051d4d06b60028e10835300143bb41a7800a39ba0d2c0050dd1068e0028e0483430014775419d800a3bf20cdc0051d9106660028ef6832b00143c44193800a39aa0c8c0051e010036002800c8317188c679417f882e05fa0c2c1f901b31aa4705871701b1060e22289e683031d243d6809482bb0b0c0ae40df8042105c7ca80de82d31a7c08ac7b513d901160b481151daa15ec022417f8d56044a0bdc2bf0e6a40a409b8090823304640f889ba82f319447b381791faa084c26f820f02ea12ec01b41799ee207ac88d90dc82eb0b4c1c489df1d2d05c60d4809a82df00141c58e5302c600bc24f828f208505b615f8735205200f4048416b857e131c3db8304829300141c58129108e033c26383a91dde03cc19c814880eb01d41dc4097800a194490385cb05f20bf431f8c7321a9019e03389a48123131c04b83a880cb087412180651f3e0564048910e82d326947b0829105f208920b3cd070c4633ea0b2c0050b5105861e28f2682bb380438983b121b207920adc1eb1fb2058a0a9c2dd151d05461e19014818b0014062411787da045a0a7c4cb0c8e41f44df414b80223ada0a4c55500d6060a0a3c00f1e1d05061c281411bde111c6f24141889a112c6ec409d834e027209fce3d03c904f611a8baa826b)))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c06480aa8207069c6c540cb8052032c06782308197017401481df0c4606f46c240ad88323e6a02ec05d00c101ee3118c3680c3033c60e405d8206069c02080c100c200a402e80990c4609cc354870f0c46012406582a118fa05cc80d84b11f26104c03d822f1c4607e46c9405d80c200a402080c1015a1aa4355870f0eb20174546862303e201146c28e79077a432202ec0010d761aac3ac86a90e2e077c31180cb0542042c3f78229099631f459f805d025204bc53440cb8d561d64703822f021639e463e901d0826032c7c9410b8092064c6c240ad834e033c6c54061805202240148061015a1aa438782a7019a040e6bd80cf8c4600a2066c4191c6e3e4c11a84b51b2902b60148061034e02b46bc86a90e1e0a9c71b82351b1d01860148061011102b63118bcc8113188c5d94061811200a40d38041013201840568d7e80c3000436186ab0f66107411a85e102be0182056c1a7005202b404c40cb954e13cc3558769088e42fc1df84030aba129c298851f1556391a056c4190052087c11a8f548133188c6c5408994c600a602080c10112006412a8029033a2dda014c1a70082030404482550716004c00e8c771ada02640568d7103f205cc02481a1032633146b584471ade1344088915d027e144c78e82c302aa1a2401440ad80920e2c59b8d6f0342064c7488cc51ad6029620984d11c2d026600c8baa8113305404481a70082030404c8d6d1ade02360fc8d73014a173c3448f99048e402c3028607092a2acc7518295011a3e8c20b8c770e16280c09e40a59e3a35d4225859c813335c4044c089040235bc2e78d7302fe02360cc8d688113069c04483ab213e305478e81691ae9022660a8d6b1aea28f40ff8b36808b01240c94041813201140d380cd015a032c04680210082188c1388159186d01060468013003a0084065800b088e188c06781f9031e0b240c4810b14b61c5c3ab86c90dc239e40448103077a029408f804101922daa0c7c00b197e063c0648c06831f3ff48f38716819f002c674810b04490236065808d030a188c625408d8d521c5c065800b1d060232065c00b019e008400e80cb185614740c784d11c3609ea0c7ccd1046611140f18bd881970074005818f18b236f40fc80cb0475063e00e851d031e044411940cf982a002c067826d0a8a0ef406784470d561da400583950a3a100c20983a504cd02b604c80ad0042004c0e281f3187a30ac1388c371f3a2ba20f9c1c5015a004c00c80210c46309c5718c1720c22dd20e2c0ad0026007401081a7008a0264066813b038a188c66d80f9021603540f990ab16d63e746e941f3801603246f041c5815a00740d38045013203340e28dbd18b207e40658dc1036236b2065c44b04a2032c7fe41c5815a069c0228099019a002c0c78149819235d2056c1a7008a026406680ad183a052460c81b11845052660f814583f2147435486a31c1638b438787170f4e1bbc0e8900303ca0514191824f049617a417185b70b721a5427b86b0815b069c0228099019a002c35487170292188c046c08d015a0922046c08d044905260228099034e03340678115a15635d2084d0ab1b89033e355876922a2088a066c1c5022a00740668c4318ba31146148bdd03f2033c5f682c909a20522066c00b019a080c0fb40cd803a042422680cd0c4633920e2c1150042004c0e28021003a004c3118c9b1bae37347ce8b64838b36ac6d08079169104566b681150c46310a08ac00b022a03246c84115a06e3632046c6a31cb21aac3b486a90f76094422581ff200e0a0c046808b0bda17c40f9805b090e1fd435987c3015e26b47eb4099808a069c04c8115038a0844010801d0026093461b8bdf22aa2ba2126c01d0c461474005824d04f70324618424d9c3613444cc4211838a045460e83ab0c46084211ec4450811084628e800b0192427c71641c5822a09ec62141158016071400e8211047a045466d810b04d9045611e80130042002c6d18b4b0192045211ec01d0a3a063c08886230467002c0648a3e84230714009801d0042084464d8dcd22aa2d92108c1c50407007431181098016032408441c580161aac3ac876904063a0c06481c5041f393c6bd41c58b56365c2a290bf09da111c3518e590d561da435487bb0389080e0058b13046607de0648dec821336ec6da8cd5089a084204cc0450132080c08489e9026b083c61b4109944e30f204cc045034e07dc101800b0132004c0ff813513d2093408483bb0882287c11e424d8016099a09ac023016a002c0648134813301140d381f70406002c126801d013227a41428623197e042c11e42859b46063c0d88da88133093400e82850132188c033c06716b90a165a38d9f22aa321a126c6ab0ed209344f48285021226ac59c41098996042431184e519c10a165a28da304861104204424d816a0932141c44b080909365a38d9f1b5a454c7484203872a407c6c241f783ee080c116c9e91539080e0fa8dcc83ef0e546eb866f1bd503660fb80d8826b080c6d9410f8b9e1a24087900a8217112c0664045834e042c010801d0026011409a8c43186e2f7c5748f9d187a05661c581e30192111462641358c4604d20a4d1c70d5904d6022810b00262b94022810b003a00840d38135027630945ec8c290a3a052481484c7077a0ea45f484131d7504d6022810b003a) (ReplayFast.packedGroup 6 0x63118001001605240038001051200cc02181c31fc101fe3578126808700cc00382890002134428e8e1b027603e41ca800b019236a406a84c720520ea41de8413138d00ce000800b029200041448007008601fc06080d11fc207e407c83950082077c2f18d6b1ad200cc03c80bd0242089c09980b3039a35ca03fc00b02920e540a280131ad200cc6b54043808235c2003c6230512000400580410052001c021807f0182296406981e90192337203fc1f900fe343c00e86a9028a382c712870f0e2e0aa40e88fff04de0d3c16682530e461cb2021c3951482369400e86ab0eb21da40ae8108800f0a2400081031a1e35ac721801d000d00ce03c8b36800f147435289a91c5a38cc2098441075237f41dd40018c4600a40008391025e000402080291ae206440468baa800309540438201000200a403f8a9f154635a404984d1000e010c5048ec500662eac0608c770826033c59b40938332023673082351ae5021e10080411b4a1aac0898dc280030234043800104020e2c0148cc503222eac00c809303f2051406f869e811b0004100838b008200a466c8191177e024c00c8ebd1b8500066b4800103f2080404380290306010c060911d1c021c4c4df8fff09960b0c78b81d319b9010e010808c800f04446b440018402021c0208cd91b4a008404680c102222efc00380011699001e014819f009a01046d280210756069c0d180b1000e026c12391f90162385401f90b1216e47fc0219130822300840c74087810e010401481a71ada33146b58d71032235440fc8bab1aea025e8d98d728127066c06040879ad208040148cc51ad6403c52b81ad077a11047af8baa80cf1d5c3b3815c8083019c08880930082025c043844503c604b2088c0930042019c6bd40938082025c04980670d561d643b4815d010d024e04b8067012635ea033c6230251010602081290c4605fc4f48111003a004c0334111808204a4311817f00160324088816882ff188c0b9cd8502c33d646bd4129825235ba0aec4451f9239241d7412982c2010404b815d0252134400580c902e6147470d8d7482e7010400580c9012e3f84088802f1aea2cdc1de81c11bfd04a600580c91c86343c00e86ab0ed204a20b0c15d13d235aa0aec04102070e546b440978206188c0d38db5034e05cc04b80131691025e0b9816102ba077c3288097077a0f9c55481ce82e70584020800b019204420b0c041072a069c6d0415d834e08b40d38041072a35e202ed0c918aa058a020c04100ba00a406cc04d036d010606c804101c3008405140d984aa010602080e101b247ba08fc62316c903866b480411ade2cdc10080e100030f140008a2f09521d1c0b040e1805235ac0d680ad815a2eaa06fc1d31ae9010602080f0819f01340b98f448083062c014805d0082033c0708bb30162280c11780df1b29038602a815c819f188c6b7818b0d56033a066c4211bd50106078805d03160104066802901c22ecc63e8d6f035e02c4153811f02fe062466440e18c4601740c58041019a00a45d58c77035e02c425a811f054205fc0708cc5077a2842066c1a11ade35ec63e82a7019906863118d69031f10643558f930ed212ac87d4041831600a402080a51af6015409f8d848083062c0c78623005201045dc81ad1b3d010601481a1096a00a435486ab1f263e8c387874f08263c9c1de8041178106865c381ad190d06666b581ad1755063e0168419047e12d4790874b0eca188c6b58e7d0485062e0d3815e83130b2453681f1007e0bfc50e417f8ca201340ef819f000e026c2208247227242ec029868904c9047e5988aaf0f6d038681d8e15023e07c407086d7229d057e04c8d6c82bb106410f810182023652066c6a90e1e0332052cbb3035a361202ec15d014a00a4009801d003201740af819115a9057e1c58f790346131c5c5415d82be057405281a702d23a442098d8b0372021a0afc0a502ba057c0b4cd6f01b22cfa0afc54d1b0905760528d7b034e02946c580938d561d3c35487b11b2a105c29180931f1105563558d2b1b2904fe0568bb2814b188c052413d8d1219440ae408d8a3a02344d483930315029601480a5004204be00c8d6903222eaa052c1a7018200a46b686ab0ed202946558d72825308f46ba411187de00ba085c1bf1419033e0898d72819708d4210821e814b35a40c88bab1d7a35ca046c6ab1c5a1dec3a784af075a3c9a020c26308f100a602080c10052034c068808d014a30540558c4b17be2fe45f740ab8c463052052c08d0082030401480d1014a00740558d0a814b023460e808d034e0104060802901a6188c1ca800b17d230944f48c271e32032484f408d80820304014808d014a034409640a5803a319a046c0a500820304014808d019e35ba046c0a5034e01040608623011a35b2052c1a70082030401480d1019604b4009801d004203440698623190a322457a8c5313d23a440528f28819701040608029019635bc00586a90e2e042c77a826c8217034c66440cb834e010406080290c460e5406589e91ad1033e0688274811b02346b840cb81a635ac6b68cc509a242fa055c62317bd00a60148041018202ac067819d00322eca055c0cf00ba00a2030c01900422f1202ec0211af5011602281ee8053018402e8029019e06d46c990371b2d00a6014805d0196188c1c58103088e)) (q (ReplayFast.packedGroup 6 0xcc55b80c100f21aac3a780990c462cfc1e28f3d1b2901e604c8079014606d47418d9680f31aac3b4875920a6083a02dc62301b101662e88164806700cc6b5805b00660164022406398560e54612405980b600cc4f4805900f2345c60a8d711ada2cdc0fe80130d3e1af40318e431fc202260458e2e80c7004c35587691ade454408a405b806635ac019805b1a2e35a401090471ada27cc6b9405b836a00cc0028d6d1a2e01e459b8013182a35bc6ba8fe7018206744f48bab1aea01e459b8d171ae207f404b40338066016c05a405f800640642168279081d016e0018ab90146032c02cc0030ba6456c4e284611576036c21540338b3200cc06580b4806700cc53182a7000a017c06280890c462fdc6ca40338066016405a91e100f2016c03180051835018e0028019167a3634053902903fa018a02cc059006702d43118033018a2eca065c62300650166051862300b23652032c9ff00c9013e0278d6c80b30064065403b9bfe0ec45a183c51b0100ae01584630066373c01d8059072a00b202cc02b0076118c1c6800d00b203fc4f9810081ff03fc015803b00b635a207fc03b0056118c0fa403b8056118c019802b00ee00ec54589e900f2404c05e85a3025e016c6b88d751ae62cdc0fe91b301fe2eaa097c02b0203118c58940d98042040201bc01d00262be2015c02b215603648b98d85034e365c6c58445025e35ec01b815d83c631f201bc1a71b16365c09780371af5056e0528d9681b300ac855802b0c4645cc1ca8d691aea35ac06c8d6d02b638fc01b8d0e82b735ac1ca8d691aea03646b680371fc103660058a90805700ac06c410180262d5a06cc0d91b0a03648b981a71b2e362c22281011af604be6cb84451b2a105c51b81e1167e04bc6c94101832204045d98d95083a26b43b087070f563c6c84b85df03e209dc6c940d981b200ae2e78f2f2116097c85190f120161a248958f39005619f433240d98c46069c6b680d9018235ac6ba8d73088a08f43b18e3f0f6a33147f482dd048e3a7c2f8867f1ae103663118d6b0c4645cc0d38d6d1aea35cc22280d91ad2105c0f08a371ae204bc59b415583e240fa086c5d3229500de00e80a4806735bc0198d8a805700dc0159040806f428c0868213006e0e220a2c04d032504fe0588a1c826736f46d18dbf15622ef2097c21502b6432208cc2bb0c6503fe26080fe80bf031402f4105834e003207fce9b1fa63cfc809920081fb07ec0e440f188620f92061c51d1c3501660d18058815f0fd484040ad85ba046481f40a58d561d643b4815c8143003c05386c68083011c05880e50081026e2268fd081170ef403a40719e6e0b7484240659e6e403c27282dd1f59018e1de90c680b7188c019cd1d00b60ffc0198b3f036a365404d8d971b263dbc03881fd0f4e0a9c7c080c318f9016e1ff800d1af603f40aa400d80c635b403c8063001a01166b483951add0036031808b008a0e3400680651ad2016c0d7804d175635c460a841913ee35cc0428d7480b7018c02d8cf2811701e40228063196a353a022c08b008a018c0814045871a016c06081af00c6345c6b480450159022e6b780638c46362c019c07900c600cc311802900ca364a019c0a300c600cc0458623071a3d64006804d183a27dc099408b80b6188c67a40338066018e69886231af63d6402d8cb501820e340d78105027d00f6807903f05ba00f4842405b80c6016c6b640638c46362c02dc07900c6016c04580a5014102ae15f80fe814b0e541d5812f033102860318d6e813f027c204408b9ad2018e311805b1af63d646ca83ab028a029202dc0f102d202ac05089f7004632d460a8d4f025e35d428e91510896094436280630ec6016c71d87b50fea022c2f686b3091e0a0405740a1815605a4078838d184a369c13380651b4a02841288cb51aa905a631180f0825f006c13e40f181e202ac6bd8c1d025e06c403281331b25051600d905b1a5504ce6ca8d97082e02163048084825f01946b08d630362105c6b2844b0c12049478340f1996a02ae07880ab1a3a188c6978417025e3e6a055c0f1071a04cc064851d0c46008405586ab21c634ac6e3413381e200840aa412f8042345a096c417050504a600d8017190902e605c8e6282470f540914127824e004400b8ace824f2bd40078b868087010c57a801318c1010e00e80428223300c0108c24811b47ac59c801118f1017e5c0805f011a2e2200ac1110042005458d41119a4a004c5a24109969a003c5df40ff81ea038e0ed8fdb03b9037e15981da818f0e2412b80c6819f105c70f406581c60e34032800c81671a2438f409b82f206f2048c0910e69024e043816a811b0084560408782da39b202cc05901fd00060e58000806b005401a407788ba3dca021c011163501061d4911700ed00ce311802980023472003cd170003069c0208001000e37a4003808d0002010400e8ca3004237440098b691f3a131c8148ddd07520ef4209902b036a37d2003c08d003a00640108007000200a40d38033193637340218ce514b61c4426390290f321eac1d483bd1bd6104c2da80868067023400c8021000e00040148033002600740108c7d167e35ec66d8a5b0e2e3e743ab87671b0a05748558d96811b023400080411b2502360c28006810f002c0fb40439b9a06445e64033976606446bd40079ade) (ReplayFast.packedGroup 6 0x35ac00b8037008e35a46b98fa31add00560128014808f06d4078803f166e35d400880a4807f063410e8a431ef20fbc7d985cc806f35ac01b8d711ad2007c1e18a251add00de1c580371ae635c460a89fb029100de00b801d007e00dc02381b71ae635c46ba84450c1235bc0208247013e3c7c2688e42808302c4023807f1c5100fe1c58d731ae22cdc0fd83cd038e0522012c18d046e011c01f80b1004900de02380b1036e343402080b11a1a011c1c58037034a0fa408b84bb1e7d010606a8041008e10c421985a3035602da01bc049016211b404e401780be005c01b8da1177636e42108a551b6900de02f8037002e01846d382451781018600b8fa31ad100de00b801d010a1aac3a7801900c200da04ac2190569005e02f8d6b002e0e2c0648d6d014a35d200bc0171755024e7ac81ac80cb01945d9403f843a04fc01f409181fa365a03dc07b15f201ec00b8ad4810b04a45c3801f1771017e00c81050c46007402f8c7d002e2eca02fc05f0716188c048405f8032188c6bd8bb31b0a01846c983c300bd00fe10e818d1486421c01f8eff05fe04c2041c21d00ba0632030c21d031a018402e40779dfe2872036c0c9194d018610e818d0ca2421c04182408033006459b91ef00330074036812700c235a41c58bab00ee069c0648d7300e635b46ba841d1ae2021430486ab182a1ea480980f7077a006203bcd6b071603246ba80a5014d01b603b8093003a188c03d81df176627dc0d380731b2e36546c5806d1b26107480986ab00321ea43d983bd157d024e03b8623003a3a941c580918192365c6c280a50442362a03dc011001e2e2a03bc62300c235ea039c3d9005d01b66cb8c1d1b16049422580a080c347c400e806d1ade069c030406d803a47ac3118bb3034e362c6ca841920463fac6c9874f0f660252032c4190199018663b8bab048a35b202fcf8900b710846ca40598786016201fc1d9210e3bfc01f4059878a2d02021c2b90472077201bc1331b5900760d38043006e00744fb8d74803b00dc00e8d6a808700740af803700b6177402d8e6d03e20afc39a81df1ad6003402181ad1ae6305420b827f050500de01b8623003a050c4fb8d84806f00dc00e87351cda0afc0af862300b2178c31181f103be05cc6c2800d008606b460e827f00ad010e145824119a60df4115401d9cda07c400e806100b635b402f8d71008635d202fce6d03e235cc02f8d7080c3007473681f10c4601646c5806100c7188c6c980431b2d018673681f11b2a364c02fc3c3038d016e01b8d6880b300dc6bd401d806e0eac00e40579b2a30740968d9680a703140064051846e0762021c3c30d12010c1618e57029e18fa021c1e50d5a1c44265879904d500961308170803b39b410b821d057e00743db8651008612fc82e80dd0d120e2431f82db00ae29dc01240158b9e077c3448651002a410431f824700da02cc087847080871edc32884bf01ba0e2434690410c7e03ec057403d897a3f4a01bc00122e6077c0494033a02602f403b85a28057019479b803c80430afc048401d8436037a009c02b0025006603983b8802b1a2432880530c7e11040594013a2e600cc0098019003a0054010811116ee2f641d580371852078c0da909e80430054009802100f60054009801d0066010c311815917bd010e00a8623034e310a00ac013004200546b48015002600740198043088e078c63b4043802a004c00c8043006e35b2021c10d1775005600980e1002a004c019801d0c46362c223815c802b004c2e99067018a043431180608027016c00a809700c630ac04d805f002600cc02185cf00a22a3c7bf8689032e0b4a028c05b012e026c009803300be30ac00a80630086173c61683c30ea62fa412e89cf018e1a240cb4043875630c40218c29213e0144616815300b101464d381e080870e5c1cc852b09223b740218051018a477a04dc05f00b6004c0198097156e026c1de83c321ae30b204dcc2b17ea30a428e8e21185d025e02d843a80bf016c00a813480870e3c021405b80b635bc02d8033156e017c35580971b72111c71684ad217d025e0898d6c80bf016c00a8d6880b700cc00a8013034e188c35587691af6016c6c5404380a2010a02dc54522ae0ef41e1841721ae37ca021c0d11eb9005600a80431829016678c8be880870054019810d0d561d643b48e4f1ad9005621d8033002a1aac3b487591c9d00de06285d300bd0056311810d1b15004e04b801323ea025c02c8037002a010c05f838b032900de01b805b012d00de019809b088e025c31181e3006d026e04b8013021a047a04bc097013600cc61580c100c63ec4572869f0ea6380435e8be9202202b204bc0c10066026c0658447019e025c50d8da6812f025c6b440cf968a2d3c0a88417169a455c3b0874703a9032e04d8ab71ad903060da8033013603046b781e71ae9030604d80a7800a35b204dc43b0066016409d809b154e1a8c3b284470c462cfc5558e2d080a14cc0538d97036a35ec04b8d94814f1a7c7008dff0a8a15741e583c71f5d026e0d3809880f3188c6c94059806601e402c8015008602fc00984c720520ea471a83bd08262d2481581b516a1025e22383c5019d016603c8cf300f2305403c803300b235b47418d6e80b300cc03c8b37021a35a41e2838f013601646ba407980f2004c8f740798876))) (q (q (ReplayFast.packedGroup 6 0x547e78075196a46c41de81f100ce33dc0a5823e802f433402380171f9d00ce00a8fce802745cc000c1cb0026000484c402180421f7481480870a1a10c41fd4031841a3612014c029002500be807903f0e7601c2014d1b100ea07c402b400b80263d3c15f800b0051009626380728047009403a83d5007a168c261802302ee295c036402580ea0f54009803d23620e2c0d990a3202600cc09580ef098605f40364023802611d42d184c302ee01b40128022804f038c0224009808646c409180ef228a002401784e105ae009a017c063236201d4018803d00a2399c65a802f00aa01a40368e7b00f901a6076806b075100be0ee80690089000e001802e80e7000c055406d80063ef2029c00300a5018e001819080c3000c0c9405f80060312028c00323ed01360018f56806b000c01a40458006399201fc003035900de00181a88053000c079402780060472011c00301e9002e02f8e6280130ddc0134007828a000e00186230051000e0018015000d000e01b804d1aae0114001803f1b5d000e0148037009a355c009804500a2000c3ba80091c022d3450683bd00ee3a6a001c0510052134401b804d008a002c01180031b6e01845a680c91b8a0294061801119f9018601b804d0082355a011c037009a355c0098cb5006e01345df8051005213441d58d570026011407c8b4d021246c41038061077a3a6c1d284b1095e144c78a8073036a001422080d5191a008c0a0406180521d4c028404d808e353a01bc0290206005c6a780290026013402880f9196a46c459b81f1040e01cc01b8c76809b005c6a7803f1ad50126700879b011e0ec2014c0490052354a024c06300c2004c7d481df00a203e40368ddd00920134651406d80c23614009806d00f307c48d8406d80c6004c02880f9009a01b2039c08702f501b60098cb500a203e406a807300f201fc041807b1fa2110403683971935020e03980630006326c036c00b194a071c036407f8296014203cc0630026077c0248af880e7018c00981df077a0f3474d8077009201cc57c407780a203e476b80eb201101ce814806280cf03e4026406380c2004c7d48cb51af636146c9805900ce018c0ed406780c2004c6c28cb51af63ea402c8d9300aa0764031c1f12156069c6cb8d95038e362a030c03f02c200fc80f8da2807f004c02880f9007d017e09b85030771015e1de814a809306d46a98057009101560eb81ed154207aa024c05f0412012400e83ab01ae014407c80d505b2015202fc049003a07b41b181ea80ab3a5c1b583151e9e3ea402880f900be02a4322814d074e3c3433483fb0c4a3a6a024c0d700a203e402a804900f6056c6c5405fa27e3d2c74b805101f2009c34680a902ae19141d38a7680af04346a9405180ae00a402b80511aa5015e31180171a9e014619880d30256015c0288d8480af015c028820c80bb097400e40038006215202bcf37066101561c1837d04824242028c33100263ea4005903f034e032465a81f100aa01446de8db51b7e37040e48b4a80a301541988013196a002c06481a701a601446808a59161e059c00881e680a301541988fe9048e004c00580c9034e3ea46b88d6d1aea01446b9405586623fa41238013196a002c06481a70c46004c7d48d93167e36546cb8d8b079a11144d14051888a027a01fd1b1040a081c03a83d5007e002c064804d00aa014406a8f4b00ae0b4c31b867d0cd1015e74b826906d619a4322867b017501568d890a3006603bc33d84c1023101460ba82bb01b9013665a80212052143405c403f80ea0f541eb8ea1007d01268468aad041201da023cfa9002500a600a8028804f0dd41b291408047013406b8055004604840a38187004e477a020ccb5002500fe8889105023500ee3208138804b0ae40124037879a042a017c049209500967a0825d07120b4412e80ef03d900767a780e900a1006e00d818e802f00048b98015834e005c00a801d14c5005e00a801d18ed005600b80150131005e6b68015804a005c0178015001a27dc8f78f530ed2188c0398d7b0126015a017c015001a00bc59b8f530e9e35a46b98e0f1add00be00a89e9004b009403c8025002a00348f780111ea607ec3d48fed058600bc80784e5037500be0fd90590c463322012c015001a005c0128ee114ae00642208d6f143e33ca012c015001a006459b80251ae21c740fd8d69002a1a7c35e80891989009634f86bd0d561d3c6de8dbf19ae07ec7d38e2f0116368a00cc011166d005e00a800d003100560af8015002e00dc012802f003a1944041868d0082023431f84cb058600fc0f881e50e2e1c4c3ab803b1aee06046c3403f80ba0762017c017002a00dc01280f1007e0de430e8651005e073c3468163077a132c31f81f105860b6c3568cc7020e2cea020c68d208100967d0823700a2077410b80e6802b009405a8037002e3e84012801d002a06d400e8623192604f434f4037804a02d40128017008200dc03c80a3003e188c6ca91d31b2d00de03c80370146007c1e18545087500de02380950146007c3118d95006e105c480404780f2178c051862300c607ec59f4041804a06d402080790c4636546cb89fb1839010600b8025008e06d4020824700f2188c6ca8d97088a3a7c03387ba808f009403c838b0192188c6ca8091167d00de71491db04b209840728388804b) (ReplayFast.packedGroup 4 0x2cfc00283cf0012000468e80151aa647cc00e805d1b2e096c60e844b1c3e105c6ca4009800a000468e80151aa60024018800f18fa011c6c98d95034e294c6c5400f967e00140048031078a000468e80151aa647cc7338e6d057e1cd40f8820b008a364c19e80ef05b2002e024869e80132cfc0008d1d002a354c002800918fa002c7d484b10072364a004c0011a3a00546a98cc9000a47cc59f8fa91b2601e44ee4005800a005c59f80011a3a00546a98d7b0012003c012803118fa00bc0148cc8801f001400b8b3f001e364c1e680091766000468e80151aa635ec1c58ff50ba606d46c58d951b2e1074815400f800a000468e80151aa635ec841820b02dd002600780050002347400a8d531af6018c60e8017167e002463e80471e9e007402581b50d1a364c16c8d8b1b2e00ec225804d144233240148030801300140008d1d002a354c6bd80470011003e0028017167e000468e80151aa635ec0078011176631f400c820b001300240104019800a000468e8017167e00447368c7c802f00040028d1d002a32d46a94005805a005c0098033000a0e2c3118a911ad9001601180050062188c63b81b51aea010400c81e68047004c00285ab00420092002c013006600f4002400980120092002ccb50c4633149028005025600bc3458022807b)) (q (ReplayFast.packedGroup 3 0x32d400a8d4e8007004c00a80090c46353c0048623000e004c1c68005182a00345d5805f0006014c6b68cf323e627dc28e90e31ae900360048623000a411c00d8d6c800f004c0048005072200dc01f8007001e188c0068c7700563d3c15f8026801f004c00a9098800f018400480070c46013a003c009000a12d400f803f000e003c5ca90451769003e0048005096a007c00384190c46384c28e8cf28013000468e80151aa632d40008d1d002a354c00480471b250026004800f00be2ecc0028b3f00b600140008d1d002a354c1c88010801f2cfc00280090002347400a8d530722362c0078065002301bc0158030801f) (q (ReplayFast.packedGroup 2 0x1401a87a70b76191c1698e868007001c0018031001200140058623198a282463b400b800e003c00180310012001463f8a0f1995001e0aa80131f52000c018800d000e002486682dd0015003e00091f0801b004c0008003006200141c883bd00b241b41058080800f00048f98004800300048b980090c46) (ReplayFast.packedGroup 1 0x12004c01980470012000c86680131cda1cd40008f4f000e0afc022833d01de08140f8800f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30927 : (runProg 6 (evenMask 217) (s30927,get4 s30927 0) p30927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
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
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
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
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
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
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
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
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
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
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h57 h66 h67 h85 h89 h105 h114 h115 h118 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
  have good : Claims4 f s30927 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3986,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1014,Z5173,Z1014,Z1014⟩,⟨Z1873,(R (R Z7083 u21 21) u85 85),Z1873,Z1873⟩,(R Z2836 u115 115)⟩,⟨⟨Z308,Z4226,Z308,Z308⟩,⟨(R u32 Z1221 32),Z6155,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2038 48),(R (R (R Z7233 u21 21) u85 85) u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z531,Z4444,Z531,Z531⟩,⟨(R u96 Z1452 96),Z6766,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),(R Z7440 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3464⟩,⟨⟨Z720,Z4702,Z720,Z720⟩,⟨(R u96 Z1650 96),Z6903,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2437 112),(R (R Z7648 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4050,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1035,Z5259,Z1035,Z1035⟩,⟨Z1943,(R (R (R Z7113 u21 21) u85 85) u118 118),Z1943,Z1943⟩,(R Z2892 u118 118)⟩,⟨⟨(R Z351 u67 67),Z4278,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1307,(R (R (R Z6450 u21 21) u85 85) u89 89),Z1307,Z1307⟩,⟨(R u112 Z2074 112),Z7268,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3320⟩,⟨⟨Z567,Z4510,Z567,Z567⟩,⟨(R u32 Z1523 32),Z6798,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2319 u61 61),(R (R (R Z7507 u21 21) u85 85) u118 118),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3536⟩,⟨⟨Z762,Z4779,Z762,Z762⟩,⟨Z1749,Z6953,Z1749,Z1749⟩,⟨(R u112 Z2485 112),(R Z7689 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4114,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5306,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1977,Z7141,Z1977,Z1977⟩,(R u123 (R Z3048 u121 121) 123)⟩,⟨⟨Z395,Z4332,Z395,Z395⟩,⟨(R Z1354 u89 89),Z6606,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u122 Z2179 122),Z7326,(R u122 Z2179 122),(R u122 Z2179 122)⟩,Z3359⟩,⟨⟨Z628,Z4570,Z628,Z628⟩,⟨(R u96 Z1561 96),(R (R Z6823 u21 21) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),(R Z7541 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3618⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5059,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1820,(R (R Z6987 u89 89) u118 118),Z1820,Z1820⟩,⟨Z2673,(R (R Z7714 u89 89) u105 105),Z2673,Z2673⟩,Z3828⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4170,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1194,Z5746,Z1194,Z1194⟩,⟨Z2014,(R Z7204 u89 89),Z2014,Z2014⟩,(R u125 Z3141 125)⟩,⟨⟨(R Z483 u9 9),Z4386,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1413,Z6735,Z1413,Z1413⟩,⟨Z2233,(R Z7355 u105 105),Z2233,Z2233⟩,Z3428⟩,⟨⟨Z676,Z4634,Z676,Z676⟩,⟨(R u96 Z1602 96),(R Z6851 u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2404 48),(R Z7612 u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3661⟩,⟨⟨Z941,Z5116,Z941,Z941⟩,⟨Z1852,Z7049,Z1852,Z1852⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7778 u105 105),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,Z5185,Z1018,Z1018⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7089,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2841⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4238,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1236 96),(R (R Z6246 u21 21) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2045 48),(R Z7240 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u125 (R u123 Z3248 123) 125)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4458,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1463,Z6771,Z1463,Z1463⟩,⟨(R u112 Z2281 112),Z7464,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3489⟩,⟨⟨Z735,Z4718,Z735,Z735⟩,⟨(R u96 Z1658 96),Z6907,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2460 48),(R (R Z7656 u21 21) u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3722⟩⟩,⟨⟨⟨Z157,Z4066,Z157,Z157⟩,⟨Z1039,Z5264,Z1039,Z1039⟩,⟨Z1954,(R Z7120 u89 89),Z1954,Z1954⟩,(R u122 Z2988 122)⟩,⟨⟨Z374,Z4288,Z374,Z374⟩,⟨Z1321,(R (R (R Z6466 u21 21) u85 85) u105 105),Z1321,Z1321⟩,⟨(R u57 Z2086 57),(R Z7283 u118 118),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3326⟩,⟨⟨Z593,Z4526,Z593,Z593⟩,⟨(R u32 Z1533 32),(R Z6807 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u125 Z2337 125),(R Z7514 u89 89),(R u125 Z2337 125),(R u125 Z2337 125)⟩,Z3566⟩,⟨⟨Z767,Z4910,Z767,Z767⟩,⟨(R (R Z1763 u66 66) u114 114),Z6967,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R Z7693 u89 89),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4126,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1154,Z5385,Z1154,Z1154⟩,⟨Z1992,Z7148,Z1992,Z1992⟩,(R (R Z3073 u58 58) u59 59)⟩,⟨⟨Z403,Z4342,Z403,Z403⟩,⟨Z1374,Z6717,Z1374,Z1374⟩,⟨(R Z2184 u105 105),(R (R (R Z7336 u21 21) u85 85) u105 105),(R Z2184 u105 105),(R Z2184 u105 105)⟩,Z3388⟩,⟨⟨Z647,Z4586,Z647,Z647⟩,⟨(R u32 Z1574 32),(R Z6831 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2377 112),(R Z7552 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5066,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1826,Z6997,Z1826,Z1826⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7734 u105 105),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3832⟩⟩,⟨⟨⟨Z281,Z4182,Z281,Z281⟩,⟨(R Z1198 u85 85),Z5800,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2021,Z7209,Z2021,Z2021⟩,(R u125 (R Z3154 u121 121) 125)⟩,⟨⟨Z498,Z4402,Z498,Z498⟩,⟨(R u32 Z1420 32),(R Z6741 u105 105),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2242,(R Z7377 u105 105),Z2242,Z2242⟩,Z3436⟩,⟨⟨Z680,Z4650,Z680,Z680⟩,⟨(R u96 Z1606 96),(R Z6863 u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z7633 u21 21) u85 85) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3670⟩,⟨⟨Z967,Z5138,Z967,Z967⟩,⟨Z1857,(R Z7057 u89 89),Z1857,Z1857⟩,⟨Z2797,(R Z7797 u105 105),Z2797,Z2797⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4018,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z5211,Z1023,Z1023⟩,⟨Z1923,Z7101,Z1923,Z1923⟩,Z2872⟩,⟨⟨Z330,Z4254,Z330,Z330⟩,⟨(R u96 Z1244 96),(R Z6274 u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),(R Z7244 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z548,Z4478,Z548,Z548⟩,⟨(R (R Z1490 u21 21) u61 61),Z6784,(R (R Z1490 u21 21) u61 61),(R (R Z1490 u21 21) u61 61)⟩,⟨Z2292,Z7491,Z2292,Z2292⟩,Z3498⟩,⟨⟨Z739,Z4734,Z739,Z739⟩,⟨Z1712,Z6928,Z1712,Z1712⟩,⟨(R u48 Z2471 48),(R (R Z7663 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3741⟩⟩,⟨⟨⟨Z161,Z4082,Z161,Z161⟩,⟨Z1108,Z5272,Z1108,Z1108⟩,⟨Z1963,(R Z7124 u89 89),Z1963,Z1963⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩,⟨⟨Z380,Z4302,Z380,Z380⟩,⟨(R Z1333 u58 58),(R (R (R Z6474 u21 21) u85 85) u118 118),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2136,(R (R Z7308 u21 21) u85 85),Z2136,Z2136⟩,Z3333⟩,⟨⟨Z612,Z4538,Z612,Z612⟩,⟨(R u96 Z1547 96),(R Z6811 u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),(R Z7518 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3591⟩,⟨⟨Z774,Z4929,Z774,Z774⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6974 u21 21) u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2647,(R (R Z7700 u89 89) u118 118),Z2647,Z2647⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4142,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1167,Z5464,Z1167,Z1167⟩,⟨Z2001,(R Z7163 u118 118),Z2001,Z2001⟩,(R u123 (R u122 Z3080 122) 123)⟩,⟨⟨(R u65 Z437 65),Z4354,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,Z6721,Z1394,Z1394⟩,⟨Z2204,(R Z7343 u89 89),Z2204,Z2204⟩,Z3395⟩,⟨⟨Z660,Z4602,Z660,Z660⟩,⟨(R u32 Z1578 32),(R Z6835 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2387 112),(R (R Z7569 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3642⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5070,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1840,(R Z7022 u118 118),Z1840,Z1840⟩,⟨(R u113 Z2719 113),(R Z7748 u105 105),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3860⟩⟩,⟨⟨⟨Z289,Z4198,Z289,Z289⟩,⟨(R u32 Z1206 32),Z5977,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2025,(R Z7220 u105 105),Z2025,Z2025⟩,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨(R Z507 u66 66),Z4418,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1430 32),Z6751,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),(R Z7404 u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3446⟩,⟨⟨Z697,Z4670,Z697,Z697⟩,⟨(R u32 Z1631 32),Z6887,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2428 112),(R (R (R Z7637 u21 21) u85 85) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3682⟩,⟨⟨Z989,Z5144,Z989,Z989⟩,⟨Z1863,Z7062,Z1863,Z1863⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7808 u118 118),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4034,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1029,Z5242,Z1029,Z1029⟩,⟨Z1931,(R (R Z7109 u21 21) u85 85),Z1931,Z1931⟩,(R Z2887 u118 118)⟩,⟨⟨Z346,Z4266,Z346,Z346⟩,⟨Z1255,(R Z6373 u105 105),Z1255,Z1255⟩,⟨(R u112 Z2067 112),Z7261,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z562 u67 67),Z4494,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1519,(R (R Z6794 u21 21) u85 85),Z1519,Z1519⟩,⟨Z2308,(R (R Z7503 u21 21) u85 85),Z2308,Z2308⟩,Z3506⟩,⟨⟨Z747,Z4757,Z747,Z747⟩,⟨Z1730,(R (R Z6947 u21 21) u85 85),Z1730,Z1730⟩,⟨(R u112 Z2477 112),(R (R (R Z7673 u21 21) u85 85) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3760⟩⟩,⟨⟨⟨Z185,Z4098,Z185,Z185⟩,⟨Z1138,Z5298,Z1138,Z1138⟩,⟨(R Z1973 u118 118),(R Z7132 u118 118),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u123 Z3035 123)⟩,⟨⟨Z386,Z4318,Z386,Z386⟩,⟨Z1350,Z6533,Z1350,Z1350⟩,⟨(R Z2162 u58 58),Z7316,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3341⟩,⟨⟨Z617,Z4556,Z617,Z617⟩,⟨(R u96 Z1557 96),(R (R Z6819 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2359 48),Z7527,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3614⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4971,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6982 u89 89),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7707 u89 89) u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3823⟩⟩,⟨⟨⟨Z262,Z4154,Z262,Z262⟩,⟨Z1184,Z5733,Z1184,Z1184⟩,⟨Z2007,(R Z7191 u89 89),Z2007,Z2007⟩,(R u122 Z3094 122)⟩,⟨⟨Z471,Z4370,Z471,Z471⟩,⟨(R u123 Z1404 123),(R Z6726 u118 118),(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u123 Z2223 123),(R Z7347 u89 89),(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3418⟩,⟨⟨Z668,Z4618,Z668,Z668⟩,⟨(R u32 Z1582 32),Z6842,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2399,(R Z7584 u89 89),Z2399,Z2399⟩,Z3651⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z5091,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1847,(R Z7042 u89 89),Z1847,Z1847⟩,⟨Z2750,Z7770,Z2750,Z2750⟩,Z3864⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4212,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1215 32),Z6035,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2029,(R (R Z7228 u21 21) u85 85),Z2029,Z2029⟩,(R Z3184 u58 58)⟩,⟨⟨Z512,Z4434,Z512,Z512⟩,⟨(R u96 Z1444 96),(R Z6757 u105 105),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2260 48),(R Z7435 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3456⟩,⟨⟨Z714,Z4686,Z714,Z714⟩,⟨(R u96 Z1645 96),Z6892,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2433 112),(R (R Z7644 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3703⟩,⟨⟨Z993,Z5152,Z993,Z993⟩,⟨Z1868,Z7074,Z1868,Z1868⟩,Z2823,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3990,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1015,Z5176,Z1015,Z1015⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z7084 u89 89),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R Z2838 u115 115)⟩,⟨⟨Z309,Z4230,Z309,Z309⟩,⟨(R u96 Z1229 96),Z6202,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2039 48),(R (R Z7234 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4446,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1456 96),(R Z6768 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2275 112),Z7447,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3465⟩,⟨⟨Z721,Z4706,Z721,Z721⟩,⟨(R u96 Z1652 96),Z6904,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2453,(R (R Z7652 u21 21) u85 85),Z2453,Z2453⟩,Z3716⟩⟩,⟨⟨⟨Z141,Z4054,Z141,Z141⟩,⟨Z1036,Z5261,Z1036,Z1036⟩,⟨Z1946,(R (R Z7114 u21 21) u85 85),Z1946,Z1946⟩,(R u57 (R u49 Z2913 49) 57)⟩,⟨⟨(R Z352 u67 67),Z4280,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1309,(R (R (R Z6451 u21 21) u85 85) u89 89),Z1309,Z1309⟩,⟨(R u112 Z2076 112),(R Z7272 u105 105),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3321⟩,⟨⟨Z588,Z4514,Z588,Z588⟩,⟨(R u32 Z1530 32),(R Z6799 u105 105),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u125 Z2329 125),(R (R Z7508 u21 21) u85 85),(R u125 Z2329 125),(R u125 Z2329 125)⟩,Z3540⟩,⟨⟨Z763,Z4854,Z763,Z763⟩,⟨(R Z1759 u114 114),(R Z6954 u118 118),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2487 112),(R (R Z7690 u89 89) u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4118,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5368,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1981,(R Z7145 u105 105),Z1981,Z1981⟩,(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩,⟨⟨Z398,Z4334,Z398,Z398⟩,⟨Z1360,Z6613,Z1360,Z1360⟩,⟨Z2180,Z7328,Z2180,Z2180⟩,Z3372⟩,⟨⟨Z634,Z4574,Z634,Z634⟩,⟨Z1570,(R (R Z6825 u21 21) u85 85),Z1570,Z1570⟩,⟨(R u48 Z2364 48),Z7542,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3619⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5060,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1821,(R Z6988 u89 89),Z1821,Z1821⟩,⟨Z2674,(R (R Z7718 u89 89) u118 118),Z2674,Z2674⟩,Z3829⟩⟩,⟨⟨⟨Z275,Z4172,Z275,Z275⟩,⟨(R Z1195 u85 85),Z5757,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2016,Z7205,Z2016,Z2016⟩,(R u125 Z3147 125)⟩,⟨⟨Z488,Z4390,Z488,Z488⟩,⟨(R u32 Z1414 32),(R (R Z6736 u21 21) u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u123 Z2234 123),Z7364,(R u123 Z2234 123),(R u123 Z2234 123)⟩,Z3432⟩,⟨⟨Z677,Z4638,Z677,Z677⟩,⟨(R u96 Z1603 96),Z6852,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2405 48),(R (R Z7613 u105 105) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3663⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5122,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1853,Z7054,Z1853,Z1853⟩,⟨Z2787,(R Z7782 u118 118),Z2787,Z2787⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,Z5186,Z1019,Z1019⟩,⟨Z1899,Z7091,Z1899,Z1899⟩,Z2864⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4242,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1238 96),(R Z6266 u105 105),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),(R (R Z7241 u89 89) u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u125 (R u123 Z3249 123) 125)⟩,⟨⟨Z542,Z4462,Z542,Z542⟩,⟨Z1472,Z6773,Z1472,Z1472⟩,⟨(R u112 Z2285 112),(R Z7468 u105 105),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3491⟩,⟨⟨Z736,Z4722,Z736,Z736⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6910 u105 105),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2461 48),(R (R (R Z7660 u21 21) u85 85) u105 105),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3733⟩⟩,⟨⟨⟨Z158,Z4070,Z158,Z158⟩,⟨Z1040,Z5265,Z1040,Z1040⟩,⟨Z1955,(R (R Z7121 u89 89) u105 105),Z1955,Z1955⟩,(R u122 Z2991 122)⟩,⟨⟨Z377,Z4290,Z377,Z377⟩,⟨Z1324,(R (R (R Z6467 u21 21) u85 85) u105 105),Z1324,Z1324⟩,⟨(R u57 Z2089 57),(R Z7296 u89 89),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3327⟩,⟨⟨Z595,Z4530,Z595,Z595⟩,⟨(R u32 Z1534 32),Z6808,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u125 Z2341 125),(R (R Z7515 u89 89) u105 105),(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3572⟩,⟨⟨Z768,Z4916,Z768,Z768⟩,⟨Z1765,(R (R (R Z6971 u21 21) u85 85) u89 89),Z1765,Z1765⟩,⟨Z2628,(R Z7697 u89 89),Z2628,Z2628⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4130,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1155,Z5398,Z1155,Z1155⟩,⟨Z1993,(R Z7152 u105 105),Z1993,Z1993⟩,(R (R Z3075 u58 58) u59 59)⟩,⟨⟨Z404,Z4344,Z404,Z404⟩,⟨Z1377,Z6718,Z1377,Z1377⟩,⟨Z2189,(R (R Z7337 u21 21) u85 85),Z2189,Z2189⟩,Z3392⟩,⟨⟨Z648,Z4590,Z648,Z648⟩,⟨(R u32 Z1575 32),(R (R Z6832 u89 89) u105 105),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2378 112),Z7553,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3635⟩,⟨⟨Z883,Z5067,Z883,Z883⟩,⟨Z1827,(R Z7004 u118 118),Z1827,Z1827⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7736 u118 118),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3854⟩⟩,⟨⟨⟨Z282,Z4186,Z282,Z282⟩,⟨(R Z1200 u85 85),Z5883,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2022,Z7211,Z2022,Z2022⟩,(R u125 (R Z3156 u121 121) 125)⟩,⟨⟨Z501,Z4406,Z501,Z501⟩,⟨(R u32 Z1424 32),Z6742,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2243 48),(R Z7379 u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3437⟩,⟨⟨Z692,Z4658,Z692,Z692⟩,⟨(R u96 Z1607 96),(R Z6865 u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2409 48),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3671⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5139,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1858,Z7059,Z1858,Z1858⟩,⟨Z2807,(R (R Z7798 u105 105) u118 118),Z2807,Z2807⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4022,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1024,Z5217,Z1024,Z1024⟩,⟨Z1924,Z7103,Z1924,Z1924⟩,Z2873⟩,⟨⟨Z334,Z4258,Z334,Z334⟩,⟨(R u96 Z1245 96),Z6278,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),(R Z7250 u105 105),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z557,Z4482,Z557,Z557⟩,⟨(R u125 Z1502 125),(R Z6786 u105 105),(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨Z2295,(R Z7494 u105 105),Z2295,Z2295⟩,Z3500⟩,⟨⟨Z740,Z4737,Z740,Z740⟩,⟨Z1723,Z6933,Z1723,Z1723⟩,⟨(R u112 Z2472 112),(R (R (R Z7667 u21 21) u85 85) u105 105),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3756⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4086,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1113,Z5280,Z1113,Z1113⟩,⟨Z1968,Z7128,Z1968,Z1968⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩,⟨⟨Z382,Z4306,Z382,Z382⟩,⟨Z1347,(R (R Z6478 u21 21) u85 85),Z1347,Z1347⟩,⟨Z2141,Z7311,Z2141,Z2141⟩,Z3335⟩,⟨⟨Z613,Z4542,Z613,Z613⟩,⟨(R u96 Z1548 96),Z6812,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),Z7522,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3595⟩,⟨⟨Z775,Z4932,Z775,Z775⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z6975 u21 21) u85 85) u105 105),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2648,(R Z7701 u89 89),Z2648,Z2648⟩,Z3817⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4146,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R Z1172 u21 21),Z5603,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2002,(R Z7177 u89 89),Z2002,Z2002⟩,(R u123 (R u122 Z3081 122) 123)⟩,⟨⟨(R u65 Z443 65),Z4358,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u123 Z1395 123),Z6722,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2207,(R Z7344 u89 89),Z2207,Z2207⟩,Z3397⟩,⟨⟨Z665,Z4606,Z665,Z665⟩,⟨(R u32 Z1579 32),Z6839,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2388 112),(R (R (R Z7571 u21 21) u85 85) u105 105),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3644⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5071,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1843,Z7023,Z1843,Z1843⟩,⟨(R u125 (R u113 Z2724 113) 125),(R Z7750 u105 105),(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩,Z3861⟩⟩,⟨⟨⟨Z293,Z4202,Z293,Z293⟩,⟨(R u32 Z1209 32),Z5995,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2026,Z7221,Z2026,Z2026⟩,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨(R Z509 u66 66),Z4422,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1431 32),(R (R Z6752 u21 21) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2253 48),(R (R (R Z7423 u21 21) u85 85) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3451⟩,⟨⟨Z702,Z4674,Z702,Z702⟩,⟨(R u32 Z1642 32),Z6888,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2429 112),(R (R (R (R Z7638 u21 21) u85 85) u89 89) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3684⟩,⟨⟨Z990,Z5145,Z990,Z990⟩,⟨Z1865,Z7064,Z1865,Z1865⟩,⟨Z2817,(R (R Z7818 u105 105) u118 118),Z2817,Z2817⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4038,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1030,Z5247,Z1030,Z1030⟩,⟨Z1932,(R (R Z7110 u21 21) u85 85),Z1932,Z1932⟩,(R Z2888 u118 118)⟩,⟨⟨(R Z347 u67 67),Z4270,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u57 Z1258 57),Z6377,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u112 Z2070 112),(R Z7265 u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z563 u67 67),Z4498,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1520 32),(R Z6795 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2310,(R (R Z7504 u21 21) u85 85),Z2310,Z2310⟩,Z3510⟩,⟨⟨Z748,Z4763,Z748,Z748⟩,⟨(R (R Z1735 u33 33) u50 50),Z6949,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2478 112),(R (R Z7674 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3761⟩⟩,⟨⟨⟨Z186,Z4102,Z186,Z186⟩,⟨(R Z1142 u85 85),Z5303,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1974 u118 118),Z7133,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u123 Z3044 123)⟩,⟨⟨Z389,Z4322,Z389,Z389⟩,⟨(R u122 Z1351 122),Z6535,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u122 Z2176 122),Z7323,(R u122 Z2176 122),(R u122 Z2176 122)⟩,Z3351⟩,⟨⟨Z618,Z4558,Z618,Z618⟩,⟨(R u96 Z1558 96),(R (R Z6820 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),Z7533,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3615⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5007,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6984 u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7708 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3824⟩⟩,⟨⟨⟨Z263,Z4158,Z263,Z263⟩,⟨Z1191,Z5743,Z1191,Z1191⟩,⟨Z2009,(R Z7195 u105 105),Z2009,Z2009⟩,(R u125 Z3133 125)⟩,⟨⟨Z472,Z4374,Z472,Z472⟩,⟨(R u123 Z1405 123),Z6727,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨Z2224,(R (R Z7348 u89 89) u118 118),Z2224,Z2224⟩,Z3422⟩,⟨⟨Z669,Z4622,Z669,Z669⟩,⟨(R u96 Z1599 96),Z6844,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2401,Z7591,Z2401,Z2401⟩,Z3654⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z5097,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1848,Z7044,Z1848,Z1848⟩,⟨Z2754,(R Z7771 u118 118),Z2754,Z2754⟩,Z3866⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4214,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1216 32),Z6115,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2030,(R (R Z7230 u21 21) u85 85),Z2030,Z2030⟩,(R u125 (R u122 Z3190 122) 125)⟩,⟨⟨Z518,Z4436,Z518,Z518⟩,⟨(R u96 Z1445 96),Z6758,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),(R Z7436 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3460⟩,⟨⟨Z715,Z4690,Z715,Z715⟩,⟨(R u96 Z1646 96),Z6895,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7645 u21 21) u85 85) u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3706⟩,⟨⟨Z999,Z5158,Z999,Z999⟩,⟨Z1869,Z7076,Z1869,Z1869⟩,Z2833,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3994,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1016,Z5183,Z1016,Z1016⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7087,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R Z2839 u115 115)⟩,⟨⟨Z310,Z4234,Z310,Z310⟩,⟨(R u96 Z1232 96),(R Z6206 u105 105),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2041 48),(R Z7238 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4450,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1457 96),Z6769,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2279 112),Z7455,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3467⟩,⟨⟨Z723,Z4710,Z723,Z723⟩,⟨(R u96 Z1653 96),(R (R Z6905 u21 21) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2456 48),(R (R (R Z7653 u21 21) u85 85) u105 105),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3718⟩⟩,⟨⟨⟨Z152,Z4058,Z152,Z152⟩,⟨Z1037,Z5262,Z1037,Z1037⟩,⟨Z1950,(R Z7118 u89 89),Z1950,Z1950⟩,(R u122 Z2984 122)⟩,⟨⟨Z353,Z4282,Z353,Z353⟩,⟨Z1312,(R (R (R Z6452 u21 21) u85 85) u89 89),Z1312,Z1312⟩,⟨Z2079,(R (R Z7273 u105 105) u118 118),Z2079,Z2079⟩,Z3323⟩,⟨⟨Z590,Z4518,Z590,Z590⟩,⟨(R u32 Z1531 32),Z6800,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u125 Z2331 125),(R Z7512 u89 89),(R u125 Z2331 125),(R u125 Z2331 125)⟩,Z3563⟩,⟨⟨Z764,Z4861,Z764,Z764⟩,⟨(R (R Z1761 u66 66) u114 114),Z6965,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u113 Z2517 113),(R Z7691 u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3794⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4122,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1147 u118 118),Z5374,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1989,Z7146,Z1989,Z1989⟩,(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩,⟨⟨Z400,Z4336,Z400,Z400⟩,⟨Z1368,(R Z6630 u105 105),Z1368,Z1368⟩,⟨(R u122 Z2181 122),(R (R (R Z7332 u21 21) u85 85) u89 89),(R u122 Z2181 122),(R u122 Z2181 122)⟩,Z3384⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4578,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1572,(R Z6829 u89 89),Z1572,Z1572⟩,⟨(R u112 Z2375 112),(R Z7546 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3620⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5062,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1822,(R Z6994 u105 105),Z1822,Z1822⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7719 u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3830⟩⟩,⟨⟨⟨Z276,Z4174,Z276,Z276⟩,⟨(R Z1196 u85 85),Z5759,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2017,Z7207,Z2017,Z2017⟩,(R u125 (R Z3152 u121 121) 125)⟩,⟨⟨Z495,Z4394,Z495,Z495⟩,⟨(R u32 Z1418 32),(R Z6737 u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u123 Z2235 123),(R Z7370 u105 105),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3433⟩,⟨⟨Z678,Z4642,Z678,Z678⟩,⟨(R u96 Z1604 96),(R Z6856 u105 105),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2406 48),(R Z7614 u105 105),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3665⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5127,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1854,Z7055,Z1854,Z1854⟩,⟨Z2795,Z7783,Z2795,Z2795⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4010,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1021,Z5197,Z1021,Z1021⟩,⟨Z1920,Z7098,Z1920,Z1920⟩,Z2865⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4246,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1241 96),Z6270,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),(R Z7242 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u125 (R u123 Z3250 123) 125)⟩,⟨⟨Z544,Z4466,Z544,Z544⟩,⟨(R (R Z1488 u21 21) u61 61),Z6775,(R (R Z1488 u21 21) u61 61),(R (R Z1488 u21 21) u61 61)⟩,⟨(R u112 Z2286 112),(R (R Z7489 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3493⟩,⟨⟨Z737,Z4726,Z737,Z737⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6913,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2466 48),(R (R Z7661 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3735⟩⟩,⟨⟨⟨Z159,Z4074,Z159,Z159⟩,⟨Z1041,Z5266,Z1041,Z1041⟩,⟨Z1957,(R Z7122 u89 89),Z1957,Z1957⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩,⟨⟨Z378,Z4294,Z378,Z378⟩,⟨Z1328,(R (R (R Z6468 u21 21) u85 85) u105 105),Z1328,Z1328⟩,⟨(R u57 Z2095 57),(R Z7300 u105 105),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3328⟩,⟨⟨Z600,Z4534,Z600,Z600⟩,⟨(R u32 Z1535 32),Z6809,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2343 u105 105),(R Z7516 u89 89),(R Z2343 u105 105),(R Z2343 u105 105)⟩,Z3577⟩,⟨⟨Z772,Z4923,Z772,Z772⟩,⟨Z1770,(R (R Z6972 u21 21) u85 85),Z1770,Z1770⟩,⟨Z2645,(R (R Z7698 u89 89) u105 105),Z2645,Z2645⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4134,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1165,Z5421,Z1165,Z1165⟩,⟨Z1996,(R Z7154 u105 105),Z1996,Z1996⟩,(R Z3077 u59 59)⟩,⟨⟨Z405,Z4346,Z405,Z405⟩,⟨(R Z1383 u59 59),(R (R Z6719 u21 21) u85 85),(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2191,(R (R (R Z7338 u21 21) u85 85) u118 118),Z2191,Z2191⟩,Z3393⟩,⟨⟨Z651,Z4594,Z651,Z651⟩,⟨(R u32 Z1576 32),(R Z6833 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2385 112),(R Z7557 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3639⟩,⟨⟨Z894,Z5068,Z894,Z894⟩,⟨Z1828,(R Z7009 u105 105),Z1828,Z1828⟩,⟨(R Z2680 u114 114),(R Z7741 u105 105),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3858⟩⟩,⟨⟨⟨Z287,Z4190,Z287,Z287⟩,⟨Z1201,Z5887,Z1201,Z1201⟩,⟨Z2023,Z7217,Z2023,Z2023⟩,(R u125 (R Z3157 u121 121) 125)⟩,⟨⟨Z504,Z4410,Z504,Z504⟩,⟨(R u32 Z1425 32),Z6744,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2247 48),(R (R Z7399 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3439⟩,⟨⟨Z694,Z4662,Z694,Z694⟩,⟨(R u96 Z1608 96),(R Z6869 u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z7635 u21 21) u85 85) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3672⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5141,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1859,Z7060,Z1859,Z1859⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7799 u105 105),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4026,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,Z5230,Z1025,Z1025⟩,⟨Z1929,(R (R (R Z7107 u21 21) u85 85) u89 89),Z1929,Z1929⟩,Z2876⟩,⟨⟨Z335,Z4262,Z335,Z335⟩,⟨(R u96 Z1247 96),(R (R Z6302 u21 21) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),Z7251,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z559 u67 67),Z4486,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u125 Z1508 125),Z6787,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨Z2302,Z7497,Z2302,Z2302⟩,Z3501⟩,⟨⟨Z745,Z4743,Z745,Z745⟩,⟨Z1725,(R (R Z6934 u21 21) u85 85),Z1725,Z1725⟩,⟨(R u112 Z2473 112),(R (R (R (R Z7668 u21 21) u85 85) u105 105) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3758⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4090,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1114,Z5287,Z1114,Z1114⟩,⟨(R Z1971 u118 118),Z7129,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u123 Z3031 123)⟩,⟨⟨Z383,Z4310,Z383,Z383⟩,⟨(R u122 Z1348 122),(R Z6509 u89 89),(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2145,(R Z7313 u105 105),Z2145,Z2145⟩,Z3337⟩,⟨⟨Z614,Z4550,Z614,Z614⟩,⟨(R u96 Z1549 96),Z6814,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),Z7525,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3596⟩,⟨⟨Z777,Z4945,Z777,Z777⟩,⟨Z1796,(R (R (R Z6977 u21 21) u85 85) u118 118),Z1796,Z1796⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7705 u89 89) u105 105),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3820⟩⟩,⟨⟨⟨Z247,Z4148,Z247,Z247⟩,⟨Z1180,Z5658,Z1180,Z1180⟩,⟨Z2004,(R Z7181 u105 105),Z2004,Z2004⟩,(R u123 (R u122 Z3082 122) 123)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4362,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨(R u123 Z1396 123),(R Z6724 u105 105),(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R Z2212 u59 59),(R Z7345 u89 89),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3399⟩,⟨⟨Z666,Z4610,Z666,Z666⟩,⟨(R u32 Z1580 32),Z6840,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2389 112),(R Z7578 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3645⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5072,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1845,(R Z7027 u118 118),Z1845,Z1845⟩,⟨Z2748,(R Z7754 u118 118),Z2748,Z2748⟩,Z3862⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4206,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1210 32),(R Z6002 u105 105),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2027,Z7223,Z2027,Z2027⟩,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨(R Z510 u66 66),Z4430,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1432 32),(R Z6753 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2255 48),(R (R (R Z7427 u21 21) u85 85) u105 105),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3452⟩,⟨⟨Z703,Z4678,Z703,Z703⟩,⟨(R u96 Z1643 96),(R (R Z6889 u21 21) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z7639 u21 21) u85 85) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3699⟩,⟨⟨Z991,Z5146,Z991,Z991⟩,⟨Z1866,(R Z7071 u89 89),Z1866,Z1866⟩,⟨Z2821,(R Z7819 u105 105),Z2821,Z2821⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4042,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1031,Z5253,Z1031,Z1031⟩,⟨Z1934,(R (R (R Z7111 u21 21) u85 85) u105 105),Z1934,Z1934⟩,(R Z2890 u118 118)⟩,⟨⟨(R Z348 u67 67),Z4274,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u57 Z1261 57),Z6425,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u112 Z2071 112),Z7266,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3317⟩,⟨⟨(R Z564 u67 67),Z4502,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1521 32),Z6796,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2313,(R (R (R Z7505 u21 21) u85 85) u105 105),Z2313,Z2313⟩,Z3512⟩,⟨⟨Z749,Z4768,Z749,Z749⟩,⟨(R (R Z1736 u33 33) u50 50),Z6951,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2480 112),(R (R (R Z7678 u21 21) u85 85) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3762⟩⟩,⟨⟨⟨Z187,Z4106,Z187,Z187⟩,⟨(R (R Z1143 u85 85) u118 118),Z5304,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R Z1975 u118 118),(R Z7138 u105 105),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩,⟨⟨Z391,Z4326,Z391,Z391⟩,⟨(R u122 Z1352 122),(R Z6549 u118 118),(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2177,Z7324,Z2177,Z2177⟩,Z3352⟩,⟨⟨Z621,Z4562,Z621,Z621⟩,⟨(R u96 Z1559 96),(R (R Z6821 u21 21) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),(R Z7539 u105 105),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3616⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5055,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1818,(R (R Z6985 u89 89) u105 105),Z1818,Z1818⟩,⟨Z2671,(R (R Z7712 u89 89) u105 105),Z2671,Z2671⟩,Z3825⟩⟩,⟨⟨⟨Z265,Z4162,Z265,Z265⟩,⟨Z1192,Z5744,Z1192,Z1192⟩,⟨Z2010,Z7202,Z2010,Z2010⟩,(R u125 Z3134 125)⟩,⟨⟨Z475,Z4378,Z475,Z475⟩,⟨(R u123 Z1406 123),Z6732,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u123 Z2225 123),(R Z7349 u89 89),(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3424⟩,⟨⟨Z670,Z4626,Z670,Z670⟩,⟨(R u96 Z1600 96),(R Z6849 u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2402 48),Z7599,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3656⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z5100,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1850,Z7045,Z1850,Z1850⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7776 u105 105),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3868⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4218,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1218 32),(R Z6127 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2032 48),(R (R (R Z7231 u21 21) u85 85) u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u125 (R u122 Z3191 122) 125)⟩,⟨⟨Z519,Z4438,Z519,Z519⟩,⟨(R u96 Z1450 96),Z6760,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),(R Z7438 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3462⟩,⟨⟨Z716,Z4694,Z716,Z716⟩,⟨(R u96 Z1648 96),(R Z6896 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2435 112),(R (R Z7646 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3708⟩,⟨⟨Z1005,Z5160,Z1005,Z1005⟩,⟨Z1870,Z7078,Z1870,Z1870⟩,(R Z2834 u115 115),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3998,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1017,Z5184,Z1017,Z1017⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7088 u105 105),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2840⟩,⟨⟨Z320,Z4236,Z320,Z320⟩,⟨(R u96 Z1235 96),Z6209,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2044 48),(R Z7239 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z3236 u59 59)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4454,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z6770,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2280 112),(R Z7461 u105 105),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3488⟩,⟨⟨Z724,Z4714,Z724,Z724⟩,⟨(R u96 Z1655 96),(R Z6906 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2458 48),(R (R (R Z7655 u21 21) u85 85) u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3719⟩⟩,⟨⟨⟨Z156,Z4062,Z156,Z156⟩,⟨Z1038,Z5263,Z1038,Z1038⟩,⟨Z1951,(R Z7119 u89 89),Z1951,Z1951⟩,(R u122 Z2985 122)⟩,⟨⟨Z354,Z4286,Z354,Z354⟩,⟨Z1315,(R (R (R Z6465 u21 21) u85 85) u105 105),Z1315,Z1315⟩,⟨Z2084,(R Z7274 u105 105),Z2084,Z2084⟩,Z3325⟩,⟨⟨Z591,Z4522,Z591,Z591⟩,⟨(R u32 Z1532 32),Z6802,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u125 Z2335 125),(R Z7513 u89 89),(R u125 Z2335 125),(R u125 Z2335 125)⟩,Z3564⟩,⟨⟨Z765,Z4904,Z765,Z765⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z6966 u118 118),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u113 Z2520 113),(R (R Z7692 u89 89) u118 118),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4124,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1148,Z5383,Z1148,Z1148⟩,⟨Z1990,(R Z7147 u118 118),Z1990,Z1990⟩,Z3052⟩,⟨⟨Z401,Z4338,Z401,Z401⟩,⟨Z1371,Z6714,Z1371,Z1371⟩,⟨(R u122 Z2182 122),(R (R Z7334 u21 21) u85 85),(R u122 Z2182 122),(R u122 Z2182 122)⟩,Z3385⟩,⟨⟨Z646,Z4582,Z646,Z646⟩,⟨(R u32 Z1573 32),(R Z6830 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2376 112),(R Z7548 u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5064,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1825,(R Z6996 u118 118),Z1825,Z1825⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7723 u89 89) u118 118),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3831⟩⟩,⟨⟨⟨Z277,Z4178,Z277,Z277⟩,⟨(R Z1197 u85 85),Z5797,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2020,(R Z7208 u105 105),Z2020,Z2020⟩,(R u125 (R Z3153 u121 121) 125)⟩,⟨⟨Z497,Z4398,Z497,Z497⟩,⟨(R u32 Z1419 32),Z6739,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2237 u105 105),Z7371,(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3434⟩,⟨⟨Z679,Z4646,Z679,Z679⟩,⟨(R u96 Z1605 96),Z6857,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2407 48),Z7619,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3668⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5133,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1856,(R (R Z7056 u21 21) u85 85),Z1856,Z1856⟩,⟨Z2796,(R Z7787 u118 118),Z2796,Z2796⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4014,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1022,Z5203,Z1022,Z1022⟩,⟨Z1922,Z7099,Z1922,Z1922⟩,Z2866⟩,⟨⟨Z328,Z4250,Z328,Z328⟩,⟨(R u96 Z1242 96),Z6272,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),(R (R Z7243 u89 89) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u125 Z3252 125)⟩,⟨⟨Z545,Z4474,Z545,Z545⟩,⟨(R Z1489 u61 61),(R Z6782 u89 89),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u112 Z2287 112),(R Z7490 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3495⟩,⟨⟨Z738,Z4730,Z738,Z738⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6927 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2467 48),(R (R (R Z7662 u21 21) u85 85) u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3737⟩⟩,⟨⟨⟨Z160,Z4078,Z160,Z160⟩,⟨Z1095,Z5267,Z1095,Z1095⟩,⟨Z1959,(R (R Z7123 u89 89) u118 118),Z1959,Z1959⟩,(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩,⟨⟨Z379,Z4298,Z379,Z379⟩,⟨(R Z1330 u58 58),(R (R Z6470 u21 21) u85 85),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7307,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3331⟩,⟨⟨Z605,Z4536,Z605,Z605⟩,⟨(R u96 Z1546 96),Z6810,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2348,(R (R Z7517 u89 89) u118 118),Z2348,Z2348⟩,Z3589⟩,⟨⟨Z773,Z4926,Z773,Z773⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6973 u21 21) u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2646,(R Z7699 u89 89),Z2646,Z2646⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4138,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1166,Z5459,Z1166,Z1166⟩,⟨Z1998,Z7159,Z1998,Z1998⟩,(R Z3078 u58 58)⟩,⟨⟨(R u65 Z434 65),Z4350,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1385 u59 59),(R Z6720 u89 89),(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨Z2193,(R (R Z7339 u21 21) u85 85),Z2193,Z2193⟩,Z3394⟩,⟨⟨Z654,Z4598,Z654,Z654⟩,⟨(R u32 Z1577 32),(R (R Z6834 u89 89) u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2386 112),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3641⟩,⟨⟨Z895,Z5069,Z895,Z895⟩,⟨Z1834,(R (R Z7017 u105 105) u118 118),Z1834,Z1834⟩,⟨(R u125 (R u113 Z2718 113) 125),(R Z7743 u118 118),(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩,Z3859⟩⟩,⟨⟨⟨Z288,Z4194,Z288,Z288⟩,⟨(R u32 Z1203 32),Z5955,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2024,Z7219,Z2024,Z2024⟩,Z3158⟩,⟨⟨(R Z506 u66 66),Z4414,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1426 32),Z6750,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),Z7401,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3445⟩,⟨⟨Z695,Z4666,Z695,Z695⟩,⟨(R u32 Z1628 32),Z6870,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2411 48),(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3680⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5143,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1860,(R Z7061 u105 105),Z1860,Z1860⟩,⟨(R Z2812 u51 51),Z7804,(R Z2812 u51 51),(R Z2812 u51 51)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4030,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1028,Z5236,Z1028,Z1028⟩,⟨Z1930,(R (R Z7108 u21 21) u85 85),Z1930,Z1930⟩,Z2885⟩,⟨⟨Z336,Z4264,Z336,Z336⟩,⟨Z1250,Z6315,Z1250,Z1250⟩,⟨(R u112 Z2065 112),(R Z7258 u105 105),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z560 u67 67),Z4490,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),Z6793,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2304,(R (R (R Z7501 u21 21) u85 85) u89 89),Z2304,Z2304⟩,Z3505⟩,⟨⟨Z746,Z4751,Z746,Z746⟩,⟨Z1727,Z6942,Z1727,Z1727⟩,⟨(R u112 Z2474 112),(R (R (R Z7669 u21 21) u85 85) u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3759⟩⟩,⟨⟨⟨Z184,Z4094,Z184,Z184⟩,⟨Z1133,Z5293,Z1133,Z1133⟩,⟨Z1972,(R Z7130 u105 105),Z1972,Z1972⟩,(R u123 Z3032 123)⟩,⟨⟨Z385,Z4314,Z385,Z385⟩,⟨(R u122 Z1349 122),(R Z6510 u89 89),(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R Z2159 u58 58),Z7314,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3339⟩,⟨⟨Z616,Z4554,Z616,Z616⟩,⟨(R u96 Z1556 96),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),(R Z7526 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3613⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4948,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z6978 u21 21) u85 85),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7706 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3821⟩⟩,⟨⟨⟨Z261,Z4150,Z261,Z261⟩,⟨Z1181,Z5720,Z1181,Z1181⟩,⟨Z2006,Z7184,Z2006,Z2006⟩,(R u122 Z3092 122)⟩,⟨⟨Z459,Z4366,Z459,Z459⟩,⟨Z1403,Z6725,Z1403,Z1403⟩,⟨(R Z2214 u59 59),(R (R Z7346 u89 89) u105 105),(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3417⟩,⟨⟨Z667,Z4614,Z667,Z667⟩,⟨(R u32 Z1581 32),(R Z6841 u105 105),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2390 112),(R Z7582 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3649⟩,⟨⟨Z920,Z5083,Z920,Z920⟩,⟨Z1846,(R (R Z7041 u21 21) u85 85),Z1846,Z1846⟩,⟨Z2749,(R Z7769 u105 105),Z2749,Z2749⟩,Z3863⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4210,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1212 32),Z6005,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2028,(R (R (R Z7227 u21 21) u85 85) u89 89),Z2028,Z2028⟩,(R Z3182 u61 61)⟩,⟨⟨(R Z511 u66 66),Z4432,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1440 96),Z6754,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2259 48),(R (R (R Z7429 u21 21) u85 85) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3455⟩,⟨⟨Z704,Z4682,Z704,Z704⟩,⟨(R u96 Z1644 96),(R Z6890 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2432 112),(R (R Z7643 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3701⟩,⟨⟨Z992,Z5147,Z992,Z992⟩,⟨Z1867,Z7073,Z1867,Z1867⟩,⟨Z2822,(R Z7833 u118 118),Z2822,Z2822⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4046,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1034,Z5258,Z1034,Z1034⟩,⟨Z1941,(R (R Z7112 u21 21) u85 85),Z1941,Z1941⟩,Z2891⟩,⟨⟨(R Z349 u67 67),Z4276,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u57 Z1267 57),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u112 Z2073 112),(R Z7267 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3319⟩,⟨⟨Z565,Z4506,Z565,Z565⟩,⟨(R u32 Z1522 32),Z6797,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2318 u61 61),(R (R Z7506 u21 21) u85 85),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3515⟩,⟨⟨Z761,Z4773,Z761,Z761⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6952 u105 105),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R Z7688 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4110,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5305,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R Z1976 u118 118),Z7139,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩,⟨⟨Z392,Z4330,Z392,Z392⟩,⟨(R u122 Z1353 122),(R Z6602 u105 105),(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u122 Z2178 122),(R Z7325 u105 105),(R u122 Z2178 122),(R u122 Z2178 122)⟩,Z3357⟩,⟨⟨Z622,Z4566,Z622,Z622⟩,⟨(R u96 Z1560 96),(R (R (R Z6822 u21 21) u85 85) u105 105),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),Z7540,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3617⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5058,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1819,(R Z6986 u89 89),Z1819,Z1819⟩,⟨Z2672,(R (R (R Z7713 u89 89) u105 105) u118 118),Z2672,Z2672⟩,Z3826⟩⟩,⟨⟨⟨Z267,Z4166,Z267,Z267⟩,⟨Z1193,Z5745,Z1193,Z1193⟩,⟨Z2013,(R (R Z7203 u21 21) u85 85),Z2013,Z2013⟩,(R u125 Z3135 125)⟩,⟨⟨Z478,Z4382,Z478,Z478⟩,⟨(R Z1407 u89 89),Z6734,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u123 Z2232 123),Z7353,(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3427⟩,⟨⟨Z671,Z4630,Z671,Z671⟩,⟨(R u96 Z1601 96),Z6850,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2403 48),(R Z7605 u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3660⟩,⟨⟨Z936,Z5110,Z936,Z936⟩,⟨Z1851,(R Z7046 u105 105),Z1851,Z1851⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7777 u105 105) u118 118),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3873⟩⟩,⟨⟨⟨Z300,Z4222,Z300,Z300⟩,⟨(R u32 Z1219 32),(R Z6143 u105 105),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2035 48),(R (R Z7232 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3211⟩,⟨⟨Z522,Z4442,Z522,Z522⟩,⟨(R u96 Z1451 96),Z6765,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2273 112),(R (R Z7439 u89 89) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3463⟩,⟨⟨Z719,Z4698,Z719,Z719⟩,⟨(R u96 Z1649 96),Z6897,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z7647 u21 21) u85 85) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3710⟩,⟨⟨Z1010,Z5163,Z1010,Z1010⟩,⟨Z1871,Z7082,Z1871,Z1871⟩,(R Z2835 u115 115),Z3982⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30927 ok30927)
