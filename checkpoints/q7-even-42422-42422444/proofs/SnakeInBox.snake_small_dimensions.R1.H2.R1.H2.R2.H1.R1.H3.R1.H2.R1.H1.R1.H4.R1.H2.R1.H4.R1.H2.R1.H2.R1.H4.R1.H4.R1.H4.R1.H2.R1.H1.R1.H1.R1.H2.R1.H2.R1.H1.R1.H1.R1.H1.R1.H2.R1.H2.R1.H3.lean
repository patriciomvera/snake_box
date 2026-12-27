import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s10954 : Store4 := (node (node (node (node (node (lf 90117) (lf 9076798002144061571222) (lf 891789696731136012) (lf 90117)) (node (lf 270367) (lf 136355885252788) (lf 82471559774230) (lf 270367)) (node (lf 65424633258023) (lf 3195179) (lf 115456103563314) (lf 65424633258023)) (node (lf 110514274869385) (lf 1116976278525206552) (lf 110514274869385) (lf 110514274869385))) (node (node (lf 1138699) (lf 14832853197) (lf 9076743917160580661260) (lf 1138699)) (node (lf 12215189671) (lf 136905641238713) (lf 135247849472026) (lf 12215189671)) (node (lf 1007643) (lf 3260741) (lf 115456103776338) (lf 1007643)) (node (lf 13758931085) (lf 1117004865827602499) (lf 13758931085) (lf 13758931085))) (node (node (lf 9961593105864873598986) (lf 1827025) (lf 747675606824828942) (lf 9961593105864873598986)) (node (lf 7315234853) (lf 2105593) (lf 134148606820378) (lf 7315234853)) (node (lf 1548465) (lf 3195235) (lf 1548465) (lf 1548465)) (node (lf 16174948553) (lf 5239505895649074839560) (lf 16174948553) (lf 16174948553))) (node (node (lf 116560313417874) (lf 68726792233005) (lf 747680004065935382) (lf 116560313417874)) (node (lf 16174686383) (lf 3293463) (lf 1044926379994791974) (lf 16174686383)) (node (lf 14228750533) (lf 3375481) (lf 14228750533) (lf 14228750533)) (node (lf 119311307530437) (lf 891787497708077064) (lf 119311307530437) (lf 119311307530437)))) (node (node (node (lf 1204363) (lf 14564384921) (lf 7748380185467472363532) (lf 1204363)) (node (lf 1319057) (lf 1684412239320891446) (lf 8187576346) (lf 1319057)) (node (lf 135802505322663) (lf 3162419) (lf 8188182578) (lf 135802505322663)) (node (lf 128106595131529) (lf 1080956277062393896) (lf 128106595131529) (lf 128106595131529))) (node (node (lf 221195) (lf 14832738461) (lf 9002686725987477143566) (lf 221195)) (node (lf 31338833174565) (lf 8523833435) (lf 107760327360538) (lf 31338833174565)) (node (lf 16980091053) (lf 3227975) (lf 115456909099090) (lf 16980091053)) (node (lf 114912858267791) (lf 1144046255204073539) (lf 114912858267791) (lf 114912858267791))) (node (node (lf 927837191354310794) (lf 1908841) (lf 891790796242960398) (lf 927837191354310794)) (node (lf 12617883788) (lf 3219847) (lf 108856349179940) (lf 12617883788)) (node (lf 581699) (lf 3342691) (lf 581699) (lf 581699)) (node (lf 1522263958689046594) (lf 7748272096877392019464) (lf 1522263958689046594) (lf 1522263958689046594))) (node (node (lf 118209782161559) (lf 69826572574799) (lf 1044917583901573142) (lf 118209782161559)) (node (lf 16174686353) (lf 3408159) (lf 882796794617561126) (lf 16174686353)) (node (lf 118211393167559) (lf 3219847) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832804037) (lf 7748524298456525225992) (lf 14832804037) (lf 14832804037)))) (node (node (node (lf 4630814725) (lf 1794139) (lf 1044912086343630860) (lf 4630814725)) (node (lf 1315079681179164676) (lf 139654621749462) (lf 91267652698138) (lf 1315079681179164676)) (node (lf 3825655833) (lf 3506485) (lf 8560235114981610897478) (lf 3825655833)) (node (lf 1695949) (lf 981879282807103532) (lf 1695949) (lf 1695949))) (node (node (lf 1155085) (lf 14967070927) (lf 882783596853805070) (lf 1155085)) (node (lf 57727112224777) (lf 69827243729007) (lf 115456103563290) (lf 57727112224777)) (node (lf 12819292335) (lf 3195219) (lf 12819292335) (lf 12819292335)) (node (lf 122609439662223) (lf 8855364989270316662824) (lf 122609439662223) (lf 122609439662223))) (node (node (lf 7674638256168252850316) (lf 1621357445551554600) (lf 78073513263118) (lf 7674638256168252850316)) (node (lf 7449468943) (lf 3318163) (lf 945864778902454308) (lf 7449468943)) (node (lf 46734143692805) (lf 3244397) (lf 46734143692805) (lf 46734143692805)) (node (lf 981902380739747986) (lf 675614714251886600) (lf 981902380739747986) (lf 981902380739747986))) (node (node (lf 963870386419851410) (lf 62129856946281) (lf 82471559577622) (lf 963870386419851410)) (node (lf 31339638579237) (lf 3309861) (lf 1044926380397887526) (lf 31339638579237)) (node (lf 14362984647) (lf 756683906732064784) (lf 14362984647) (lf 14362984647)) (node (lf 47834326425623) (lf 9076743914961557405704) (lf 47834326425623) (lf 47834326425623)))) (node (node (node (lf 110512261177481) (lf 14967070931) (lf 7748524300655548481548) (lf 110512261177481)) (node (lf 161631833489447) (lf 2039929) (lf 127550328553498) (lf 161631833489447)) (node (lf 16711622825) (lf 3408193) (lf 1044950569519480914) (lf 16711622825)) (node (lf 1679437) (lf 900815587818102830) (lf 1679437) (lf 1679437))) (node (node (lf 918828891648401546) (lf 14967038111) (lf 1107963581577773070) (lf 918828891648401546)) (node (lf 3154485259) (lf 1056889) (lf 8188166170) (lf 3154485259)) (node (lf 17114325167) (lf 3318163) (lf 17114325167) (lf 17114325167)) (node (lf 14027448465) (lf 10805526554) (lf 14027448465) (lf 14027448465))) (node (node (lf 1728659) (lf 136355549880488) (lf 945833994456023054) (lf 1728659)) (node (lf 104465417232526) (lf 3293449) (lf 115456908869668) (lf 104465417232526)) (node (lf 117111747322053) (lf 3309941) (lf 117111747322053) (lf 117111747322053)) (node (lf 1744981) (lf 74774978183176) (lf 1744981) (lf 1744981))) (node (node (lf 17044242358287) (lf 1153054011328954544) (lf 747680004871340054) (lf 17044242358287)) (node (lf 11363716799950966136882) (lf 3227943) (lf 945864778902454322) (lf 11363716799950966136882)) (node (lf 57729259986953) (lf 1116971880478695440) (lf 57729259986953) (lf 57729259986953)) (node (lf 122609976631495) (lf 7748272099076415275020) (lf 122609976631495) (lf 122609976631495))))) (node (node (node (node (lf 548869) (lf 14564384981) (lf 76974001438732) (lf 548869)) (node (lf 270361) (lf 2023543) (lf 882787998524538902) (lf 270361)) (node (lf 65424633258007) (lf 3244331) (lf 115456908869682) (lf 65424633258007)) (node (lf 128107132035271) (lf 774711499381112872) (lf 128107132035271) (lf 128107132035271))) (node (node (lf 106507) (lf 16980353243) (lf 945832895749701644) (lf 106507)) (node (lf 12215238823) (lf 9445854497302006923448) (lf 8187691034) (lf 12215238823)) (node (lf 11585104751533025017882) (lf 3293509) (lf 1108000964973789266) (lf 11585104751533025017882)) (node (lf 1695823) (lf 1080977167783411779) (lf 1695823) (lf 1695823))) (node (node (lf 113811198713999) (lf 1810641) (lf 7305658328797149446158) (lf 113811198713999)) (node (lf 7315234829) (lf 2105585) (lf 135248118464538) (lf 7315234829)) (node (lf 1515697) (lf 3228003) (lf 1515697) (lf 1515697)) (node (lf 14027399313) (lf 630578717978099720) (lf 14027399313) (lf 14027399313))) (node (node (lf 1237015) (lf 1639378441600868396) (lf 82466727739414) (lf 1237015)) (node (lf 11879686289) (lf 3326231) (lf 91266713272358) (lf 11879686289)) (node (lf 1468216364308684866) (lf 3408249) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 121510330785989) (lf 945830694041829384) (lf 121510330785989) (lf 121510330785989)))) (node (node (node (lf 1196170) (lf 14564368585) (lf 882782497342373900) (lf 1196170)) (node (lf 24741763391493) (lf 1684415537855774774) (lf 91262820859930) (lf 24741763391493)) (node (lf 135801968320663) (lf 3277107) (lf 135248118464562) (lf 135801968320663)) (node (lf 128107132035209) (lf 1144006672785104936) (lf 128107132035209) (lf 128107132035209))) (node (node (lf 9597722763) (lf 6376087583) (lf 675618017618608142) (lf 9597722763)) (node (lf 22542605918217) (lf 2072701) (lf 108859839004698) (lf 22542605918217)) (node (lf 516151) (lf 3293511) (lf 1099005860615454824) (lf 516151)) (node (lf 14966972615) (lf 1144050653250650179) (lf 14966972615) (lf 14966972615))) (node (node (lf 9346855575561) (lf 66528037642281) (lf 945833992576712718) (lf 9346855575561)) (node (lf 1433647) (lf 3227907) (lf 115454224252964) (lf 1433647)) (node (lf 680003) (lf 3178857) (lf 680003) (lf 680003)) (node (lf 1522266157712302146) (lf 8559928836122088685576) (lf 1522266157712302146) (lf 1522266157712302146))) (node (node (lf 118208171532435) (lf 62129856700463) (lf 82470754271254) (lf 118208171532435)) (node (lf 3691421747) (lf 3178789) (lf 7748524314949199642662) (lf 3691421747)) (node (lf 117661570236615) (lf 3391869) (lf 117661570236615) (lf 117661570236615)) (node (lf 16443416773) (lf 891787501197901832) (lf 16443416773) (lf 16443416773)))) (node (node (node (lf 22541666230281) (lf 67626341195859) (lf 76973062111244) (lf 22541666230281)) (node (lf 1315079681447600132) (lf 139654621749430) (lf 107756703334426) (lf 1315079681447600132)) (node (lf 12416639129) (lf 3391803) (lf 945864780647383110) (lf 12416639129)) (node (lf 14698520715) (lf 1080958476085649452) (lf 14698520715) (lf 14698520715))) (node (node (lf 42334217707533) (lf 14967070879) (lf 1044913185855062030) (lf 42334217707533)) (node (lf 128104447402121) (lf 1153061708849987774) (lf 115456908869658) (lf 128104447402121)) (node (lf 12819292319) (lf 3277139) (lf 12819292319) (lf 12819292319)) (node (lf 14027448525) (lf 9372026945722454507560) (lf 14027448525) (lf 14027448525))) (node (node (lf 7674638256168252850312) (lf 132506789159081) (lf 7748524301755060109326) (lf 7674638256168252850312)) (node (lf 61026049777679) (lf 3326211) (lf 115455969345572) (lf 61026049777679)) (node (lf 11953832472922519257092) (lf 3309933) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 117661972979858) (lf 675614719083724808) (lf 117661972979858) (lf 117661972979858))) (node (node (lf 10330573028833030774792) (lf 62129856946225) (lf 82466727821334) (lf 10330573028833030774792)) (node (lf 64325255864371) (lf 3326245) (lf 945863679390810162) (lf 64325255864371)) (node (lf 1646665) (lf 783705504496336912) (lf 1646665) (lf 1646665)) (node (lf 65426781003799) (lf 945830696726446088) (lf 65426781003799) (lf 65426781003799)))) (node (node (node (lf 92369178460297) (lf 122060556427474) (lf 8560235083095773691916) (lf 92369178460297)) (node (lf 161631833538599) (lf 113643749955258445950812216) (lf 7248166938) (lf 161631833538599)) (node (lf 417819) (lf 3178821) (lf 1044950569653698642) (lf 417819)) (node (lf 59929625468997) (lf 1144009971319988270) (lf 59929625468997) (lf 59929625468997))) (node (node (lf 918828892453707914) (lf 17114587343) (lf 78073513066510) (lf 918828892453707914)) (node (lf 385035) (lf 1056881) (lf 134148204118042) (lf 385035)) (node (lf 96718788214909369626001440) (lf 3490145) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14027432137) (lf 17247977498) (lf 14027432137) (lf 14027432137))) (node (node (lf 14161207443) (lf 131957033337000) (lf 9076743918260092289038) (lf 14161207443)) (node (lf 104465350049934) (lf 3293453) (lf 882796790993535014) (lf 104465350049934)) (node (lf 116561924391109) (lf 3211639) (lf 116561924391109) (lf 116561924391109)) (node (lf 48933972369477) (lf 945830694041714696) (lf 48933972369477) (lf 48933972369477))) (node (node (lf 86441664369572614550798350) (lf 2007157) (lf 882787994900512790) (lf 86441664369572614550798350)) (node (lf 1499191) (lf 3309863) (lf 108859839004722) (lf 1499191)) (node (lf 114912455614661) (lf 1143993478645571600) (lf 114912455614661) (lf 114912455614661)) (node (lf 135804116164807) (lf 639588120148426764) (lf 135804116164807) (lf 135804116164807))))) (node (node (node (node (lf 548875) (lf 14564384969) (lf 945832893064970252) (lf 548875)) (node (lf 1319071) (lf 69827109511255) (lf 3355738138) (lf 1319071)) (node (lf 65424633159703) (lf 3309867) (lf 127551536955442) (lf 65424633159703)) (node (lf 128106595147913) (lf 783718698635870248) (lf 128106595147913) (lf 128106595147913))) (node (node (lf 1812062219) (lf 14832804045) (lf 1044912086612508684) (lf 1812062219)) (node (lf 1384489) (lf 9445854496202495295672) (lf 945863679390810138) (lf 1384489)) (node (lf 499765) (lf 3342661) (lf 115456909082706) (lf 499765)) (node (lf 61028197523471) (lf 1135020364117164099) (lf 61028197523471) (lf 61028197523471))) (node (node (lf 927828394321764490) (lf 9445732885817342951584) (lf 7748380186566983991310) (lf 927828394321764490)) (node (lf 59926403915789) (lf 3162371) (lf 945847186716147748) (lf 59926403915789)) (node (lf 9445588753034933305504) (lf 3260771) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16174948497) (lf 7748263089678137262088) (lf 16174948497) (lf 16174948497))) (node (node (lf 1252047977422454807) (lf 1639371844329504812) (lf 882787994900316182) (lf 1252047977422454807)) (node (lf 16174686381) (lf 3490073) (lf 91266847490086) (lf 16174686381)) (node (lf 1468220762355195970) (lf 3506553) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 14295916741) (lf 74774173073416) (lf 14295916741) (lf 14295916741)))) (node (node (node (lf 2483101701) (lf 16711885001) (lf 891789696731332620) (lf 2483101701)) (node (lf 1315079681447624741) (lf 136905775308983) (lf 945847186716147738) (lf 1315079681447624741)) (node (lf 1107989974287310998) (lf 3326259) (lf 945863682075279428) (lf 1107989974287310998)) (node (lf 8560262142083443769480) (lf 783720897659125804) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 1155211) (lf 8523603999) (lf 747675606019424270) (lf 1155211)) (node (lf 57727112241189) (lf 114852675792889672658288700) (lf 1044950569250865178) (lf 57727112241189)) (node (lf 516127) (lf 3342663) (lf 134148606820462) (lf 516127)) (node (lf 13893165199) (lf 1144052852273938499) (lf 13893165199) (lf 13893165199))) (node (node (lf 79724190736521) (lf 62129453998121) (lf 1044913185855258638) (lf 79724190736521)) (node (lf 3154436111) (lf 3285391) (lf 7248166948) (lf 3154436111)) (node (lf 1613893) (lf 3211625) (lf 1613893) (lf 1613893)) (node (lf 1522266157846519874) (lf 639585922064695304) (lf 1522266157846519874) (lf 1522266157846519874))) (node (node (lf 118209782145171) (lf 69826438094895) (lf 1098960780235325462) (lf 118209782145171)) (node (lf 168228903354419) (lf 3195173) (lf 945847188595556390) (lf 168228903354419)) (node (lf 13826064583) (lf 3416479) (lf 13826064583) (lf 13826064583)) (node (lf 1761367) (lf 8560235080896750436360) (lf 1761367) (lf 1761367)))) (node (node (node (lf 40134926082057) (lf 67626072694811) (lf 76973196328972) (lf 40134926082057)) (node (lf 1368103) (lf 136356019486902) (lf 108856349179930) (lf 1368103)) (node (lf 16711622839) (lf 3350935) (lf 945864780781600838) (lf 16711622839)) (node (lf 1794255) (lf 1116987273641484332) (lf 1794255) (lf 1794255))) (node (node (lf 81000834017446539126980612) (lf 14967038159) (lf 78072707760142) (lf 81000834017446539126980612)) (node (lf 1044931881915957384) (lf 140754602934462) (lf 127550731649050) (lf 1044931881915957384)) (node (lf 17114325175) (lf 3293523) (lf 17114325175) (lf 17114325175)) (node (lf 14027448521) (lf 10804936730) (lf 14027448521) (lf 14027448521))) (node (node (lf 7674638256168252833928) (lf 136904835670185) (lf 891790799732785166) (lf 7674638256168252833928)) (node (lf 105015105872015) (lf 3350935) (lf 115456103563300) (lf 105015105872015)) (node (lf 11953868501719538221060) (lf 3244399) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 119860996235410) (lf 74770146344968) (lf 119860996235410) (lf 119860996235410))) (node (node (lf 7969822190145161576584) (lf 140753663492304) (lf 945838390623109142) (lf 7969822190145161576584)) (node (lf 33538661834789) (lf 3162407) (lf 107759522054194) (lf 33538661834789)) (node (lf 44535120453701) (lf 963849490866397200) (lf 44535120453701) (lf 44535120453701)) (node (lf 119311441748167) (lf 639588114645499916) (lf 119311441748167) (lf 119311441748167)))) (node (node (node (lf 109962438246537) (lf 8389369947) (lf 945832894810177548) (lf 109962438246537)) (node (lf 100617059377319) (lf 113643749955257345633878072) (lf 7382384666) (lf 100617059377319)) (node (lf 1007667) (lf 3195205) (lf 9076843034835289964626) (lf 1007667)) (node (lf 14027432133) (lf 927853678659469379) (lf 14027432133) (lf 14027432133))) (node (node (lf 1171471) (lf 106390194915959185433296928) (lf 78068681310222) (lf 1171471)) (node (lf 163830319906826) (lf 2105599) (lf 135247849963546) (lf 163830319906826)) (node (lf 1564861) (lf 3514795) (lf 1564861) (lf 1564861)) (node (lf 16174948557) (lf 10805526578) (lf 16174948557) (lf 16174948557))) (node (node (lf 14295474323) (lf 136355079848104) (lf 945833995261329422) (lf 14295474323)) (node (lf 11879702701) (lf 3244303) (lf 891803990382493734) (lf 11879702701)) (node (lf 13691846853) (lf 3252619) (lf 13691846853) (lf 13691846853)) (node (lf 51132995625029) (lf 747672308289945608) (lf 51132995625029) (lf 51132995625029))) (node (node (lf 122606218043535) (lf 1675407238955171892) (lf 945838390623223830) (lf 122606218043535)) (node (lf 65424767508503) (lf 3326247) (lf 1044950569250865202) (lf 65424767508503)) (node (lf 119310502125765) (lf 783709902542848024) (lf 119310502125765) (lf 119310502125765)) (node (lf 118211661586583) (lf 9002650696090946486284) (lf 118211661586583) (lf 118211661586583))))) (node (node (node (node (lf 141841429250052) (lf 16711885015) (lf 747674507313201164) (lf 141841429250052)) (node (lf 1319065) (lf 1684415537923154006) (lf 115454224138266) (lf 1319065)) (node (lf 135802102669479) (lf 3326251) (lf 8188166194) (lf 135802102669479)) (node (lf 128107132035269) (lf 918826688061136936) (lf 128107132035269) (lf 128107132035269))) (node (node (lf 122891) (lf 14832803997) (lf 675618012786769934) (lf 122891)) (node (lf 26940786663461) (lf 8389615707) (lf 107759522054170) (lf 26940786663461)) (node (lf 8389107765) (lf 3211591) (lf 1108000964973805650) (lf 8389107765)) (node (lf 14027448519) (lf 1135039055815114819) (lf 14027448519) (lf 14027448519))) (node (node (lf 927837190414786698) (lf 2900034) (lf 882783596854001678) (lf 927837190414786698)) (node (lf 11812577420) (lf 3187075) (lf 107756703334436) (lf 11812577420)) (node (lf 565315) (lf 3309923) (lf 565315) (lf 565315)) (node (lf 1728595) (lf 639585917232857096) (lf 1728595) (lf 1728595))) (node (node (lf 1252047979033116695) (lf 1639378441399271468) (lf 945838390623027222) (lf 1252047979033116695)) (node (lf 16174686377) (lf 3359007) (lf 91267652796454) (lf 16174686377)) (node (lf 1468220762757849154) (lf 3187075) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 14564368581) (lf 74774978379784) (lf 14564368581) (lf 14564368581)))) (node (node (node (lf 2483134469) (lf 14564270233) (lf 945832893065084940) (lf 2483134469)) (node (lf 1315075283132653572) (lf 140204310192311) (lf 1107976775717404698) (lf 1315075283132653572)) (node (lf 3825655861) (lf 3391797) (lf 1107993268660912196) (lf 3825655861)) (node (lf 8560262142083443753096) (lf 927836086473351212) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 1171595) (lf 14967070935) (lf 78068681228302) (lf 1171595)) (node (lf 57727112241161) (lf 140754468700348) (lf 115455969345562) (lf 57727112241161)) (node (lf 8523341855) (lf 3162451) (lf 8523341855) (lf 8523341855)) (node (lf 14966972559) (lf 8855337967672552390696) (lf 14966972559) (lf 14966972559))) (node (node (lf 7674566190327676371080) (lf 1621361844068098120) (lf 78072573739022) (lf 7674566190327676371080)) (node (lf 7449468967) (lf 3293443) (lf 8187691044) (lf 7449468967)) (node (lf 46734412161093) (lf 3178861) (lf 46734412161093) (lf 46734412161093)) (node (lf 119861130461395) (lf 675614712641273864) (lf 119861130461395) (lf 119861130461395))) (node (node (lf 118209782210711) (lf 1648379043718479918) (lf 1107967979624284182) (lf 118209782210711)) (node (lf 1482805) (lf 3227941) (lf 945847189400862758) (lf 1482805)) (node (lf 14362935495) (lf 3383707) (lf 14362935495) (lf 14362935495)) (node (lf 65426781003847) (lf 945830695921139720) (lf 65426781003847) (lf 65426781003847)))) (node (node (node (lf 9740205152083120300036) (lf 14832853203) (lf 76974001635340) (lf 9740205152083120300036)) (node (lf 161631296618535) (lf 139654554370230) (lf 115454224252954) (lf 161631296618535)) (node (lf 12416622745) (lf 3375425) (lf 945864781586907206) (lf 12416622745)) (node (lf 119860593524874) (lf 1144008871808360492) (lf 119860593524874) (lf 119860593524874))) (node (node (lf 918820095555379338) (lf 17114587351) (lf 1098956382188814350) (lf 918820095555379338)) (node (lf 1044936279962468488) (lf 1056893) (lf 127551536955418) (lf 1044936279962468488)) (node (lf 12819226783) (lf 3342675) (lf 12819226783) (lf 12819226783)) (node (lf 16174948559) (lf 17247387674) (lf 16174948559) (lf 16174948559))) (node (node (lf 1237139) (lf 136355549880520) (lf 8560235084195285319694) (lf 1237139)) (node (lf 96768768655502) (lf 3514795) (lf 1108000964973576228) (lf 96768768655502)) (node (lf 11953868503918561476612) (lf 3285391) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 119861130453138) (lf 945830694041632776) (lf 119861130453138) (lf 119861130453138))) (node (node (lf 6107160603) (lf 140753663295664) (lf 82471559659542) (lf 6107160603)) (node (lf 64324987412517) (lf 3211559) (lf 107760327360562) (lf 64324987412517)) (node (lf 57729259987013) (lf 1080943082922860560) (lf 57729259987013) (lf 57729259987013)) (node (lf 135804250415303) (lf 639588116256112652) (lf 135804250415303) (lf 135804250415303)))) (node (node (node (lf 900812294652559497) (lf 14832853205) (lf 945832894944395276) (lf 900812294652559497)) (node (lf 11678318759) (lf 136905775554793) (lf 134148203626522) (lf 11678318759)) (node (lf 8254808091) (lf 3227973) (lf 1044950570459005010) (lf 8254808091)) (node (lf 14832738501) (lf 1080976068271767619) (lf 14832738501) (lf 14832738501))) (node (node (lf 43432789794827) (lf 1827033) (lf 945833992576598030) (lf 43432789794827)) (node (lf 3020201997) (lf 2105597) (lf 8188182554) (lf 3020201997)) (node (lf 1564849) (lf 3162467) (lf 1564849) (lf 1564849)) (node (lf 14027432081) (lf 17247977522) (lf 14027432081) (lf 14027432081))) (node (node (lf 116558702772370) (lf 68727060930637) (lf 1044913187063660558) (lf 116558702772370)) (node (lf 11879702673) (lf 3211543) (lf 945847186716246054) (lf 11879702673)) (node (lf 14228717765) (lf 3277175) (lf 14228717765) (lf 14228717765)) (node (lf 64327135158341) (lf 7748380183268449107976) (lf 64327135158341) (lf 64327135158341))) (node (node (lf 999903581619609750) (lf 138555110105300) (lf 82470754467862) (lf 999903581619609750)) (node (lf 30239992635415) (lf 3162411) (lf 115455969345586) (lf 30239992635415)) (node (lf 128106595147973) (lf 1080947480969371672) (lf 128106595147973) (lf 128106595147973)) (node (lf 135804653068487) (lf 76969169600524) (lf 135804653068487) (lf 135804653068487))))))
set_option maxRecDepth 524288 in
private def p10954 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x246076809082af03dc00881c904fa0cbc2a0831b012609840ab40ed814a15fc07641ef83de049a147c011051d0b060a382ae851f051c123832305820a3a18cc325051d023e0568011028e163c1a4855d05e602e404742c183da049a15ec18502dd0a3e2c08154800f001c1a44075866a01d4104816a824f052c1604035804600d2029c12700a5036e09280da824705ec09140b7801e0af2003c149000d02d605b8143016904be017812e841b016c29a402d805a0a3a043c20d010d0bb608580a284fb03dc13e81c885d30ac414542d9823a0ee2161c5510179095e14f825684f305b40b8817303da09e215ec0bf011d0ade013835c8107020c04081f100c90ace0a4817706d10abe0148006854f05bc0da817085470af4176428f8342065a116c34306aa09ba0e5c14b039506e60bf825a825f06b4022407b845a04bc03d40438372010a064c18502d9031e06381410191082e105820302dd09e60e4854b02a908860b4822102ba08940af418f82da05c4102818e847707c40e4422384460aba021c0df00860142115c23b026a0aca110c559046a057c1018244825708bc095421d84e209920dbc1c104f104b611d82b4825708141104123833e05f41224119804e001a087c1b701c209e2079c1c104e9038e10382a2810f046404340db8256043c18c4077846e01da037c23900de04cc03f4077826a0a3c1594053825a0adc040822b00ee0874153807b05d20b9c1b582c301b60ab40798122806b030c01a82d9017900ee01d803701c6014a1b3c3b706cd08861db82208ab30edc2ac4245876e09120a2c3b70289166e0d085388b2f08442cb4599818602f22c7c0ad0681054e0088152850f163c143430b868a0c2c076454385ee150a166c1f305990ce619c858c8513040c144459783da0732143c2b1050d055e0088156812f02b404b432d80220cb22cac30702c5164e06980968b23033c04b458f86ae0d122c6c011011d0c3605f854106190b5e06782d6817b008c05e458b817e0d24179830c8b130454151458781c209da2b4c2710ad209922c2c049008a160e06f80548b0305cc0b7457f81f602822bec07f009115ee2a880bc8af3039413b457784ee06dc0b6406b847201ac100457583be10da01ac0c3006915ce0e4817303da05ba0c4c18902bd129e08d84a6865b0cb40a9457181f60c222b7c18102dd026605780988adb05fc0ae456b83320eea2b4c34f067d159e0db827684a309c412845658302057a2b1c17b02d915860bf816c868f02ac1a3455b81a202f229fc105013514ce066809a86db05fc0b741518656091c29b85490392153c0a8816486d314cc0b2436782be0574101822504890d7e0ec815e86bb033405e401d809a00721a8c0fb014a0282160c2c1048d0d36060834b81620d1e006808e8673029404f42d985b20c1218bc0cb01790c5607b830981da0c240494313817a0294065809e861b003c047428986560d6c14442c18a920722043c2c1010d055e0a38156853b0ae414e4155828e05520a9c14702a50a6e15c829a82cb05240b24073810601ca156c2b70559001e18a800685c70c5418642e1862a0b8a16dc33905c10b6619c82da85a70ce416c42c386da0c4a15fc35d06a10af61b4834c854b0d9c1a54247868e091a003c2d3000d07260a581c8839b052c0e6407b810201ea0b3c14902cd022616082a4810b02242ad405581120152027c089009d014e044805280a30224028407f810a01fa13bc2c304ed09d6161827485470b0415142b5857a0ad2159c2bd05650abe15f82ae82770bac17a40db862e04ea06bc0d7027e036a17ec0250a7d0b760a482fc80f3027412c404186ba01e401282dd00810d5e1ab835e821b015c08641638292058a163c2c701250d561ae835485d70d9c175808e842b0854166455f81360b3e00382cf05f515761238007059e0d1a166c2cd039914fe03c8041000e14fc16e455b81c60142110c1bb044209122acc205046a06d41224557805a065a17ec2fd01310efe17b809886930d24123405d80ba15321ddc18102b90ede1db812102360efa1dbc3bb023a0eda2aac18100390cf6016854485cb0cf41724553805e002a1b7c06906690b9e1b782e6858f0b1c175435b86d20d6a163c2c7067d14e60c4815c8a6714e4123433f867e091a196c32d011d0dae1b6836a865b0bc4191c33906450bf617e832d02c90d66016800a84f30b0c13c433b843e08840b04319863204ea16bc2470a6602f2137c27104dd08f616b833b04790b7e1b482de861f0db418742a5841a0a8a043c255054901d6043820f00e90cd6043807485a3016400542bb856e0aec131427d866a09f41688358869f0d9c1a7434185ee025a195c341048d0c1e19c832a85970b2c00342d585aa0c1a2a8c3050a9f001c167c2d1059d0cc616a82fc865b0b541964327864e0da419842c5858a001a179c2d505e515360d081608a970c6c197454986720cd2199c3570665151e06780bc85ef091c17b83690681151602b800a8397072c166c333059a0d122a1c0d301350d161a2824686130c242a0c36705d50c2e1ab830a8a7f0d74165430183ca0582164c30105920bdc04b431b86ce0c6a29ec00705d60d9c162453b8056002a29cc3410a6f0da4193430386ba0c0a1a1c343048d14d60fe81d68a670c0c1ae83428a630c04297c36905ed) (ReplayFast.packedGroup 6 0x1274123807f024e0c1c2a484a103be059c18d81cd093e068c0b98211053e065c12b825d037a038a03fc1f1028e01fc1658287048e0acc16680fd03be07740ed82b9053a0c1c16d821306ca05940418175047903b623580ed066d038e073827681b7001c05380a9823a1252003c0db0152001c008842881b7001c08880da800f001c06dc0a9014e046c27d40a98152047c06d800700220542003c029028e001a06dc147042902a6053811d0af61322053c079014e00640a383490582004426640a780f2006424d409380ae11c203cc11b0032047425c4065822a038a031c0130789014e04883488033016400c857b044d006602984970032122c113814700a612741a4833105e60b840a981db03be0d0c15f80110afe157406080cf004e0d1c15d80930b1a026c21780a9014e04940d680f902e20c4418781ed05ca019406d401980a6125c24e857f044e051c06084a3003212840f98349068a0bcc1ab858d06a20ba200cc053092e12741138009028e0064124824d048e066c0cc854902e2165c0cb401980a615fc11382c500c6053424c8019085d01be02c84b2803300240d6801902da05c4146806f043601242c38078811f046c246405380a60164043c11b023a12ca029c11b00a6089c0088147010e023c06ac3490aba0cc405d853e811f089c0438011028e03040c18368810f023c08e8086811f089c06080530022051c06a810303e6023a06ac2270182014c1418011028e11841b48153069207640a782f301220edc2c680ef014a0a04050809f054204c4086408f861203bc165828903b20952043c4c103be04d42484053810e014c1138011028e030408d81830979014e08d8087091e021c11380d5058a10e403181c7001212f40d6816d02e2014c1028199040208bc0cb4087811e021a0a9c28f044d023e08d82270022051c0608183011e09e41828152811f051c11380110182060c0ec81df02ae023a0c1c0cf06560cfc2978541013603ac049415786d203fc18480ef010212ea047c227011e047425b40878236021a09ac227002203dc0ab809103da0c6207ac0ef01021302043c2270022051c07a8279010e06b416784ca810f089c0608011026a09ec0ab831503da03ec0b78087014104d60c1819b044e06b4162843704ca0a7c0b481350521066e11380c10346066c16281ad0865066e0a3833f045a150406583388307089c1628153835a10d207ac0f505c5053e0ec80c10022051c138833f049a0b1c152814f01de095412740f583b6077c0ec8227018200440dd80f502a6066c16282670332060c0d68575053e0994140816901de15c414a4183844e00240b68171032e060c0f68211039a0cbc2a082590b19099e11382c503b203040088053035a15d414f828104fe03bc13e4265853e095c12e80e70acd014e113816d02e205cc0f680528337015c08e847082a706ec0ef81d9044e054c14940f5818200440a38271067e093416382a5069e053c07a80f1049e0a6c1b1836b023a066a0a9c227058a03040088009086606b40b6817102e607b40298199032e08440e6832f0a82163404980a501de0284146811d050214aa029c2c5018200440a9832d063a0c7c1928321014a0b7c15f82f30666028413282670126073407d827300a6019a149c1d9018200440a383b704e20cfc12682c70a820a940a780ef0b1a093c2ac829902160a0423641bb844e030400482c5086a06b40b6817102e60a4c1088197033206ec126832d096a096605280a1013e0a342c38258852707b40ef81d90022073419785410b1a024c05280ef01420a3408e82810a59095614c8280831f015c23f40d580ae11ba03fc34506ae0ba200cc0a3014206b40d880d502da01fc15a812f0526006412a818e844f089c1218121099d090e08d8227890a0474244403b844e00ea0c7c00902da063c10dc243048206ec10d819681030a7c140406581020192214c05708ed01b603680a085c7047424842cf823210b2156c0ff0abd04e605682ce825b04e4096426380ae10a20cdc26504c6066c1564087810e0a52076c2f305c603b2151c2a304a10b3e1678592836307fc0d881708a670bdc299426180520982182c0270a9e0c122bdc029009b00441304037809a00da2b9c0d10af5132e19b83250ae60552165c1f3024d0b160608011028e009c16282cb0a820c0c1894135852a04d4096424d828e030412641f783ee05ba1d7c147075d11ce265805b08e5160623d805b09e515fe02b846288cf01642334559814a02b4050846180ae1182246c059091904ee02c813a8aa300a4155454b860e0c6a23ec0230ab9119e02b847c8277015c23340b7815a02da04bc0ad0276025a29ac09f01961662235c1df04750c9e18d8327047511a60a482468773016427942ab8292157213ec2ab04f90c4e189858c875f00441dc4305860a0ada0bcc179075d0f2e254811b09ed0ee6013855c8037013400d4111800204420a8c05708e504460f8814902a101ce012855c80cb0194033811100e50ede02b846886d3015c235415783be055a126c24706860cfc19182bf0a82054c132824d0b1908560f8821486bb02b405883de82cf07c40b34137826e01fa18dc1f102c9039605680ab079500e607280e900710b4e16982f084fb024c13382bf05dd09860a3855c839302cc050409185e60b8c04840ed81ee)) (q (ReplayFast.packedGroup 6 0x107c22c83ef09da030c057810c8007000c0c881710069017e22c845d0562116a02ac0550236048427d4055892a04742554035800606fc01a80590326002a01ac1e500b20742002c1c5074d000e03a819d000a000c0bf8149006a13ec01dc11b095500d60ce8005000605fc0a481210151000e0a581490006036c0cd8516800700140ac82050aca05a400181f903fa017c0894003800a081400181ff02f1000e0028205029606840bc82370006106c28f85190a3a146c06182b1030d000e001814b04ea068400b81dd018e04fa001c005040a05e411c814b034205642b28199002e000c0448589028602840638055025e00d407d803b01820d741c140058342057c0f28125022a05240a585130832030c28880050006031c0388514822b04542b081a102be08941018113046e038c0a5814903ca145c28984190186031c1c882a9072d074e06d8074838b0eb413483a4802f01d406d801681cf039c0fc81f502f2069c0b481c502b5039e2b181f903ea05e40e28160802f01d40df818d029605240738423002e1362073c0c7029607740f481bf00ea04840a580e703660e4c0e98271095d02ee06780ba83bb077420e80bf09a5077606181dc83d3052c29481210961074e0a584ac837f05240a581bb8a2e052c0a4819a8363158c0cb819f81c605820cdc11d09f10636004835881cf039c0c18576830f031c1cb405f8452016402f4125824a05b209fc393072a092c1c140cd8a46149c138851c808f011c02a8583027e15f201ac51908ae106c1f680cd006905e60cf81d280eb051c095406188d206942ca405f80c201d402f40b986820cfc05c82ea82ef04742074175843207a2098c121094904ae1e581178242047424940fb8a4a04842574075822e01d2070c44700f7046c2184043801a01ea00bc0bf0a2e005c27780430a3e0384286812b07e602ac0cd852881c3051c00b84ef017e008c16b85288087005c27780bf004602dc17783030a8e14a200bc01702ea143200bc03101f6117405f801702da14a40df82ff0a8205dc052809f014204c402180d90aaa03841f981b90696147a0bbc03101f6117405f8529037e0c3417f4017801e05cc0c0817f07e6147c025834b0162005a0bac03102e903ee07d850d02eb051c211834901fb02fc01182f305aa0c4a07dc1ad0a5205b42b0852502e6060428f817507e502d605680fc813301dc115817080f702fc03d407184e209240cc819d043a09d41a983930a9d00ee1ed84c5015e092405a84d5048209c413a8099007606c403884d681330f6c26280af049202d411f824109a206340bc4071815e0e240bb847505ee07cc04c8187087e03ec2398070836302bc0d8843f01a607cc17a82f9054a0d54128826f02e6068c0b54177871206ea01dc389046a08dc1d883b304da0d02004c0090342153406a81770aae0eec105817b035a06ac01d811282ef06540bb415783ee00240b681570246044c19d819683f7003400783c283ef05f40fb41f3815e164a0f4c2170225054e011815283cf009c2b941bf804e156a0aac01102a906f61a482d50ab501160048049008a06f40df85828387070c02741bd801206f42c241df819e110a0eec0c1080906fe0df815c807f004401f40cd819a034427841db82e206ac08941d7885a046c22041d58802046c20641b582c205740da80f882070604081419b8b2214c40cd41418356069c07c81410246058209bc0210555011e0228137008d074e0ce8112839b069c2b141c583f2078c08941bd836a070c02241bb820a0efa081c56f020605b2036c06d02dd05de0b8856302ed06de0fd81d70313074c0b882a70462087c1058112822b08d408a412b857a06241dd80c90406089411a812b022506ce1b6856102fe040a0cdc0cf0179061e0808098802f0b4c00b4035809600d20a0c15d02be06cc07c40df827a050406c405181be01420c1c0e704a606da05dc0bb088905de2a680e3005905d605882a30699055e0ff817080fb0f4c08f83ce80e301f40384153817e003c1614151823612220a7c14f0a0e048424d414f823a046c25c4135826a105c0a2c11b080504d6090811d07fd036e02c81e501b504ae0d9818702b9040e11a815d0366045206dc1d30206036a07cc10301f103b608180ec81c7040c071412582060882091c1030245045608183668227040c122411186be049a086c0cd05920ada081c103077a04841da410382360b62046c0ad011903f60668340812f033404b40f983ce07a412240f58242047424240f181be0362074c1c501d103be089820906dd03a6074805081db04c4070814481c7087c101822f0489036e0af81610256075206ac1a102b902ee06680d109d9029e0da821a812300842ae4083830a0972040c1c10af101fe06482bd030a02cc11a825d040e080203dc53d068d019e0d68170807f03fc195855d0a5e02ec04d4007800e01fc049800700fe128c03f80070912020c0f8807f000e051c00880a7092203b41a482b3024e130404884b703b2076c077803f0102130a01fc10303e20cac2ae830b051214dc16f835b01e20a740b3806705160d8401f82e700f5029e003807f010607c407f80a7096e00440a3812701aa0c2c0ec81df01ea130a053c177015a0b72041c0a700fe001c255407f800e01fc08e857e80ff036c0038009028e07c4159811d0932) (ReplayFast.packedGroup 6 0x125a021c3af07ed00d602f80f105aa029429a4033817e0312012c2bd03920a340414021823a046c2384005800a006602c8552802f01641ac4005800a039c086816f02e206ac0914005800a005c28481210939005e002801708a204842174017800a03d40028021002e009400c80350022034c0398033015602b423183d500f2126201ac1c70b020d6407e840a803300d40088043003201cc24d4043817604840db84a0806b071c01a80ef01a100d606983590161009626d801100e6122a00bc4e709ee005c24081fd00b60d642518417005200d40218505057a0f9a00bc0110946034c0128085017202a40d183e701921412002c243002e0164088811d0042001400880a700ea01cc23840a78022009c05780730921001627481b70009008601080a701eb03d426740a7814e13d402c835901be1052053c059014d03460398492814f0d64053844701be0fda053c0a701a202c409080df07fd02c6058840a814f13dc20b8011014d044e08d84a882230474082c11b0875008608e8059001600840a8804d025502ee08280ba80830344020410f887a00442234005800a143a079c00101e5031601380c480e306a42b1406583e201c403240f3815a000a025c001009603ca04ac0e501ae0f02031c0950156018a071c0ab001a000c04040238046038a053c0bf014d042601183f4820f001c1ac4101867a11ea07ec0cf0161022e01780f881130224178404b8116012a05bc457016e0fe207dc0c101b103e6003800a81e7033c01940f181820bac04c40ef80220ee205cc00d015602e42c940ed815a035a06cc0d9056d00160808004815f033c05740dd81ba0f62071c00f0101037e07e805e80a303dc02840a18142017a041c0b301050376006808081b30b5402f40b981120bea001c0030171035e001858a819b000c23e40b5800602d2063c00305ed010e0018042818b000c0de40bb8006150a058c00302a502be00182ac8153000c09c4073800601ca053c00303cd028e00182ae8143000c08c409d800615a204cc003067d025e00183428123000c12340898006153a042c00305f90206001855c80f307f415e4077885e14ec1ff407583fa083402d818880a702b4029407182e60442032c54b08d1017e001834880a7000c1df40518006014a01fc003007d013e00180908097000c16b404980060d1201ac0bf001e025a019c0030681005e08d811d097d005606080bf0825004e003801900f213fa002c5330007074c0a4814b0376001401781ad02da074c0538005035a00bc0018067032e074c07181610069001603a81cd006600140c6804e800b005c0248033002601d40a581d3000a028406b8373070a012c2b080148097063403a404980ea06ac00181cd01f20582019c075002e01442aa401380ea063400b800300ea0eec0e98013039a052c1f9845d0846012c2928529000a013c1b98587037201c41bb4013806601d40e98077039a063404c804f0026027404085870372017c032804880bf052c02f837706f60dc406682b10a3602c426a4081813a02640a5816f02e20db40be810f0b12012402f837506f20ddc1bd837104960a1428e4049829601241f6838b0752092c1d5405f82960214025845700be020421f40858296108420f841b080a0ac4040c0b1071501de06b80138026021200ac08100c6012c20480af0835004e01980750296074c0028017031a01dc077838507360df40248013002a0dcc0e1839880930fbc15883f0806701d40a581d3000a00cc0c680d7018e0122042c0a900e9018e1ef83ed015a0f6a028c075031a01d40e681d300a20214002814b009307741c64033821200cc00b80f1013d00ce03a818d0212074c02480170006052c04f838706e2036406e8383006605da024c07503ee0634083810b0212074c052809f0aaa037c06c833501da03740dc804900c60a34054406381120294001814b027e0e041d0806306f10226052800302960a64125813f06ee0e7c1bf80638066018a024c14b0073047427e4035828e052c2868147029604c2002c1d3000a02ec0a4814b024a00d2002c0bb0296052401780f30072031428980350196000c0ca80cf09d6028c024823302660ad404480050746097c1ce40f3817605240a58075006a000c0688453005e03ca062c0bb0296052403a803500060344229802f018a03ce0cb81af0369031605d814b029200d406580d108a600bc2898039032a088c024813d025208cc15a808909a203041c740bb8196005c04f8075006a000c0a58301018a019c05d40c5800601d418080cb002e027c01a814b018a02ec01781b0818b06ac0d3816901f5020622283c9015e115a01cc00300ea044c03a800302ba01d401c817f01e500e601a8115029200e401780d103bd00e603a800303820454079808104ee14e401c800b00b2052c0a484eb0a2610641f484d1018a02ac1c1412581a2114a08ac0cb013e01d400181138306057201ac035028e129c27a4035806a000c0b081e5037d03ee07c815a806b00d4054c14102e100d600183bb0196005c04f80a901f60454092811302d2000c0c68035032d0496089800302f6067a08ac14b0a3500d6017803481f7079407d411380060572086c0e702c207840f1816f02f6076a07dc00302c102a6001856c811309b413583a88007000c03a407184e2147a01ac14b0a42))) (q (q (ReplayFast.packedGroup 5 0x15940ec814102d607b409381dd004900ae1e6811d078d009604c80d90a8202da00fc01f004a039406b83fa804b036405a8070803f02642a080c101f60d1c04a4019835a154c081818d0032011411c8066803300bc2a281cd008d005e0158036801f006400740038076003a000c0010005003e00b800f01e9005e121800f803e00b400b8025021e003c1fb8359067a0164019844a805b005c012802d002201ea016c069002e009400f8041034205740b0817303b202441838163034600b410881cb010d0106007811b07e9005e012804900c201d400b80250022012403084f3003e0094008804900c201d40808493008213d2030c06100d3005c034406180920094007801f026a0d640d0815d02e602441838163034a1404032818e80930094024811d0022044a024c01f00d20d640d0815d02c205cc0ec804902360474199806f047601841b44069804a01460078134804b007c0288025014201a4130842e80d300940508069023a1172034c00706b2046c06f83f4804b028401280e080a304dc168403380ca109a012c0a1004a007c2a8842e804b036c050801f004a021c1ac81a102c2014403281eb04c5009605080810052042200fc01f01ea04740a8801f80aa009400f80050066063401ac08306b100ce1fb800f006a113a00fc06d004a001400f8033010a0f8a019c02500da007c034800706b202141e1803307c901a603481b3022d01a60d984f7000e01a41ac841680db00940368073000a063403c84f300270014009835880f3041c0c6811680e700941d78073081600cc27a4073802a040c04481fb004e01cc03c406d804a01a420b818d09ee0014083850280d302fc0628508804b047408283af023a0094081812a804b046c01380dc803f001401282bd016607240c2807f00da01a400f825b06b203a2044c0c507c901e60fd8078810b003405040838896001c22340758022003c2054019803200ea039c089069501c605f8424807700ec043806b892e0484281403b8aa600ec003812a8077154c01d8071035a019c039816d02ae0814035403b8aa6001c095803b00ea020c02a81210a9a07640f784a100ca072c0938463042207b4176810b005a04b414b4083823a00ee2a98007025601d4113854d03b200ec27d850703de142c25180290182019402f848105aa0c5c176403b8076154c03a80d502e615340ec83270236024a03ac075044e020c011812107fd020e08e8075844e020c20b8507001e01d2041c023028901e6066841080eb025c18180c101e2029404f80cb017a04d2023c1ad005e040c0c6804680e706b4081818d008901060d2816700820ca202dc493000e) (ReplayFast.packedGroup 4 0x760e3800280370f741a684e08027137c00384da8023000426e4005818a075a000c005003e00040038359002203d4021801e8023007c0458000800b008c07a400181ea007c00080050a0203f4009840e8003015400f80f50002006c0128011029a028401a401b803600c401e805f00220534051805b00ed006e017802301f2103a000c01f01ea0004013804c8003007c07a802901c6017c0488011009a028c0798001014a12641ea801b003a083c0b9818b02ea00aa014c01f01ea017c008802301460ffa013c027005210ba015c307064605940aa81ed03b2073a012c0110142008c1fb401f801a04aa00bc0070275003606d814f0056007c113800d004a005c01c851e802f017c17980fb018203b4029808d01d6112c00b840e804b089c00f802b001a00940f5854d0081009607d8025005a008c00b8134805b017c17980fb018200b401980ed011a0ff407b83f6805b0cf4032803a804b00b401b80178aa6068402e8016801b009403180f1001a012c1f7402b829e007c113802b0b36010601181348077109c08e842a806f008c0ea402b806e009606080fb00be0bcc1a3802500ca00ac017854500fa0f4201bc0c100be0bcc1a383f302420f5a019c45f023a1132016c449023a1152012c3e1023a0faa00fc2270366063400c801f0302)) (q (ReplayFast.packedGroup 3 0xe1ac8001800a006c001800102361242002c11d0001000e0638001001e03fc04d80cf001a000400b8007094d00060008003000a006c2704003801e005c00d8003036601940084003802e071c00080030025001600b8007002a131c00b801f0002006c26e800909c6101c27280c30032001200dc01d002d00560008017038e000c01084dd002e071c00080030026092404c85410012138c00a84e5013a15ac00d40218002005c0e380030026007e032800e802f01640358003011e01ac08d800d00d6003c252803f090d003e02b80170042003c23c4017801a005c00f8464802f005c00fc11b08ce001c23d811f0905) (ReplayFast.packedGroup 0 0xc0008051044d000602780010015))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10954 : (runProg 5 (evenMask 217) (s10954,get4 s10954 0) p10954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h29 h50 h51 h53 h57 h66 h67 h74 h77 h82 h85 h89 h101 h114 h115 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u118 := (R u117 (R u113 (R u101 Z2713 101) 113) 117)
  have u119 := (R u117 (R u113 (R u101 Z2719 101) 113) 117)
  have u125 := (R u117 (R u113 (R u101 Z2724 101) 113) 117)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s10954 := ⟨⟨⟨⟨⟨(R u1 Z4 1),Z2238,(R Z6937 u77 77),(R u1 Z4 1)⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R Z2996 u114 114) u121 121),(R (R Z7352 u89 89) u125 125),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1375,Z3519,(R (R Z7714 u89 89) u119 119),Z1375⟩,⟨Z1848,Z4111,Z1848,Z1848⟩⟩,⟨⟨Z194,(R u112 Z2376 112),Z7020,Z194⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z3093,(R (R Z7442 u77 77) u89 89),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u29 (R u21 Z1486 21) 29),Z3637,(R (R Z7823 u118 118) u119 119),(R u29 (R u21 Z1486 21) 29)⟩,⟨(R u101 Z1957 101),Z4611,(R u101 Z1957 101),(R u101 Z1957 101)⟩⟩,⟨⟨(R Z326 u3 3),(R u112 Z2474 112),(R Z7096 u89 89),(R Z326 u3 3)⟩,⟨(R u21 Z1102 21),(R u112 (R u96 Z3309 96) 112),(R (R Z7487 u77 77) u125 125),(R u21 Z1102 21)⟩,⟨(R u96 Z1649 96),Z3767,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2073 112),Z6713,(R u112 Z2073 112),(R u112 Z2073 112)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z2754,(R Z7294 u77 77),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1236 96),Z3428,(R Z7582 u89 89),(R u96 Z1236 96)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z3858,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨Z2164,(R Z6830 u89 89),Z2164,Z2164⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u112 Z2275 112),Z6964,(R u65 Z28 65)⟩,⟨(R u112 (R u96 Z823 96) 112),(R (R Z3023 u51 51) u57 57),(R (R (R Z7410 u77 77) u82 82) u125 125),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1404,Z3553,(R (R (R Z7729 u89 89) u119 119) u125 125),Z1404⟩,⟨Z1860,Z4299,Z1860,Z1860⟩⟩,⟨⟨(R u21 (R u1 Z211 1) 21),(R u112 Z2389 112),Z7065,(R u21 (R u1 Z211 1) 21)⟩,⟨Z991,(R u29 Z3121 29),(R (R Z7452 u77 77) u125 125),Z991⟩,⟨(R u96 Z1560 96),Z3645,(R (R Z7829 u119 119) u125 125),(R u96 Z1560 96)⟩,⟨Z2010,Z4719,Z2010,Z2010⟩⟩,⟨⟨(R Z352 u67 67),Z2628,(R Z7119 u89 89),(R Z352 u67 67)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z3320,(R (R Z7513 u82 82) u89 89),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3774,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6741,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩⟩,⟨⟨Z548,Z2795,(R Z7301 u77 77),Z548⟩,⟨(R u96 Z1247 96),Z3462,(R Z7596 u125 125),(R u96 Z1247 96)⟩,⟨Z1796,Z3868,Z1796,Z1796⟩,⟨(R u74 Z2180 74),Z6849,(R u74 Z2180 74),(R u74 Z2180 74)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2295,(R Z6986 u89 89),(R u1 Z45 1)⟩,⟨(R (R Z907 u17 17) u50 50),(R (R Z3046 u115 115) u121 121),(R (R Z7422 u77 77) u125 125),(R (R Z907 u17 17) u50 50)⟩,⟨(R u32 Z1419 32),Z3569,Z7776,(R u32 Z1419 32)⟩,⟨(R u117 (R u101 Z1900 101) 117),Z4351,(R u117 (R u101 Z1900 101) 117),(R u117 (R u101 Z1900 101) 117)⟩⟩,⟨⟨Z247,(R u112 Z2429 112),(R Z7072 u77 77),Z247⟩,⟨Z1005,Z3222,(R (R Z7470 u77 77) u119 119),Z1005⟩,⟨(R u96 Z1603 96),Z3699,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2021,Z5393,Z2021,Z2021⟩⟩,⟨⟨Z403,(R (R Z2651 u50 50) u51 51),(R (R Z7127 u89 89) u125 125),Z403⟩,⟨(R u21 Z1164 21),Z3326,(R Z7532 u82 82),(R u21 Z1164 21)⟩,⟨Z1727,Z3813,Z1727,Z1727⟩,⟨(R Z2131 u97 97),(R Z6768 u89 89),(R Z2131 u97 97),(R Z2131 u97 97)⟩⟩,⟨⟨(R Z564 u67 67),Z2841,(R (R Z7306 u77 77) u125 125),(R Z564 u67 67)⟩,⟨Z1309,Z3495,(R Z7619 u119 119),Z1309⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z3987,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2204,Z6867,Z2204,Z2204⟩⟩⟩,⟨⟨⟨Z186,(R u101 Z2332 101),Z7002,Z186⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z3052,(R (R Z7438 u77 77) u89 89),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1457 96),Z3615,(R Z7818 u118 118),(R u96 Z1457 96)⟩,⟨Z1924,Z4383,Z1924,Z1924⟩⟩,⟨⟨(R Z296 u66 66),(R u112 Z2434 112),(R Z7080 u77 77),(R Z296 u66 66)⟩,⟨(R u21 Z1045 21),(R u48 (R u32 Z3283 32) 48),(R (R (R Z7482 u77 77) u118 118) u125 125),(R u21 Z1045 21)⟩,⟨(R u96 Z1607 96),Z3756,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2065 112),(R (R Z6346 u77 77) u125 125),(R u112 Z2065 112),(R u112 Z2065 112)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z2676 u114 114) u115 115),(R Z7154 u119 119),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1198 u85 85) u119 119),Z3357,(R (R Z7551 u82 82) u125 125),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1749,Z3848,Z1749,Z1749⟩,⟨Z2136,(R (R Z6792 u77 77) u125 125),Z2136,Z2136⟩⟩,⟨⟨Z735,(R Z2892 u118 118),(R Z7321 u89 89),Z735⟩,⟨(R Z1330 u10 10),Z3501,(R Z7698 u89 89),(R Z1330 u10 10)⟩,⟨Z1828,Z4039,Z1828,Z1828⟩,⟨Z2226,Z6894,Z2226,Z2226⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u112 Z2269 112),(R (R Z6945 u77 77) u125 125),(R u1 Z7 1)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2999,(R Z7361 u125 125),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1376,Z3521,(R (R Z7717 u89 89) u125 125),Z1376⟩,⟨Z1850,Z4255,Z1850,Z1850⟩⟩,⟨⟨(R u21 (R u1 Z200 1) 21),(R u112 Z2377 112),(R Z7021 u125 125),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z3103,(R (R (R Z7443 u77 77) u89 89) u125 125),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u29 Z1489 29),Z3639,(R Z7825 u118 118),(R u29 Z1489 29)⟩,⟨Z1977,Z4635,Z1977,Z1977⟩⟩,⟨⟨Z336,(R u112 Z2478 112),Z7098,Z336⟩,⟨(R u21 Z1105 21),(R u112 (R u96 Z3310 96) 112),(R (R Z7488 u77 77) u125 125),(R u21 Z1105 21)⟩,⟨(R u96 Z1652 96),Z3769,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2074 112),(R Z6720 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩⟩,⟨⟨Z512,(R (R Z2756 u50 50) u53 53),(R (R Z7296 u77 77) u89 89),Z512⟩,⟨(R u96 Z1241 96),Z3430,(R (R Z7583 u89 89) u118 118),(R u96 Z1241 96)⟩,⟨(R (R Z1788 u3 3) u51 51),Z3859,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2167,(R Z6832 u89 89),Z2167,Z2167⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R u112 Z2279 112),(R Z6982 u89 89),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z895,(R (R Z3025 u51 51) u57 57),(R (R Z7412 u77 77) u89 89),Z895⟩,⟨Z1406,Z3559,(R (R Z7732 u89 89) u125 125),Z1406⟩,⟨Z1863,Z4311,Z1863,Z1863⟩⟩,⟨⟨(R u65 Z221 65),(R u48 Z2405 48),(R Z7067 u125 125),(R u65 Z221 65)⟩,⟨Z992,Z3158,(R (R Z7460 u77 77) u125 125),Z992⟩,⟨(R u32 (R u29 Z1573 29) 32),Z3649,(R Z7841 u125 125),(R u32 (R u29 Z1573 29) 32)⟩,⟨(R u101 Z2014 101),Z4727,(R u101 Z2014 101),(R u101 Z2014 101)⟩⟩,⟨⟨Z354,Z2646,(R Z7121 u89 89),Z354⟩,⟨Z1148,Z3321,(R (R Z7515 u82 82) u89 89),Z1148⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3793,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6742,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩⟩,⟨⟨Z551,Z2797,(R (R Z7303 u77 77) u119 119),Z551⟩,⟨(R u29 Z1255 29),Z3488,Z7598,(R u29 Z1255 29)⟩,⟨(R (R Z1812 u97 97) u115 115),Z3874,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u74 Z2182 74),(R Z6855 u125 125),(R u74 Z2182 74),(R u74 Z2182 74)⟩⟩⟩,⟨⟨⟨Z158,Z2307,(R (R Z6987 u89 89) u118 118),Z158⟩,⟨(R (R Z908 u17 17) u50 50),(R (R Z3047 u115 115) u121 121),(R (R Z7434 u77 77) u89 89),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1445 96),Z3591,(R Z7777 u118 118),(R u96 Z1445 96)⟩,⟨(R u101 Z1906 101),Z4355,(R u101 Z1906 101),(R u101 Z1906 101)⟩⟩,⟨⟨Z263,(R u112 Z2431 112),(R Z7076 u77 77),Z263⟩,⟨Z1025,(R Z3260 u125 125),(R (R Z7473 u77 77) u125 125),Z1025⟩,⟨(R u96 Z1604 96),Z3703,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2058 112),Z5414,(R u112 Z2058 112),(R u112 Z2058 112)⟩⟩,⟨⟨Z404,Z2673,Z7138,Z404⟩,⟨Z1167,Z3327,(R (R Z7547 u82 82) u118 118),Z1167⟩,⟨(R Z1735 u50 50),Z3816,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6778 u125 125),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩⟩,⟨⟨(R Z591 u10 10),Z2844,(R (R Z7309 u82 82) u89 89),(R Z591 u10 10)⟩,⟨Z1311,Z3496,(R Z7690 u89 89),Z1311⟩,⟨Z1818,Z3995,Z1818,Z1818⟩,⟨Z2205,(R Z6868 u125 125),Z2205,Z2205⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z2344 u77 77) u125 125),Z7016,(R (R Z188 u66 66) u67 67)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z3075,(R (R (R Z7439 u77 77) u89 89) u118 118),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u29 (R u21 Z1483 21) 29),Z3632,(R Z7819 u119 119),(R u29 (R u21 Z1483 21) 29)⟩,⟨Z1941,Z4419,Z1941,Z1941⟩⟩,⟨⟨(R Z298 u66 66),(R u112 Z2435 112),(R (R Z7081 u77 77) u125 125),(R Z298 u66 66)⟩,⟨(R u29 (R u21 Z1056 21) 29),(R u48 (R u32 Z3284 32) 48),(R (R Z7483 u77 77) u119 119),(R u29 (R u21 Z1056 21) 29)⟩,⟨(R u32 Z1642 32),Z3762,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2067 112),(R (R Z6348 u77 77) u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2677 u114 114) u115 115),Z7156,(R u65 Z447 65)⟩,⟨(R (R Z1200 u85 85) u119 119),Z3378,(R Z7578 u89 89),(R (R Z1200 u85 85) u119 119)⟩,⟨(R (R Z1759 u97 97) u114 114),Z3852,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2138,(R Z6799 u82 82),Z2138,Z2138⟩⟩,⟨⟨Z748,Z2946,(R Z7343 u89 89),Z748⟩,⟨Z1360,Z3505,(R (R Z7704 u89 89) u125 125),Z1360⟩,⟨Z1845,Z4047,Z1845,Z1845⟩,⟨Z2229,(R Z6896 u118 118),Z2229,Z2229⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u112 Z2273 112),(R Z6952 u82 82),(R u1 Z14 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z3005,(R (R (R Z7400 u77 77) u82 82) u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1380,Z3524,(R (R Z7722 u89 89) u125 125),Z1380⟩,⟨Z1854,Z4259,Z1854,Z1854⟩⟩,⟨⟨(R u1 Z205 1),(R u112 Z2385 112),(R Z7022 u118 118),(R u1 Z205 1)⟩,⟨Z989,Z3104,(R Z7446 u77 77),Z989⟩,⟨(R u32 (R u29 Z1520 29) 32),Z3641,(R (R Z7826 u118 118) u125 125),(R u32 (R u29 Z1520 29) 32)⟩,⟨Z1996,Z4643,Z1996,Z1996⟩⟩,⟨⟨(R Z348 u67 67),(R u112 Z2487 112),Z7100,(R Z348 u67 67)⟩,⟨Z1114,Z3317,(R Z7494 u82 82),Z1114⟩,⟨(R u96 Z1658 96),Z3771,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2076 112),Z6724,(R u112 Z2076 112),(R u112 Z2076 112)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z2757 u50 50) u53 53),(R Z7297 u77 77),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1242 96),Z3437,(R (R Z7584 u89 89) u119 119),(R u96 Z1242 96)⟩,⟨(R (R Z1789 u3 3) u51 51),Z3863,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u74 Z2171 74),(R (R Z6835 u89 89) u119 119),(R u74 Z2171 74),(R u74 Z2171 74)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u112 Z2285 112),(R Z6983 u89 89),(R u1 Z38 1)⟩,⟨(R (R Z905 u17 17) u50 50),Z3035,(R Z7416 u77 77),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1409 u89 89),Z3561,(R Z7753 u125 125),(R Z1409 u89 89)⟩,⟨Z1869,Z4315,Z1869,Z1869⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R u48 Z2411 48),(R Z7069 u77 77),(R u101 (R u65 Z227 65) 101)⟩,⟨Z993,Z3181,(R Z7468 u77 77),Z993⟩,⟨(R u32 (R u29 Z1575 29) 32),Z3651,(R (R Z7850 u119 119) u125 125),(R u32 (R u29 Z1575 29) 32)⟩,⟨(R u101 Z2016 101),Z4731,(R u101 Z2016 101),(R u101 Z2016 101)⟩⟩,⟨⟨Z380,Z2647,(R Z7122 u89 89),Z380⟩,⟨(R u21 Z1160 21),Z3324,(R (R (R Z7517 u82 82) u89 89) u118 118),(R u21 Z1160 21)⟩,⟨Z1712,Z3794,Z1712,Z1712⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6747 u125 125),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩⟩,⟨⟨Z554,Z2807,(R Z7304 u77 77),Z554⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z3489,(R Z7614 u119 119),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z3875,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2189,Z6863,Z2189,Z2189⟩⟩⟩,⟨⟨⟨Z161,Z2314,(R (R Z6988 u89 89) u119 119),Z161⟩,⟨Z936,(R (R Z3049 u115 115) u121 121),(R (R Z7435 u77 77) u89 89),Z936⟩,⟨(R u96 Z1446 96),Z3613,(R Z7778 u119 119),(R u96 Z1446 96)⟩,⟨(R u117 (R u101 Z1911 101) 117),Z4359,(R u117 (R u101 Z1911 101) 117),(R u117 (R u101 Z1911 101) 117)⟩⟩,⟨⟨Z270,(R u112 Z2432 112),(R (R Z7078 u77 77) u119 119),Z270⟩,⟨(R Z1038 u82 82),(R (R Z3261 u119 119) u125 125),(R (R Z7475 u77 77) u119 119),(R Z1038 u82 82)⟩,⟨(R u96 Z1605 96),Z3704,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2061 112),(R (R Z6306 u77 77) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩⟩,⟨⟨Z405,Z2674,(R Z7144 u125 125),Z405⟩,⟨Z1191,Z3328,(R (R Z7548 u82 82) u119 119),Z1191⟩,⟨(R Z1736 u50 50),Z3821,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z6782 u77 77) u89 89),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩⟩,⟨⟨Z616,(R (R Z2887 u118 118) u119 119),(R Z7313 u82 82),Z616⟩,⟨Z1312,Z3498,(R (R Z7693 u89 89) u119 119),Z1312⟩,⟨Z1819,Z4027,Z1819,Z1819⟩,⟨Z2217,(R Z6886 u77 77),Z2217,Z2217⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u48 Z2351 48),(R Z7017 u118 118),(R (R Z190 u66 66) u67 67)⟩,⟨Z967,Z3078,(R (R (R Z7440 u77 77) u89 89) u119 119),Z967⟩,⟨(R u29 (R u21 Z1484 21) 29),Z3633,Z7821,(R u29 (R u21 Z1484 21) 29)⟩,⟨(R u101 Z1951 101),Z4591,(R u101 Z1951 101),(R u101 Z1951 101)⟩⟩,⟨⟨Z300,(R u48 Z2471 48),(R (R Z7084 u82 82) u89 89),Z300⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R u112 (R u96 Z3300 96) 112),(R (R Z7484 u77 77) u119 119),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u96 Z1643 96),Z3763,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2070 112),(R (R Z6530 u89 89) u125 125),(R u112 Z2070 112),(R u112 Z2070 112)⟩⟩,⟨⟨(R u74 Z492 74),(R (R Z2678 u114 114) u115 115),(R Z7157 u125 125),(R u74 Z492 74)⟩,⟨(R u96 Z1229 96),Z3385,(R Z7579 u89 89),(R u96 Z1229 96)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z3854,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨Z2141,(R Z6807 u89 89),Z2141,Z2141⟩⟩,⟨⟨Z768,(R (R Z2971 u50 50) u57 57),(R Z7346 u89 89),Z768⟩,⟨Z1370,Z3506,(R Z7712 u89 89),Z1370⟩,⟨Z1846,Z4067,Z1846,Z1846⟩,⟨Z2230,Z6898,Z2230,Z2230⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R u112 Z2274 112),(R Z6960 u89 89),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R u112 (R u96 Z822 96) 112),(R (R Z3020 u51 51) u57 57),(R (R Z7404 u77 77) u82 82),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1395,Z3525,(R (R (R Z7726 u89 89) u118 118) u125 125),Z1395⟩,⟨Z1856,Z4279,Z1856,Z1856⟩⟩,⟨⟨(R u21 (R u1 Z206 1) 21),(R u112 Z2387 112),(R Z7057 u89 89),(R u21 (R u1 Z206 1) 21)⟩,⟨Z990,(R u29 Z3115 29),(R (R Z7449 u77 77) u119 119),Z990⟩,⟨(R u32 Z1532 32),Z3644,(R Z7828 u119 119),(R u32 Z1532 32)⟩,⟨(R u101 Z2004 101),Z4715,(R u101 Z2004 101),(R u101 Z2004 101)⟩⟩,⟨⟨(R Z349 u67 67),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R Z7118 u89 89),(R Z349 u67 67)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z3318,(R (R Z7512 u82 82) u89 89),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3773,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2083,(R Z6737 u89 89),Z2083,Z2083⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z2759 u50 50) u53 53),(R Z7300 u77 77),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1245 96),Z3460,(R (R Z7587 u89 89) u125 125),(R u96 Z1245 96)⟩,⟨(R (R Z1791 u3 3) u51 51),Z3866,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u74 Z2177 74),(R (R Z6838 u89 89) u125 125),(R u74 Z2177 74),(R u74 Z2177 74)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u112 Z2286 112),(R Z6985 u89 89),(R u1 Z41 1)⟩,⟨(R (R Z906 u17 17) u50 50),Z3044,(R Z7421 u77 77),(R (R Z906 u17 17) u50 50)⟩,⟨(R u32 Z1414 32),Z3564,(R Z7768 u125 125),(R u32 Z1414 32)⟩,⟨Z1870,Z4339,Z1870,Z1870⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R u112 Z2428 112),(R (R Z7071 u77 77) u89 89),(R u101 (R u65 Z233 65) 101)⟩,⟨Z999,(R (R Z3208 u118 118) u125 125),(R (R Z7469 u77 77) u118 118),Z999⟩,⟨(R u32 Z1582 32),Z3697,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u101 Z2018 101),Z5378,(R u101 Z2018 101),(R u101 Z2018 101)⟩⟩,⟨⟨Z401,(R (R Z2649 u50 50) u51 51),(R (R Z7123 u89 89) u118 118),Z401⟩,⟨(R u21 Z1161 21),Z3325,(R (R (R Z7521 u82 82) u89 89) u125 125),(R u21 Z1161 21)⟩,⟨Z1723,Z3810,Z1723,Z1723⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6764 u77 77),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩⟩,⟨⟨Z557,(R (R Z2810 u51 51) u53 53),(R Z7305 u77 77),Z557⟩,⟨Z1307,Z3491,(R Z7617 u125 125),Z1307⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z3881,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2203,(R Z6865 u119 119),Z2203,Z2203⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),(R u101 Z2326 101),(R (R Z6991 u89 89) u125 125),(R Z164 u3 3)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z3051 u115 115) u121 121),(R (R Z7437 u77 77) u89 89),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1451 96),Z3614,(R Z7781 u125 125),(R u96 Z1451 96)⟩,⟨(R u101 (R Z1919 u97 97) 101),Z4367,(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩⟩,⟨⟨(R Z295 u66 66),(R u112 Z2433 112),(R Z7079 u77 77),(R Z295 u66 66)⟩,⟨(R Z1039 u82 82),(R u48 (R u32 Z3280 32) 48),(R (R Z7478 u77 77) u125 125),(R Z1039 u82 82)⟩,⟨(R u96 Z1606 96),Z3706,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2064 112),(R (R Z6308 u77 77) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z2675 u114 114) u115 115),Z7152,(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R Z1197 u85 85) u119 119),Z3337,(R Z7550 u82 82),(R (R Z1197 u85 85) u119 119)⟩,⟨(R Z1737 u50 50),Z3823,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z6786 u77 77),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩⟩,⟨⟨(R u29 Z634 29),(R (R Z2890 u118 118) u119 119),(R (R Z7319 u82 82) u125 125),(R u29 Z634 29)⟩,⟨Z1316,Z3500,(R (R Z7696 u89 89) u125 125),Z1316⟩,⟨Z1821,Z4035,Z1821,Z1821⟩,⟨Z2223,(R Z6890 u89 89),Z2223,Z2223⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),(R u112 Z2375 112),(R Z7018 u119 119),(R Z192 u67 67)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z3080,(R (R Z7441 u77 77) u89 89),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u29 Z1485 29),Z3635,(R Z7822 u125 125),(R u29 Z1485 29)⟩,⟨(R u101 Z1955 101),Z4607,(R u101 Z1955 101),(R u101 Z1955 101)⟩⟩,⟨⟨Z315,(R u112 Z2473 112),(R Z7088 u82 82),Z315⟩,⟨(R u21 Z1101 21),(R u112 (R u96 Z3306 96) 112),(R (R (R Z7485 u77 77) u119 119) u125 125),(R u21 Z1101 21)⟩,⟨(R u96 Z1645 96),Z3765,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2071 112),(R (R Z6532 u89 89) u125 125),(R u112 Z2071 112),(R u112 Z2071 112)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z2748,(R Z7162 u125 125),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1235 96),Z3424,(R Z7581 u89 89),(R u96 Z1235 96)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z3855,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨Z2144,Z6811,Z2144,Z2144⟩⟩,⟨⟨(R Z773 u77 77),(R (R Z2993 u114 114) u121 121),(R (R Z7349 u89 89) u119 119),(R Z773 u77 77)⟩,⟨Z1374,Z3517,(R (R Z7713 u89 89) u118 118),Z1374⟩,⟨Z1847,Z4107,Z1847,Z1847⟩,⟨Z2232,(R (R Z6935 u77 77) u89 89),Z2232,Z2232⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10954 ok10954)
