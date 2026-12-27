import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s19015 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 137448483930126) (lf 548875) (lf 548875)) (lf 134702591025317) (lf 138003542139091) (lf 3342663)) (node (node (lf 17043571204107) (lf 135251071254566) (lf 17043571204107) (lf 17043571204107)) (lf 16980091037) (lf 15638257863) (lf 1080947480969371672)) (node (lf 50031738740763) (lf 57729259987013) (lf 140204310323415) (lf 1117009263874179139)) (node (lf 57727112224777) (lf 8929206034056162730178) (lf 3211529) (lf 84671522357256))) (node (node (node (lf 9597689991) (lf 9003056027753991962650) (lf 9597689991) (lf 9597689991)) (lf 135802102669479) (lf 16980353243) (lf 3539297)) (node (node (lf 783713206245908614) (lf 127556637229126) (lf 783713206245908614) (lf 783713206245908614)) (lf 1564861) (lf 132506789159081) (lf 819741998096760862)) (node (lf 121506572230797) (lf 8560262142083443769480) (lf 1121531563521802424) (lf 8855401004873196158992)) (node (lf 8560118009301034123400) (lf 134704470319301) (lf 3277079) (lf 8560172030501967134728))) (node (node (node (lf 110512261111941) (lf 134151425392676) (lf 110512261111941) (lf 110512261111941)) (lf 12416622745) (lf 14967070879) (lf 3252619)) (node (node (lf 14161240211) (lf 127557442535506) (lf 14161240211) (lf 14161240211)) (lf 1459212463588810818) (lf 16175136944) (lf 963864884029186092)) (node (lf 160531650773029) (lf 6375989263) (lf 1135045111048782010) (lf 7896017195049270280216)) (node (lf 3154436111) (lf 119311441748167) (lf 3309861) (lf 9003056017858387312648))) (node (node (node (lf 42334217707533) (lf 8560181054193896308774) (lf 42334217707533) (lf 42334217707533)) (lf 1126004373065261210) (lf 23757406274) (lf 954842291477438480)) (node (node (lf 1253401) (lf 9076843034835289964626) (lf 1253401) (lf 1253401)) (lf 1468220762355195970) (lf 139104664461525) (lf 1135007169977540662)) (node (lf 161631833489447) (lf 14027432137) (lf 140204511576254) (lf 7896107270340352737310)) (node (lf 11879686289) (lf 8120901657) (lf 3359035) (lf 137448349712396)))) (node (node (node (node (lf 1597573) (lf 90170288537626) (lf 1597573) (lf 1597573)) (lf 134152768102564) (lf 138003407855771) (lf 3195219)) (node (node (lf 43433863553039) (lf 127556503011396) (lf 43433863553039) (lf 43433863553039)) (lf 8523341855) (lf 15503777959) (lf 711654507528044572)) (node (lf 10404369013426501148682) (lf 114912455614661) (lf 9150697582724241866934) (lf 1117010363385823299)) (node (lf 101716168335525) (lf 8929206034056095482002) (lf 3391755) (lf 6125057697579801018376))) (node (node (node (lf 13355835527) (lf 91270471270436) (lf 13355835527) (lf 13355835527)) (lf 135252682399910) (lf 14832803997) (lf 3260771)) (node (node (lf 1187857) (lf 137452242026566) (lf 1187857) (lf 1187857)) (lf 1548465) (lf 8855486620552901755048) (lf 981871586225709086)) (node (lf 1302559) (lf 114912724033677) (lf 69827377979483) (lf 6198817661073102192664)) (node (lf 1425580) (lf 1098997070630109380) (lf 3244315) (lf 8560181037701221892104))) (node (node (node (lf 7379382255801213173892) (lf 9003056033251550101540) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16711622809) (lf 17114587343) (lf 3424633)) (node (node (lf 5704687645) (lf 137453047332946) (lf 5704687645) (lf 5704687645)) (lf 112713432342661) (lf 16846332147) (lf 1116988373153112110)) (node (lf 95119098552453) (lf 999913480378695822) (lf 139105067245757) (lf 7895918118056491204636)) (node (lf 11745419407) (lf 135804653068499) (lf 3227943) (lf 78074720927756))) (node (node (node (lf 95117487743109) (lf 115459861659686) (lf 95117487743109) (lf 95117487743109)) (lf 4094074909) (lf 1990887) (lf 1134986279256612880)) (node (node (lf 12349284488) (lf 134155988795496) (lf 12349284488) (lf 12349284488)) (lf 113812943986823) (lf 9298262528114529304756) (lf 1135009369000796218)) (node (lf 100617059360903) (lf 14027399313) (lf 3195139) (lf 8855364995867386429492)) (node (lf 16174686353) (lf 14564384921) (lf 3440961) (lf 90169483231246)))) (node (node (node (node (lf 106662426886276) (lf 8560181047596826542106) (lf 106662426886276) (lf 106662426886276)) (lf 466999) (lf 6241869901) (lf 3359067)) (node (node (lf 43433863667727) (lf 137452107808836) (lf 43433863667727) (lf 43433863667727)) (lf 17114325179) (lf 62129453998121) (lf 981870486714081308)) (node (lf 981871590655615122) (lf 128107132035271) (lf 13872496543863466033208) (lf 1144046255204073539)) (node (lf 101716168335497) (lf 64327135158341) (lf 3244303) (lf 9002749773083725561864))) (node (node (node (lf 40133852274697) (lf 107763145932836) (lf 40133852274697) (lf 40133852274697)) (lf 3825639465) (lf 6376087639) (lf 3211625)) (node (node (lf 114908697059465) (lf 127556637229126) (lf 114908697059465) (lf 114908697059465)) (lf 565315) (lf 1007723) (lf 783718698635870248)) (node (lf 10551960982613777399822) (lf 114362968211596) (lf 69827243630651) (lf 6420223625954293252120)) (node (lf 1351112876781576204) (lf 5973401683) (lf 3522845) (lf 115457848393736))) (node (node (node (lf 1812045835) (lf 137449960325156) (lf 1812045835) (lf 1812045835)) (lf 8254906427) (lf 1827037) (lf 3219847)) (node (node (lf 151738242203676) (lf 137454523727976) (lf 151738242203676) (lf 151738242203676)) (lf 117111747289221) (lf 16846315731) (lf 1080962874132160564)) (node (lf 810742502202318980) (lf 5436465169) (lf 139104999932092) (lf 7895963155152276619294)) (node (lf 3288719401) (lf 1108007568621101266) (lf 3424553) (lf 107761535320076))) (node (node (node (lf 95118293049477) (lf 135251071254566) (lf 95118293049477) (lf 95118293049477)) (lf 12685107373) (lf 16443580645) (lf 783709902542848024)) (node (lf 1269787) (lf 8486466157489772093634) (lf 69826975031351) (lf 1117002666804314179)) (node (lf 1035927981128999046) (lf 1522266157712302146) (lf 3285391) (lf 8559919828922833928200)) (node (lf 20535787574) (lf 16711885001) (lf 3178821) (lf 108861181181966)))) (node (node (node (node (lf 11074117765) (lf 1261594) (lf 11074117765) (lf 11074117765)) (lf 450599) (lf 6241820701) (lf 3375457)) (node (node (lf 113810124972175) (lf 9003056050843736145988) (lf 113810124972175) (lf 113810124972175)) (lf 12819226783) (lf 1621357445551554600) (lf 1144000075715338268)) (node (lf 1286173) (lf 114912455598217) (lf 136905775456473) (lf 6420151563962208682000)) (node (lf 128104447385737) (lf 119311307530437) (lf 3326229) (lf 7748380183268449107976))) (node (node (node (lf 1188989885655154697) (lf 9076689887159191650340) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 12416639145) (lf 8523603999) (lf 3285391)) (node (node (lf 936828446616682632) (lf 134153707094086) (lf 936828446616682632) (lf 936828446616682632)) (lf 1630403) (lf 7583948847) (lf 1080956277062393896)) (node (lf 122058542669978) (lf 5436465223) (lf 139105067032763) (lf 7600842268271616311320)) (node (lf 11611185293) (lf 5839151175) (lf 3522847) (lf 135249057988616))) (node (node (node (lf 15944059559947) (lf 9002893904764476096550) (lf 15944059559947) (lf 15944059559947)) (lf 16845873339) (lf 1810641) (lf 3383707)) (node (node (lf 5838921759) (lf 135256305746036) (lf 5838921759) (lf 5838921759)) (lf 8412670170696942895236) (lf 1675405039931916340) (lf 963870381587324982)) (node (lf 1026919682631049348) (lf 14027448525) (lf 14093884496544902398014) (lf 7896017198347805163550)) (node (lf 11879702697) (lf 5973401673) (lf 3195187) (lf 127552744914956))) (node (node (node (lf 918828891648401540) (lf 9076743931454231822374) (lf 918828891648401540) (lf 918828891648401540)) (lf 12685058205) (lf 16443547813) (lf 918817891968114712)) (node (lf 32437539397643) (lf 8486466157489704943750) (lf 1684415537855774774) (lf 1080977167783411779)) (node (lf 31338833174565) (lf 118211795902611) (lf 3350935) (lf 78074452492296)) (node (lf 434213) (lf 67626341195859) (lf 3162439) (lf 127552879132686))))) (node (node (node (node (node (lf 17314627594) (lf 115458251046926) (lf 17314627594) (lf 17314627594)) (lf 103366442524836) (lf 121510733439131) (lf 3391821)) (node (node (lf 43431850270731) (lf 108864805060676) (lf 43431850270731) (lf 43431850270731)) (lf 4228341815) (lf 15638257831) (lf 1116976278525206552)) (node (lf 50031738707979) (lf 40136939708425) (lf 140204310192311) (lf 1144030862041055299)) (node (lf 57727649128457) (lf 8043744303020015894674) (lf 3293449) (lf 8559982879317617229832))) (node (node (node (lf 11208302727) (lf 9076843004048964386842) (lf 11208302727) (lf 11208302727)) (lf 135802505322663) (lf 14832853149) (lf 3162467)) (node (node (lf 927828394321764486) (lf 1622086) (lf 927828394321764486) (lf 927828394321764486)) (lf 1564857) (lf 136904835670185) (lf 900806791725080606)) (node (lf 103364630364300) (lf 8560262142083443753096) (lf 1121531562716496056) (lf 5829873772398985314328)) (node (lf 8560118009301034107016) (lf 134704738771141) (lf 3293463) (lf 9002893888271801679880))) (node (node (node (lf 110512261177481) (lf 135250937036836) (lf 110512261177481) (lf 110512261177481)) (lf 16711622837) (lf 14967038159) (lf 3277175)) (node (node (lf 14094123155) (lf 1720402) (lf 14094123155) (lf 14094123155)) (lf 1459212463857246274) (lf 16174940336) (lf 819750794189783086)) (node (lf 160532187643941) (lf 114912858267791) (lf 1144052310303523002) (lf 7896026202248525037592)) (node (lf 11879702695) (lf 135804250415315) (lf 3326245) (lf 9076842994153359736840))) (node (node (node (lf 42334217805837) (lf 108862791794726) (lf 42334217805837) (lf 42334217805837)) (lf 4094124085) (lf 1892581) (lf 963849490866397200)) (node (node (lf 204809) (lf 9224416987425234813010) (lf 204809) (lf 204809)) (lf 1468220762757849154) (lf 9298276040563618513108) (lf 1144014369366499382)) (node (lf 161631833538599) (lf 16174948557) (lf 140204243140798) (lf 7379481348182792060968)) (node (lf 16174686381) (lf 14564384981) (lf 3350935) (lf 115458116829196)))) (node (node (node (node (lf 1204359) (lf 91269800181786) (lf 1204359) (lf 1204359)) (lf 134153036538020) (lf 1126021967399051474) (lf 3277139)) (node (node (lf 25840603750411) (lf 1605700) (lf 25840603750411) (lf 25840603750411)) (lf 12819325111) (lf 1908841) (lf 810733699330375708)) (node (lf 102814874558611) (lf 119310502125765) (lf 9372058511608756486326) (lf 1144031961552699459)) (node (lf 92919941079177) (lf 1744981) (lf 3178765) (lf 7231862342004387381256))) (node (node (node (lf 13356032135) (lf 7748380198661611896868) (lf 13356032135) (lf 13356032135)) (lf 1515577) (lf 16980353229) (lf 3309923)) (node (node (lf 9346855575561) (lf 8560235114981610897478) (lf 9346855575561) (lf 9346855575561)) (lf 1515697) (lf 9150634525732254580904) (lf 1080950779504255006)) (node (lf 2080595983) (lf 121509793800333) (lf 68727732002875) (lf 6420178589958019465240)) (node (lf 1523884) (lf 1098999269653364932) (lf 3277083) (lf 108860778528776))) (node (node (node (lf 7379454313395251101828) (lf 9076843009546522525732) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1531963) (lf 14966972575) (lf 3449251)) (node (node (lf 151736094523416) (lf 1900648) (lf 151736094523416) (lf 151736094523416)) (lf 125908377215173) (lf 16443662547) (lf 819754092724666420)) (node (lf 125905692598437) (lf 114363102445710) (lf 139105000128732) (lf 7822230220953321111580)) (node (lf 12819226767) (lf 135804116164807) (lf 3260711) (lf 8559928838321111941132))) (node (node (node (lf 112709673787525) (lf 127554489745446) (lf 112709673787525) (lf 112709673787525)) (lf 4094009373) (lf 1892547) (lf 1143993478645571600)) (node (node (lf 14496768136) (lf 9076897090125446414440) (lf 14496768136) (lf 14496768136)) (lf 127008023060679) (lf 2023543) (lf 954873077803057219)) (node (lf 127005875364007) (lf 16174948497) (lf 3219847) (lf 9150512901047276126260)) (node (lf 168229171806260) (lf 14564368585) (lf 3506497) (lf 91268994875406)))) (node (node (node (node (lf 9463472261) (lf 108861986488346) (lf 9463472261) (lf 9463472261)) (lf 4228309031) (lf 8389369947) (lf 3391835)) (node (node (lf 9961448981879765196810) (lf 8560235113882099269700) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 12819292335) (lf 66527500509225) (lf 1080949679992627228)) (node (lf 981886983952629915) (lf 128107668906183) (lf 13872496543862660726840) (lf 1135043453861691459)) (node (lf 128105521160359) (lf 5704933445) (lf 3178773) (lf 9076536749378697986056))) (node (node (node (lf 40134926016521) (lf 108862657576996) (lf 40134926016521) (lf 40134926016521)) (lf 8120639541) (lf 8523604059) (lf 3309929)) (node (node (lf 114908697043081) (lf 9003056051943247773766) (lf 114908697043081) (lf 114908697043081)) (lf 581699) (lf 8523751531) (lf 900812289283219496)) (node (lf 122606218076303) (lf 120960239378572) (lf 69827243499579) (lf 6715371531134182948888)) (node (lf 11879686309) (lf 5973401671) (lf 3359007) (lf 127552476479496))) (node (node (node (lf 1812062219) (lf 107763280150566) (lf 1812062219) (lf 1812062219)) (lf 8254873627) (lf 1827033) (lf 3277179)) (node (node (lf 3691241497) (lf 1998964) (lf 3691241497) (lf 3691241497)) (lf 8412670172896167502018) (lf 2007157) (lf 1116991671687995444)) (node (lf 1026919682631073957) (lf 5436448841) (lf 139104597278908) (lf 6715425577628246376478)) (node (lf 3288703017) (lf 1108004270019068102) (lf 3391789) (lf 108861046964236))) (node (node (node (lf 112711552966797) (lf 137450094542886) (lf 112711552966797) (lf 112711552966797)) (lf 12685107357) (lf 15638241477) (lf 810731500307120152)) (node (lf 17044376608779) (lf 7896134315035445444742) (lf 1684415537923154006) (lf 1135017065582231619)) (node (lf 1035927981531652230) (lf 1522266157846519874) (lf 3293443) (lf 9076428662987640897544)) (node (lf 1482805) (lf 14564270233) (lf 3195205) (lf 108861181181966)))) (node (node (node (node (lf 13221601413) (lf 134150754304026) (lf 13221601413) (lf 13221601413)) (lf 7986405415) (lf 6241755165) (lf 3408225)) (node (node (lf 113811198713999) (lf 9076843027138708570180) (lf 113811198713999) (lf 113811198713999)) (lf 17114325167) (lf 1621361843598065704) (lf 756691603313459230)) (node (lf 1946378253) (lf 128107668906181) (lf 136905641238745) (lf 7600743184681767469072)) (node (lf 6789194545579406164104) (lf 134704738771155) (lf 3162391) (lf 9002758780282980319240))) (node (node (node (lf 1188989886728896521) (lf 115459727441956) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 12416639129) (lf 14967070935) (lf 3178869)) (node (node (lf 936845489248256140) (lf 135253218738246) (lf 936845489248256140) (lf 936845489248256140)) (lf 1728707) (lf 8523472943) (lf 1116985074618228776)) (node (lf 999903581552459918) (lf 5436465167) (lf 140204578660539) (lf 6715425574329711493144)) (node (lf 12684992653) (lf 7986667603) (lf 3178789) (lf 137448081276936))) (node (node (node (lf 42332338626571) (lf 9076680881059448520742) (lf 42332338626571) (lf 42332338626571)) (lf 12819325083) (lf 1777873) (lf 3506559)) (node (node (lf 152837887868952) (lf 137455329034356) (lf 152837887868952) (lf 152837887868952)) (lf 8412670172895966150788) (lf 1675407238955171892) (lf 963877534855512118)) (node (lf 1368103) (lf 14027448521) (lf 140204578889919) (lf 8043591150937750011934)) (node (lf 11879702673) (lf 8120901719) (lf 3277107) (lf 1146892))) (node (node (node (lf 918828892453732493) (lf 9224317884044176670758) (lf 918828892453732493) (lf 918828892453732493)) (lf 16980091061) (lf 15369543845) (lf 927825091357073432)) (node (lf 50031738724379) (lf 1646665) (lf 140204444672215) (lf 1117005965339246659)) (node (lf 22542605918217) (lf 120410819158163) (lf 3449251) (lf 9224011622776840503304)) (node (lf 7852171301) (lf 67626072694811) (lf 3211591) (lf 1163278))))) (node (node (node (node (node (lf 1106053) (lf 9002956941965119864846) (lf 1106053) (lf 1106053)) (lf 1098981675520925860) (lf 138003676356819) (lf 3539277)) (node (node (lf 25840603766799) (lf 8560181070686570725444) (lf 25840603766799) (lf 25840603766799)) (lf 4228341791) (lf 16577781959) (lf 1134990677303123992)) (node (lf 10404224882845128286218) (lf 57729259986953) (lf 9372063017957968363734) (lf 981902372551442499)) (node (lf 89464347826477860678582280) (lf 8929188018558074372242) (lf 3326217) (lf 9002704737087451774984))) (node (node (node (lf 13355786375) (lf 134150754304026) (lf 13355786375) (lf 13355786375)) (lf 135252682408119) (lf 14832804045) (lf 3195235)) (node (node (lf 927837190414786694) (lf 134153707094086) (lf 927837190414786694) (lf 927837190414786694)) (lf 1564849) (lf 9150666052579048063176) (lf 954849988058832926)) (node (lf 120958896808090) (lf 1679437) (lf 1121530463204868280) (lf 6715317487938654404632)) (node (lf 12550791341) (lf 134705007206597) (lf 3326231) (lf 9076680864566774104072))) (node (node (node (lf 110512261243017) (lf 137449960325156) (lf 110512261243017) (lf 110512261243017)) (lf 12416524441) (lf 17114587351) (lf 3309943)) (node (node (lf 5704491033) (lf 134154512400466) (lf 5704491033) (lf 5704491033)) (lf 117111747322053) (lf 132506722107568) (lf 963865983540813870)) (node (lf 160532187676709) (lf 122609439662223) (lf 2072701) (lf 9371909843336049639448)) (node (lf 11879702671) (lf 135804250415303) (lf 3162407) (lf 9224416946743304585224))) (node (node (node (lf 9887652997286160605194) (lf 9002902911963730853926) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 4094124077) (lf 1990885) (lf 1080943082922860560)) (node (node (lf 466969) (lf 134154512400466) (lf 466969) (lf 466969)) (lf 118211393167559) (lf 9298276040563618513076) (lf 954865381221621818)) (node (lf 100617059377319) (lf 14027432081) (lf 3162371) (lf 7896026211044618059816)) (node (lf 11879653521) (lf 14564384969) (lf 3375425) (lf 84671925010446)))) (node (node (node (node (lf 1597575) (lf 107762474844186) (lf 1597575) (lf 1597575)) (lf 1098981675520925860) (lf 999920078253867162) (lf 3293523)) (node (node (lf 43432789794827) (lf 134153572876356) (lf 43432789794827) (lf 43432789794827)) (lf 12819325103) (lf 66528037642313) (lf 900805692213452828)) (node (lf 120407060603027) (lf 128106595147973) (lf 2039929) (lf 1117024657037197379)) (node (lf 128104447402149) (lf 64327403610195) (lf 3244301) (lf 7305649318299359805448))) (node (node (node (lf 1122313) (lf 107763145932836) (lf 1122313) (lf 1122313)) (lf 3825655861) (lf 14832738461) (lf 3342691)) (node (node (lf 26939175854089) (lf 115462009143366) (lf 26939175854089) (lf 26939175854089)) (lf 104466222612656) (lf 9150666052579047833768) (lf 1116979577060089886)) (node (lf 6375596059) (lf 120960239378628) (lf 68727731871803) (lf 6641539518842936737816)) (node (lf 1523886) (lf 1098999269854716100) (lf 3375389) (lf 9002902895471056437256))) (node (node (node (lf 7379454317793297612932) (lf 134151425392676) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4094124059) (lf 17114587295) (lf 3539321)) (node (node (lf 151738242007064) (lf 134155988795496) (lf 151738242007064) (lf 151738242007064)) (lf 117111478853765) (lf 16846348531) (lf 927848737702264884)) (node (lf 125906229469349) (lf 122059751022734) (lf 139105000128700) (lf 7896026204447548293148)) (node (lf 105015105872015) (lf 135804653068487) (lf 3309863) (lf 90169349013516))) (node (node (node (lf 112710479126669) (lf 1359910) (lf 112710479126669) (lf 112710479126669)) (lf 8389107741) (lf 1990851) (lf 711652308504789016)) (node (lf 14497022105) (lf 118210990497927) (lf 69827109511255) (lf 963880277192015939)) (node (lf 819750800968704134) (lf 1728595) (lf 3227907) (lf 7896107283534492270646)) (node (lf 20535754804) (lf 16711885013) (lf 3522881) (lf 107761669537806)))) (node (node (node (node (lf 11074084997) (lf 9076689881661633511450) (lf 11074084997) (lf 11074084997)) (lf 516151) (lf 6241869853) (lf 3490139)) (node (node (lf 9961593097067841052682) (lf 115461874925636) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 12819292319) (lf 1621361844068098120) (lf 1116978477548462108)) (node (lf 981886983818403986) (lf 128106595147913) (lf 13872496542763149099064) (lf 1144050653250650179)) (node (lf 128104447402121) (lf 7852433491) (lf 3277077) (lf 7231871349203642138632))) (node (node (node (lf 40134926082057) (lf 8560181053094384680996) (lf 40134926082057) (lf 40134926082057)) (lf 8120639513) (lf 6376087583) (lf 3342697)) (node (node (lf 114910844559497) (lf 9076843028238220197958) (lf 114910844559497) (lf 114910844559497)) (lf 680003) (lf 8523751503) (lf 927833887450095656)) (node (lf 104464276209806) (lf 120960037978252) (lf 13946306041455445885018) (lf 7895963151853741735960)) (node (lf 11879686285) (lf 6376054867) (lf 3408159) (lf 1114120))) (node (node (node (lf 1197971795471335435) (lf 7748515307749944885286) (lf 1197971795471335435) (lf 1197971795471335435)) (lf 11585104751533025091610) (lf 1827025) (lf 3416479)) (node (node (lf 5838725145) (lf 2015350) (lf 5838725145) (lf 5838725145)) (lf 7822338331541218279556) (lf 68727597867093) (lf 1144013269854871604)) (node (lf 1026915284316102788) (lf 7583965257) (lf 2089087) (lf 7600869293167915466782)) (node (lf 7583703081) (lf 1108007568621101254) (lf 3440941) (lf 9002902897670079692812))) (node (node (node (lf 774704907479523460) (lf 115459861659686) (lf 774704907479523460) (lf 774704907479523460)) (lf 16980091067) (lf 15638241445) (lf 819738699561877528)) (node (lf 32437673631771) (lf 8486430125394151096454) (lf 1684415537923153974) (lf 1144024264971190339)) (node (lf 1384489) (lf 120410953392339) (lf 3318163) (lf 6051171642093026263048)) (node (lf 4094074917) (lf 16711884953) (lf 3293509) (lf 9002902898769591320590)))) (node (node (node (node (lf 13221798021) (lf 135250265948186) (lf 13221798021) (lf 13221798021)) (lf 974903) (lf 14832853205) (lf 3440993)) (node (node (lf 96217938911367) (lf 134153572876356) (lf 96217938911367) (lf 96217938911367)) (lf 17114325151) (lf 132506789404841) (lf 783713201077731358)) (node (lf 10478164998020038606860) (lf 119310502109321) (lf 1121531563521933528) (lf 6420223621556246741008)) (node (lf 8560081976655523119240) (lf 121510330785989) (lf 3211543) (lf 107761266884616))) (node (node (node (lf 1188989886728962057) (lf 127554355527716) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 16711622839) (lf 14967070927) (lf 3342709)) (node (node (lf 936845489248256136) (lf 137452242026566) (lf 936845489248256136) (lf 936845489248256136)) (lf 1613893) (lf 1648386739964330030) (lf 1134999473396146216)) (node (lf 122058542669966) (lf 6375989319) (lf 1144052860663513306) (lf 7600869289869380583448)) (node (lf 846773498580074636) (lf 6376054855) (lf 3195173) (lf 8560235080896750436360))) (node (node (node (lf 42333143932939) (lf 108862791794726) (lf 42333143932939) (lf 42333143932939)) (lf 16845889723) (lf 122060556402896) (lf 684626312694005776)) (node (node (lf 152837888065560) (lf 137455463252086) (lf 152837888065560) (lf 152837888065560)) (lf 1630279) (lf 139104933028083) (lf 1080963973643788342)) (node (lf 1324087980348211239) (lf 16174948559) (lf 140204511772894) (lf 7379517371482252951582)) (node (lf 16174686383) (lf 5973385241) (lf 3309875) (lf 134149814779916))) (node (node (node (lf 918828892453707908) (lf 127554489745446) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992669) (lf 1099005867796758692) (lf 963853888912908312)) (node (lf 32437673615371) (lf 44535120453701) (lf 136905775440087) (lf 1144027563506122819)) (node (lf 57727112241189) (lf 133604958691475) (lf 3547567) (lf 7231817306008113594376)) (node (lf 958517) (lf 12765696389844770185298) (lf 3260743) (lf 134149948997646))))) (node (node (node (node (node (lf 1204357) (lf 127552879132686) (lf 1204357) (lf 1204357)) (lf 134153036562613) (lf 122610245066907) (lf 3162451)) (node (node (lf 43432789811215) (lf 115461874925636) (lf 43432789811215) (lf 43432789811215)) (lf 4228309023) (lf 16577781927) (lf 1143997876692082712)) (node (lf 10404368998033204142090) (lf 57729259970569) (lf 9372063017957968363702) (lf 1080981565829988419)) (node (lf 97318121824421) (lf 8929206032956583854226) (lf 3358987) (lf 9076491713382424199176))) (node (node (node (lf 11208351879) (lf 7231871364596804927524) (lf 11208351879) (lf 11208351879)) (lf 135252279746726) (lf 16980353237) (lf 3228003)) (node (node (lf 927837191354310790) (lf 135253218738246) (lf 927837191354310790) (lf 927837191354310790)) (lf 1548473) (lf 9150666052579048063144) (lf 963857187447791646)) (node (lf 120958896808076) (lf 1495245659191222284) (lf 2056315) (lf 7895909108658213191704)) (node (lf 12483674284) (lf 1098999269854716114) (lf 3195163) (lf 108860778528776))) (node (node (node (lf 6198790635083801870468) (lf 115459727441956) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16711622825) (lf 14967038111) (lf 3342711)) (node (node (lf 5704687641) (lf 135254024044626) (lf 5704687641) (lf 5704687641)) (lf 125907840344261) (lf 16577896691) (lf 1080959575597277230)) (node (lf 99517413531813) (lf 122059751022790) (lf 139105067245789) (lf 6715326497336932417564)) (node (lf 12819226791) (lf 122609976631495) (lf 3211559) (lf 6051171644292049518604))) (node (node (node (lf 9887797121270329483274) (lf 9076689888258703278118) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 4094124061) (lf 1876163) (lf 1116971880478695440)) (node (node (lf 729113) (lf 137453047332946) (lf 729113) (lf 729113)) (lf 127007486189767) (lf 9150688575524852891828) (lf 1116994970222878778)) (node (lf 96218610196615) (lf 16174948553) (lf 3187075) (lf 7896026217641687826484)) (node (lf 16174686377) (lf 16711885015) (lf 3408193) (lf 90169483231246)))) (node (node (node (node (lf 1597587) (lf 8560172040397571784730) (lf 1597587) (lf 1597587)) (lf 1499191) (lf 1126021967399051418) (lf 3342675)) (node (node (lf 43433863536651) (lf 135253084520516) (lf 43433863536651) (lf 43433863536651)) (lf 12819325087) (lf 66528037642281) (lf 927827290380328988)) (node (lf 837756402579759250) (lf 110514274869385) (lf 66528440393833) (lf 1135039055815114819)) (node (lf 128104984289447) (lf 64327672045651) (lf 3211535) (lf 90169080578056))) (node (node (node (lf 22541666230281) (lf 8560172045895129923620) (lf 22541666230281) (lf 22541666230281)) (lf 3825655849) (lf 16980353181) (lf 3178857)) (node (node (lf 79724190736521) (lf 9076743949046417866822) (lf 79724190736521) (lf 79724190736521)) (lf 1597507) (lf 9150666052578913616040) (lf 1134993975838007326)) (node (lf 34636696870927) (lf 990906280989720716) (lf 69827243630683) (lf 7600770210677578252312)) (node (lf 1417261) (lf 1761367) (lf 3391773) (lf 9076689871766028861448))) (node (node (node (lf 1006739467) (lf 135250937036836) (lf 1006739467) (lf 1006739467)) (lf 8254890043) (lf 1585318752055656528) (lf 3187075)) (node (node (lf 151738242203672) (lf 135255500439656) (lf 151738242203672) (lf 151738242203672)) (lf 125908377247941) (lf 16577880275) (lf 954862082686738484)) (node (lf 125905692565637) (lf 122059683840142) (lf 1139548161054572732) (lf 6715371534432717832222)) (node (lf 855780697969049742) (lf 999917878962176198) (lf 3326247) (lf 91268860657676))) (node (node (node (lf 112711552868493) (lf 134151559610406) (lf 112711552868493) (lf 112711552868493)) (lf 12685107381) (lf 133056343867586) (lf 756688304778575896)) (node (lf 118759605084296) (lf 127008023044231) (lf 66528440148023) (lf 1080973869248479299)) (node (lf 1035923583082487942) (lf 1522263958689046594) (lf 3260675) (lf 76974940848136)) (node (lf 20535787572) (lf 14564368537) (lf 3547567) (lf 107761669537806)))) (node (node (node (node (lf 13221568645) (lf 127553684439066) (lf 13221568645) (lf 13221568645)) (lf 7986470967) (lf 6241820749) (lf 3318163)) (node (node (lf 9961593105864873598986) (lf 127556503011396) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 17114325175) (lf 1621361844068098088) (lf 1134992876326379548)) (node (lf 981886983952621714) (lf 128107132035269) (lf 136905775554793) (lf 5829855753602429288464)) (node (lf 101716168319113) (lf 7852433477) (lf 3293461) (lf 91268592222216))) (node (node (node (lf 1188972293469110281) (lf 9002902910864219226148) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 12416639157) (lf 6375989279) (lf 3244399)) (node (node (lf 792713258540826760) (lf 9224416980828165046342) (lf 792713258540826760) (lf 792713258540826760)) (lf 1614019) (lf 8523751471) (lf 954855485616971816)) (node (lf 122056462254222) (lf 1695823) (lf 140204713140443) (lf 7379481339386699038744)) (node (lf 12684992677) (lf 65426781003847) (lf 3490079) (lf 134149546344456))) (node (node (node (lf 1155085) (lf 8560172046994641551398) (lf 1155085) (lf 1155085)) (lf 12685107355) (lf 1810649) (lf 3359103)) (node (node (lf 5838921753) (lf 2048122) (lf 5838921753) (lf 5838921753)) (lf 8412634141899923931268) (lf 68727329169461) (lf 954863182198366262)) (node (lf 1026919682362613892) (lf 7583965201) (lf 8523833463) (lf 7822230222052832739358)) (node (lf 11879702701) (lf 1108007568553951430) (lf 3162419) (lf 115458116829196))) (node (node (node (lf 918820095555379332) (lf 9002956955159259398182) (lf 918820095555379332) (lf 918820095555379332)) (lf 12685058221) (lf 16443547845) (lf 900803493190197272)) (node (lf 50029859676187) (lf 8486466154191170060422) (lf 1684412239320891446) (lf 963883575726948419)) (node (lf 26940786663461) (lf 133605092925651) (lf 3326211) (lf 7231763262812585050120)) (node (lf 499765) (lf 1794139) (lf 3342661) (lf 115458251046926)))) (node (node (node (node (lf 882795696314450053) (lf 137449289236506) (lf 882795696314450053) (lf 882795696314450053)) (lf 7986405415) (lf 14832853197) (lf 3514795)) (node (node (lf 113811198828687) (lf 115462009143366) (lf 113811198828687) (lf 113811198828687)) (lf 1441185969646010416) (lf 136904835899593) (lf 810734798842003486)) (node (lf 103914386186381) (lf 128106595131529) (lf 1121531563521933496) (lf 7379481334988652527632)) (node (lf 8560118005452542083208) (lf 134705007206611) (lf 3227927) (lf 7748515291257270468616))) (node (node (node (lf 110511187370117) (lf 1343524) (lf 110511187370117) (lf 110511187370117)) (lf 12416622761) (lf 17114587355) (lf 3211639)) (node (node (lf 936845489248239752) (lf 9076897071433748742214) (lf 936845489248239752) (lf 936845489248239752)) (lf 1459208065542299714) (lf 16175136976) (lf 1144006672785104936)) (node (lf 1351717) (lf 5302181903) (lf 1144052860663513274) (lf 7822230218754297856024)) (node (lf 1433647) (lf 7986667591) (lf 3260709) (lf 115457848393736))) (node (node (node (lf 42334217674763) (lf 7748524314949199642662) (lf 42334217674763) (lf 42334217674763)) (lf 16845856923) (lf 876611) (lf 900799095143686160)) (node (node (lf 152837888065566) (lf 127557442535506) (lf 152837888065566) (lf 152837888065566)) (lf 1468216364308684866) (lf 136905641205973) (lf 1116992771199623222)) (node (lf 161631296618535) (lf 14027448465) (lf 140204511772862) (lf 9150404802561591132190)) (node (lf 11879686313) (lf 5973286937) (lf 3326259) (lf 135249326424076))) (node (node (node (lf 1171471) (lf 134151559610406) (lf 1171471) (lf 1171471)) (lf 16980091053) (lf 16577798375) (lf 981868287690825752)) (node (lf 50029859659787) (lf 48933166964805) (lf 136905775308983) (lf 1080980466318344259)) (node (lf 57727112241161) (lf 133605092909203) (lf 3178761) (lf 7305604282303086018568)) (node (lf 7852171301) (lf 12765696389844770185242) (lf 3293511) (lf 135249460641806))))))
set_option maxRecDepth 524288 in
private def p19015 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x275a4ecc21f02c516de4aa80de853f16dc14f461b8c86186a4ebc30d05ed275631182e093a711cc00d85d113a30b5c1f1842508b9273e1f38520939b0adc239846e939707ec0f649c985f60e2c32449c7860a0b824e2c20f02ea05c24e1c18b02a1270628784d88c7718ec23049bf8be20dba4dec0e301ba168449c49bb8ae617740f649b9840206244b749b783da031c1b749b583fa07b24d9c47b0c7126c61b280bc935f10bc1408126933f0cac16d498d8c920bec1704981871607cc273497d86060b824bcc181028125c6107817292a70ebc19b82f8928b05d40b749438c1a1702493c1f90cb124861ca81fd122725c41b7458d872618ba033c0ab12061634033472b83f619660f6865592260512328c2b7099225f2327c6250c7e13da320c47b003a0b6a31dc60d06dd18e600e81588c6323bc170462f86de24d4161462b8992250a30fc1ed0b3a037230ec30f004a012230dc4f906e615541fb8542882b0adc4c640f7882a03da30bc2bb124d021639580848bdf005c4c045e3802e25e2161c2b105850b0615882c0857f0ac415f42e185660b822d8c5ef0b6116de30f85b68007178c00145df8bc6177a2d2c5e30b4916662f185988b0b178c2c245a38c2e168a2cbc6170b2d160e30b85828867195421946138caa184a301c6550c05015632c80548c23196430845ab8c7216aa2cac6390b291636320858c8bd7194431845818ca216022c4c64f0c75161e327862e88c318ac230444f8c3a113a2bbc61b089d0a7e2f5829e80ab161c02a44338b120152001c57700050ff6219852908260ff21b7c2b506dd0dce15a83728e5f0adc49042e385660b8a325c071133d0b6600e82d88c430adc39745e9803225122e8c2b712a50b5e15b82d685ab0adc16a42db856e0b6a1c2c2bb07090e0e15d838287030aec1c042d3856e0b4a17bc2b905ed0bce15c82f285eb0ae417a438785760e1a1c4c2bb07110436211810c830b061414f85e90c9617422f6c29f089e18842f645e58bca0a7a31bc0af00f1189e05780a2869f1184313863686970d3c22a834a897b12c425e49ad91de16f24d5c24b135306bc0d549a78392009c05348f389620cfc47949a5802e0c824b1c1c9004e05ca478c25f03590b7e47b82de8cb70094478456d80a615b2329c50f09ed190e31c86428c2b18e432945bb85660b7a2acc46112c616ea1fec3fd0ab2185430f865a934700740aa406980d206f249dc2b31275176e0df85da91f30acc47c49a18b8e058225ec557097924ee49d81628c5b18b423048f1802a00422fdc0210bf5164623088f105bd15b60958097000615b42c8499f84fa049a4cec1e10175266e1b0841f08b926661b480ba932f13344c2499588a21154199499387ca110c4c8c35b08b916e615582a30b71173e00185cf0209263e1f480ec931b0ccc16a498b839206b221ac30d08690de61bc80109313004c0084987898e11c44c2c47f08dd260e15c8017061e0b5a4c0c30f009925fe263846e92fb11dc237497b899214fa2dcc489039d15f62be85b892f30c3c02542d988f60b6221ac473094903de07b84350b5f16bc08e4977804e00422d9c6590b6525d627c89738bb218fe328863e92e324ac0f644e588f213924b7c47902ad25964b281428c4723c423044af8c461182256c4af08c612b24b6c019002125ae0cc815492d306e403c4967899611ba4b2c5c10beb185c2fa49638c9e188a305c3730adf000c30586390add258601d85c50aff193c2bf495f8432176a4aec0c10021256e0ff81448caf112422e42f985720be230cc44f0ab2195c30c410d84f20434092472b8112021c3954959899211ba4abc43d08b90d2615b843d0e5e0d2239cc36709891cbe20e841f05b5021639780850e71179e2f3829e86930d6c1a4845c924f0e0c1c284d1081d192615b82d886930c2c1a446218afa18822cec9270b3915ee2bd86488b5f113c2d786550c35174e32a85d28caf196432b45a78b4e2556328859c8b5319042d4495388e60b624a8c36d0185253e25184e2929b1334237494b851e04d22e4c5c9129319042c845e18cb21782178c2b905e1251e15b830d05e125160dc8074928711e423749418b8e057a312c62508c124fe2e585a18c7216822ffc6170bfd24f648885c48b9f15b42d445798af2173a49dc5cf05c615e4300458f8ca2163a2edc56b02c515c62ed8571127315bc00145fb802e00422f8c5fb0ca218222b3c5f10ace15962b28002926f17c432785d68b8715e42e14371856a0dc249ac9010c0d23f600188fd0289164e32785928c1b185c306462988c20dc431489338c72182a498c30d094924be0df81628b8f11842e386510c4924b615a837303e224ae30686170bb924a60e08162924f19442ec492582fa0582491c21b1217118448581f09243006c008456b8b8e15ac2ec81f0923f07ac0b1891d91da176248dc1ed0bb224662b585c702c1245e10d81f0922b18a423049138bae244632785ba921f24344858460921b07ec0f7458b8c9e162a485c629121318e42ed456d8c8215b2483c0af00420292482c0290021240e2b680029203193c2f848ff82c623d647a85c68aeb118431585738aea15cc00148fd8b76193c2b248fb8042004247cc2e311ef17ec47ac56b0ad315a400148f388c20b8c478c62511df19442fd46278c82189a476c6510b8d) (ReplayFast.packedGroup 6 0x174216cc2b705b12dc62ca85be96df004c47d4629856a18a25b6c481061a11cc25445f38be623bc5b5c3b905c12da60b181f116cf06fc559437187260dc25b2c4b108c119560fe865496c70ee410c89208cab19540f74b6183f207ba21cc4cf08dd0a2621c8289026127ae24189ea96bf11c45aec517095515c62b881f096b708fc11b817096b30ac42b9440d883a10ec2064423821e108c0934b57862a009417a446d867e0c042dd43d788da119c27184e704f608fc15643d387ae114c1e94b55889a04f25a9c2b111052d461fd8370969f0fac1f182f6969b114422c834c926b0dbc49a82c08a070a5c22285030ac52d2e1a18345164e117418582f6964f0ae41728b2714b2109416c4ad383ba2b4c39c8ace9693121c4a64b4787ce14725a2c57f00752d0e1dc836e968316642fb4b3f831600540118475090628740ab8a83167b05c4149823714592c1623d81569333008c00a8999048208ec5828156967706e40d54999808e26645444b3986460bda583c4210aa1270e01189c3046e2c1a59bc55109d12cd60d581ad036e06cc599c1c705592c7e0dc8b1e966311e44bf4b1f835206ac55c8b1e965f0a6c596c29103592cae1f883ed05b12c8e00e847b16452c2e5608b0b0aa12ca621d845d07ca0f8c16c4b279326110c16c83e308b92bb621d8aec964b2ae40e74b1f803206e45468b13163e0562591c1ab03520554590c159163209bc5904b1f84de2c7a590c28d163f07641564b1d885a049a58dc429024d2c660ac823f02a92c5e00a819702ad2c5618382be962706e400c8a8d047e0562567c02b159d2c4600a818b161f055413b8156961b00ac17c4b0b84ea06aa584c26f03552c1e541818b160b118c0b8433586b20d32198c33508b20cc24e1c01513852c0e2f4801900fa05441b2818b01792c062c285f695ff008c0c8816c94af122452b4afd860a2bee071803c94ab0fcc52a4af9887a110c1c44af7835a09c40d44af588921582579c257021e09f613e81aa95e32b2406e4aef8aae13e2576c3e513352bae12c81aa95cf12240158ae695d306a4145823915bd2b9e0b78239035a0a2c570cae103592b96223813c852b0a54225813c95c706ec0d54ae183522b7e0ef827105592b761cb82c095b705b414581ac95b306cc0d44ad784b60ab256ac17b02be27fc2e24ad386ba2b460ee84c4959f122417a445f88be15a2566c367097d2b2e2238136959316943004ac787c6110c22e406983c201a2530c21914c12b1627f898c95870f9c2914ac184fe154255fc3f5049203ba55ec1e9017d29ee0bf849b14f6058255dc3f501d92ae60d4828d03552ade20f8425070d2ad603e807703c202f24a9c58f12aa025c4a980de8417064c11081708413082c15382089567092c0d64ab192860dc24b2c96505811d26199874780360cb230cc43905121862393c74901a61c9a392c74701aa1c92206c37508192abe0578048955b097c0d54aab82ea126a554c5eb0c7e126c4e284f6954f004c5184aa5843207b253bc05314ed18de0098636952324440a144bd9522126a227c57b089d0d3e1a784bc954700ac0b84aa1922a2a7e48481ec8b230c042c84a9d837e06a22d3c12b00a604242d380de9537171c4944a9987f624b254bc2b30ae92a5648881449527008c0084a918bd61892547c02b05ed2a360dc801902a92a2e10789628c9f08743274a89804600540c5804c950700545414a8789a211ba2d7c2d300360cca031c26b00c616ba2f1c0250bc52a160be815e9507062c0aa4a8183fe050a531ca6303dd29fe0be814114fb24f40af4a7b8af218d2511c175144529e60128988937f26fc17144f38a1e13ca53bc12b012d29d60ba8a73835e0502538c22502e129be0e0815e94db014c2b94a1994320b02535c02505ed29a6012801094cf190c48a4a658432242a033c04f00cd298e49583709233050448c85bc94c323d40b04a5f83162976011816e94b710742074a59803a0b5a52bc02b02e504ee14c813a94ab011412280ee94a70fac1f182f094a313442048a4f81820e1a24bc50f092d293605380a31497076c05f4971837e25c2524c2370449291e070804c948b063450e817102ae08dc521c293044929062248346947f0eec1b74a3d841e05c251dc21f02c128e61c58384946f102406089f6946b0aa41558206946708740f84a3185762572517c139014d28b613b81d7055928ae2a1853f0842283a0aec21b02b928a610d81ec944f0d8c2624a2583c6130a511c1f302ad27d60b0817513e9288632185ca93eb27d40ab4a1d890628724f3c3bb13cd287e1ae82f4943b06340b74201840225ba4cec3651339286e1b78a1985f60ebc17b4a1788c60bd24eec31f13b924de49b82c2942b13441c383850782280a509c5430a7a09d42a94a11843a249a507c27b0aa5263611e852084530e1c1c08007075e2632113c2290546089a506c17f02c1282e239830d05ad282623b83a105b5281e1238520940b27e41c34a038802101422e4a018a82154c150856293ff24444ef49fd874227ee1c289f9800e0b6a4fbc4d1071127d60f981ec93e70d7426149f18bfe0b824f7c39506dd27b626489eb88e211ba4e5c21d139527a601589d693cf087c06f49e5802e0c3c32449e386120bd24f0c481061a0bd24efc17b0281277600b85d093b70d6416b49d78902)) (q (ReplayFast.packedGroup 6 0x6e45be8b3a98b32104238883c96ef17042ee8b77028921361c98bcf0ea520c641884771099300e60180a4938704ac4e14c5791ca11e44234c4d81c231325bcc1f905662de262ac8751842200a629c44b02713146613817d0b8a24445d24897912e11dc23988e8989f239423b8894989b0bec026405d872e034402e82c296f315cc5bc4c4b87222d0a624c051000515be159856e8be32dac2f88b428e97164c2eb427d82361d2a091c12304e609f2623c1e50175311610c8b698b9a17745b44c4380a22e32620c1e3098930fe1ca8b42952301442b9491d952224746134aa583fa2a924e1c3bf01bd17a62f481db0372001c0e789b11606270c13b820697672ecc3164c3d83f62de260cc1fb183130ee0fd8bee986f014c61b4c3983f20eae10c83aa986f23f45df856c986b29b45bd4a4782ea291a5bcc5c10bba2de232cc1f90cb129b61598a6c9867058c0df88f0986307e42318c2f80162f4a5bdc5dd0b822dea613c17d184d08e60b9823902dd225e44b8471113916de2db85d8985b0cdc6024c2b83722ab2614c1751475309e10c8160984b038406e4c23844205ca04bc00b0b1e255404b897101bd305e1dc8c1716d530862318ae98392258c0cf8ae91315307e2e185df16f1068e0b781730472068a428c4b110a130760e481a8925b18244968955183703f406f4975843a25d260cc915176212ba5e7c5c3179d305e2f88372982b07e45504c1383fa033a5e3c573178d2dc607181ff072a06040678b7115012b761818adc8be70c0c1c885f298230c0c607c3930be530361f480ea975302bc00580071751302e18185ba97532abc5d4804a97ff114422c8346808f2ffc023479982fa06043cc4907815e241c22080a298130fec2588628980f0604580c0e3060e2eb4580803c920f002c4834c0587720b8a4dfc3b9137d159e2b38bac920f02bc4838c0381460a6409c456f8ade2d0a600c393060217ce2f982c097ff03a407683f300952ff603a8079085a04920dac1b503552fee21e8a5a957b0ebc58641dd80562d540ca8a5d02e22af40ee4bf988ce29e24d8c075136201f25fbc00b000e0c540264965860e06044b24bf58b0617025f9c9a9028909de13b8b0897e30d941964bef84321962497c9ad0b7519660f686590bb206bc476892f03512fb6495836e97d725cc3294be98c020b82538c2a50556063c5384be788ae0f525ecc1ab03522ae412b8bd897cb0a2c1564be185162f825f1c2a105520a9c11281a302e12f76232846317b92f861468a5697bf09cc09249458b8606fc4a2814297bb0f045a78384938318f44e04aa783da035c0674191855a08840c843ad88a2114c1d64767804605c20c8c19102e11d4e2fb82c08e771d9c3a980d50e751d6622081368e83008c553472d8e5a1d6406987408e5b036406b872c953f0e1454f8388895b0a6409e41dd85ca07742564bdb83b602f2256c2e513e612b254fc41d075919361e08313151d16fe0a18a9f0b7d07760ee84ac8afb0a242be864c8a9710842a54bd983860ab239fc0e901c61cfa5ebc5c30bbe28f25eac2c1092613625e9c5c10bba28f60a18175147a07b25e8c6070c1e24445e7c5df16f52f360ca804c9797091c2924bc986060b025e3c5c102852f160be8bc3843e05845108652900b0e5c1c98804978305ec4ef815f177f06bc54e4bbd883a11725ddc9110bae24325dcc025062a0bda5dbc95501b92dde0d78b7703d52a460fd8aa4875707b40bd8a910bad0ea61d5845707512ed63168219176715e44858b6702c52ec6488890916f12ebe1d7820f0a1a14220ddc1bb15d52a661298a9894c7094c1fd8a62969711ec5a54b0383722c0a31dc2b50c75018e20d80629333062c4cc4b29856e2ca2593c47b164d2e8e1ac8ba29743132c5d04b8d8566000a22fc04f08bd2b6e0e38ada95cf2b9c52b4ad983862b62557c013155d27f623b89fc8a2711fc289444f88fe113a0cfc027171906760cf82ab03392dce18d8b7296af08ec076420b88fe082a2f7c0250bdd14ee148853a961b12245864b5589022d5a5a9c29d16a92a3e2448a8e96570acc5a94ac5856e2caa55ec3e715890dae1b58abc9577092455d4ac188562b0252cc47b14b1192e214864a975b0c1c1604b3382e205cc0c4818716652eae0248ba9848a03b205dc35f01752e9e15c848908dd0836137820c974b07e40a14ba388b2116c1ad82d705aa11dc1d34ba187420e14003864892770cfc0e0893a973f0e543144b9d877e0b8224ec1e7093a2e1229dc53b173710fc2b04aa98a1e2aa25ccc48708dd184626783cb071116b630885ac972f104c29683fe8a2711c428b84a4889f11c428b84a6846b08d41f0844f0a25137e26f8524972b0edc4f74b93832a120c5c8c171009a12ac11d8aba971f075c0de4b3980160bd417c82fb075e24d22d4cb8b1671041e2d4810693ab0acc18089d4971b07240b741e183c202fa1d2c05300050e8e1d183a508b92e2e17b835b05f12e2613b8202970f005c16a4747883e0cca03dc07b00ea107c3a345eb8bd616f25c2c35d09892e0e49c85951212034407d81ee94d70c3c5354b29883e0b641b08b289703072c0e282ac933f006c4cf4b7f89c6090c2744b7d800e042c03e4b7b83f22de60a289ab03dd2dde12581aa96eb0c2c3244ac786b2134455b84d113ee2b1c1c34b738732) (q (ReplayFast.packedGroup 6 0x121402e800f0f7e11bc26681348f7f319c3df82b100ba001c632459d8b3a07b23dfcc67090a001c005805d0fd2003c3ad87bf11be2c041cb897f11c9319e242805d001e319c23784cd18c531ce0fc81ed18df177c57a47c18eb61f02630c00b18c1319e242895298cb16ac43a4c638962235a301c4850c0531860fc8bad15e9298e0fc839314c5316e2428c59801e253262bcbcf15e931560ba820f0b7d1da60fc82b10ed130de63389e69683014c0958b4112712fde4d481408a370c4c28d84a497ab0fec129810980a604ac0848938975b177c2e1800b14792eae62d85049723182430788ed0bbe05845118a289683168406f4643922a190c5774b0196022d045d64b0180ba001c58045a9971616a4229834c97070eec5f68a3294330e4c50c4b0181c62c0451180ce96ef131c5bb4b3987262ce25bbc51709cd2cf602e800b000e086457a85790bbe27d2581c2fb15f52bd61c98a1a957706e40ac4a1d8a2e141250cc1fd0b19254e1c9800b123f0ac450c846091ff0e9450d47f3862a1fcc5fb48e78622130a426c25b034d20960ca8b908fe72aec25547e99622297c0c58a8302e2055c0eb82930fc72d6c156475b943a06340ab8b3d02a91d5e5ad8a2c8c0b2c7c3e746038a12141457a82f88b57171c2d542918522158a2d8c1c915cd16ae10c8aa1144605822b8c21b16d10c9e27484e304862b0a096c21911fd01fe632847908ea22ca02ecc7100ba01fa073c219137501763f9821918b2118c00582b1072e07f44da85d90bba175c4aa85970bea15cc2c480d1019e0b0c160805d09b6106c07382fb06a609b419382f70c0a180c1d785b10aee037c096811c838709bc103414d8372176c59d414b8bb217742eb88ed0bea16245ea8160826b12c44734105843215c204bc46303ba11f203fc86d012e31c40828c6300fe0e5c06087f30562118c426881900a604ac2b4856712a6062c3da407f8fe6070c03f8824820b31c404b87f318421fa46108105072e134c10480c10fe6070c15881351012014c09581fd17061d5c1bd875a820b1fcc62c407f88f20ac42318053025615a44a9814d030e052c02989390b5604ac03f81ab0496041408c811b16061f72085c1fd1541025e0e18869012e1fcc0e18c5718aa013c41d84d31842030c08587e2812f070c43a8b77123e070c62a82b10aca24042c985730bba15a4231800b072e0b0417d82f705ea0ebc19b809703fa07b406980ce96ef070c3f98c56923f070c5d547f396ee07ec48f87f29863038c067491f84321cac0d781ab0352092c0df891e96ef1fcc6288c5e8fe721b46398c6f0fe62ddc6304135826a071c5734b7780a60ac42b98463001607e46188c3716ee0cdc10e8c7c92a7002c0b8816f041e254a63ec2f9079621c263dc3cb05f11fce6398c7b05fa218c61087f298f70ac4029857305fa30c442e4c79868a0d0c22e4c77879a0d1417c4c7591da31a2639c819018231be0e188c297570bf44564b7d9756012a3c6c1390141070e17e88a3038631bc6228c62838731cc17e88a3027e31641c8878d06da0ac4061800303fa1634027832516fa1f6a0c8c1c30321286631d85f514312efe5df814098e720fc1c98c71179e1e321a7c4b1069d31c617e88a2957301443e44aa7835e06fc53f4191838e06420eec1dd177104262d5810892a706fc4a9458d8b1a0b0c2fb85990bbe2a9a2edc1a90496176a3c6c4630016286a39fc50f0776193a085c1b916762ae408581a88bd31cfc3c6410b821617a250dc60f0bee286a637c39308c6002c636c5f50c1a286e50d82c080c7018c4934c6b877618ea634c2191251319e07f837298cb20d4238883698b7142457ac29715e929b610e8aee8eab08f429242fd85fa1d545364c3d84322d4e2b98b6895bb11945094a6d9116271623d883e8ed7118c3b4c00b0c5a2a842e18c5a8eab04fc4e284d3041207e416e846300162f3c5368601091624744368c2118c21d540f685d71222050c1a58175067e05c42dd849109261da43b584bf047a116c292475585ba002c107817302e2071c1a5833f05c6035c06c873d0eaa091407684530279271661e8c5f18a22b720f5c5c10bba050c4e281ea95bb0bf462780c118be2b7423b8b52987b30f45b18c3f10da18346184c3d85fa317c6288c3d186217fc602833f18c1309e2b58c26987b21bc23b8852983f16dc0f84bef83f6307a536c1fb05fa2f3c61e860f187e31940788a6d18ce2fbc435847316a5319e0ad8c2116a611cc3fc4c65987611cc40680c1110d2546078895096a70bf4429880d184230c453687ec92971d644a58b530a85317606f810103e1316641f847911a530ee46080c1102d211e62c847508f22332412cc570182202423c88249013211c0608808972b21f4238887e95bb2314060881918ba314443742fd95ba0c0417e82b31186030440c8b95107e11e4469839703fa0b042fb85990bbe000c0688bd181f207ba5cacc5118c621b45368c3095bb317c426839703fa2f3c61e85f70b2e2b7416080cf05f603844268c5f0016001c46587b5179a30ec43642fd9802317c17e884d919611d441f42fd83fa0e4c5e78bd1109a2dec2fb863d172a0dc41b782fd0b2e0b0c26c8431082208d40674c6390da318661087fa91ef0acc47b8b6a98bf232c23888d298bb30846188a6d0ff9316e4e28ba496fb) (ReplayFast.packedGroup 6 0x110c25583e707a108d611a807f01fa16c40158483056217843ff458d890606543b340fd80fe0ac407e83bb043a2d0454c88a90fe208ce241823280ff01fc11a858d09020ae423882b112b217c41dd821d1532145443945f190e211c415c848112b2018c2f8865904a6237232cc2b90562041429880530fbe210c3ff8019120917c653188dc8b1b0ac407e851510c503f611a88ba80ff01fc1c88235056223541dd8aa917060dbc304860f12aa03f4414847516a2181207ec9e701fa291203fc23500fe163424582b111b2291402888410fba211c58f458d8572018c15888d9043a1634437817b0ed116361dd821d1682291402887dd0ffa2dbc3db45158cb215c21d8c9d916ce28ca03fc235044e122c1b682b107a622fc43283bb043a1b6c28a807f148a01441d84515843a0eec03182b1148a19645a080510b9a1fd43ea816116de05ec3d644d98776248211ac47f0916145445184d9046a00ac2c68475108e0e4447f8c210fcd08d626c848b0b1a11d44238829043213ac11a45e9802a055a26cc47f0562136401585b70b1a11c461087fd0bc30e9457a45b780560e440fd8bd714351366266847f0916163423882b10b6e0e445f7860f0c7a286c26c80290bba15cc02987fa8b6f0ac45ca821918e600a401287fd0f6e014c5ac81050b82092c4d489de8b1b0ae44cb45898012003449e44d9872207ec26c836f175e07b20e6c19f03920734570457d80a631d42b4453185620144082451591ae0e4c60442ff907a1f9c427878e846707244c5819f035209740c98ade811f06bc54a408b9622062c54181b31769018e04583b912a2017403183931802303c4df8b430ade0bfc304860f011e255431f85df179e14c410e89210465018e045806300ba003c4cb8b49072630042b7808f10d508ce10e84f909ee07b406f8233011a15f428a4531908621c43f988ce8117022c451452d8b42040608080de8a570ee410e8a450836040c07f85b71465106e1dc892d06e50fe641c893d11690ed627484e303e614340f6897309ed0ec641b8b1f0fa909562f0825480c70ec41c9856f1686183c2f88bcf0602023c031805d0016001c4228873127a23421d8c06316b9082e10c89f4811f0e4c5a1860f0bbe1824476895511de0ee402e800b000e0864170816302c203740f680df137e0bec18181bf011e05d407081f303f204a419b804d02ae029c3ba41cd844607340b9406380c60ac41dc8393168624cc304863f0c1e177c20d83b10c0e240416082fb180230441b680c300ba002c003820b179e0ed444083f90a561fcc4dc87c3166a2b645888ad68a57212c5c9879287f30fe424188ea8837087451984f90a6224521dac39318222d0c307860712020b0417d8bcf18020174007800b000e0ec41da8487122e0fe61fc87e90f810fe642488250f210ed6007887f130e21f21d8c3931686181c30785df0b1207f426d81ef0a5a14ac5cf420b8726018c5a1860d1889018e03182b112fe022c45d406392a22ce40318b3904160e4c045805d0016001c431848707622c043f487aa8763022c419420b81160174007820b130e245c430420b89d60db41c9808b00ba002c00382bd07520ec40fe8235041e218c24381710416063445843b1916611fc1d8420b906a082410581950bd10ec645988650eb620da031c39303f216341da8487175a1efc30785f70b2e0dc41b782c101a2033c1fc83b106a6035c03143b5811621720a5c1fd029626d211ac39303fa248450c89b5076a17742eb85970bea162406880cf0582136420d835304692ed656d82ac97330bec5b54b918956130e0f384c296730ac459c4b5d811622f25a8c2b1189124f6241875a9237131c28b84e28fe7120c3f94917898e2e623a9cb8d0ea5213e2418195033d022e1b6808a8ed305842e6865996a215ca29ac5570a69180e0ba8b5c8bb7079405e429f888a1572144c4c70a2e180a142c21b0cb107de2ed81aa83a3022c4614135872e09f2072c1f302ea246a045c1350562002c3b4884f0726086406180f1011603940fc8c5103da177c57a8481119d0396158839301e2210c045c21907760dbc304860f12aa23b431f85df0006279c06e89d902c213e45148a33050a039404581d1051207dc14f415d9722245c12581ab035a06bc0df8141127a05725c8c5d90bae23b44888bbf02b92d4e2e18bf696a30eec5a8429d853a158a5a8c5a30c1a30da59ec4b111b92ce62588bb4909f213c4364aa987760e445f689ca909f04d43b4848918c216c4427839307760dbc303890100162ce416082fb05ee110c1e8845b069929161dd821d1272182c2d0890901be0404519497f843a0eec3214913843a0eec48946438962190a4a9c04f16a524a610d8928925723d449448ff856223fa3b4c13500ba001c3b4848910da23541c989528ed31da409a88d5077624ac59e886c9257017458f87db11aa003c00580070fd216c43f98c630f6a1fec465862b060e117c55488d28ed304d402e82b1000e1da42d583931255254e1dd836f04322e42495cc6b1101239607180dc91bf094c5a8892b122d1fce005800714891da62448952826b030c078848500ba319c09a880903f21da4434821918a207b461d85d712222e940ba817b0fe61ec23b4cc6700ba121462c88c90962121463380c301e204d43b488088f7f07e4617413598ce)))) (q (q (ReplayFast.packedGroup 6 0x23e62448b0d1716255a3e1c43d083a0e6463c845d0692276a329c21902c624fc06f463389622a6a217c5d90c1226da092c42f0502049218bc359062e0b5a2f0c44305ae0d642be458d870a2fec1c444df89960e8426f44f388e60b5c19489d289bf17841c244b38016029224fc41d08c611743c6843d0a1623e4178823d093e137a24bc46305f210f45c5838517ba2ef224ac4890c8a18cc28784f30966125c24a817505f62a8c547820f075e194a279c50f00561224322863309e613d41d7820f05ee2a8c17d8aaa8a5716343e1852a920301bc0f041338266293247fc481128d23e6242850491ef118c17382d691eb11ec4d148eb8ae61774519474d879628da393c7270e9922fe2688380916b06b45c781aa916312044e646238c46301230cc0070c312206003837b05b5025601880948aef00542bb41078256041c481487d818a19ca43bc2fb05b121560fd872c909f24244da4763800a1922398c2b311ea057a38ec7630e3a00c4398484b8c621762424c1f90b7d1d861598760908f0cfc47c461985a20e1a276c4ed0c311db618685d08ec3000c5f4475d8ec21db406a875c8ec3035c06987609073143c53d4837806a00cc38c4835861e0c340d04833848a263a412c3ef01d5201623984aa8feb2b1429147f395920b823f4c01d0ed22b7c0ac47d582e207640b9454d8a9a2c1c1cf85508f870fbc5ab461383ca02fa2bbc47512d50ffe2bb861307fd1f0623d81548f7f10bc2a947ad8372069a13cc4890a59049e13c8126873f0e7c317423b847603ba34dc12b0d351e4e11b8be48f230ad42b9473b890211ba396c72d0e751e3620e843f08b90a560bd8a7d028504ee1a58295089604ec52b4775890e12241e94769803a2c123b3c41f081d1d6e3ad8855072a21623adc397072621da131c0a118a60292118c26304611b6e013816c8cb310a409242318462179204cc44b013204da31bc4cb00160e1400284770bc118be26583868c3b07b42ec88ef1739182e1f8851c8c0b13a427183f10486148a2f8c4cb07420e122f0c64905b62bb41c3458988860d322bec9d10c910c461888a1f094904b60eb812c8adf12145984191890e06422adc0291695022e011808a8a63120c53842df85660b7a296c0230fd1146e240851a8a57008c5e6447d85562662235cb290c81106e238891a87cf0aec54343d788ee2e8217fc021155d093600b861c846b132c4fe419f89022ee20a7c013015e0084025412d822e0a640e7410388d62ba203fc12d1802053c096807f0562067c3fc80530205067e29581cd119d053e096824d00fe21aa0a5c2b9120903960ac80e502a904b6451812d0056122415885e10be204b60a582b1025a014c522814f10e104b6436814b057201fc03182b10a2a233c3ff8029002208d412581ad035606fc0d7812d14fe01440cf80190fbd08d610c8c270cb1052e0a5886d029f0ac42be414b890a0ae403f8063046a133423782ff0496053c1eb87eb0572052c3158c510fcd052e10c836d100a052c3fe43d7805206b40df886d0432058c2bc8af4829f0ae443587f9043200a400881ab029e06bc493883c85ff0ae411a84cd090a11bc03182ff07ae1fac10c853103e21f242ec8bf911da28343bc43d785721334242846f01e2018c0148c7700220f9c31583d7035a2bdc0d4825d00d21e321f3c2b900c600a4008807f057a11f40a781a907af06fc4af886c85ff01fc43587f9043200a463781f0846b08d412988d6846b0ac44368c6314c9073624380270392308c0e6419f90861454414418f862a12aa080c367144901fe0c782b100fe14ac08083b9033e30443dc419f890606542c6819f041e2d043ff418f856201fc08082ff046a304428b84c708e2120c1dc83e70f76253400682330ef2014c5a0856f041e0e2c28381710ab6063c1eb43e797aa2a645458778846b0bfc03f8101046a30842968c210f6e1ff4181841a846b0bfc158807f0202120c11a818d033e0f9c296c3910be615bc029877887cf120c0c6819f0ffa16245ea8b4911b508d617f807f091609341dc83e70722312c2f9856f0c1e1e3c0fd823487cf0bfc03f81010f6e0c0c1f388db0466106c3fe42ff856201fc08084830772122c0168b3f032a008c52e858d033e083c5a08a9905fe20040c8852d08e2145c22784ab06ce2894575452d849a0ee41b688050ffa2d0c2b781fb046a183a20dc05311ed0f9e1fd8c16849b0ac407f42358b4a170c2ef8143028a08d40f781d304220854126818482030ac403f80ff02020f9c02980510fd61f3c20d8c110f2d106e2388b1f10520e4c057801300420ee45a1862f126a181c19282fb122218dc53a804a87cf01fc081c3930add03fe1dc821907ce106c08180ff183d0f9e10c83b91272182c2968104820301fc08083b90c0a0e4462585f30ade182430783e70f2d181660887b687cf25542ef8219046b306c0f8410180fe040411a80130f9e2d8c3ee423580fe04041dc806311a60e44625856f0c12181c307805312aa23b448085df17de0b0417d823511f6119c1f3820b0c090f9e01088290f9a08646128aae846b1fac3f384750415040615883b900a224e42b7860b0b420e444378219020214c20eec3e708e2077207ec475127901fe11a83bb043a0ac45a0807f01fa17c62d887fa83bb120c0ee43e789062d545dc8315032a) (ReplayFast.packedGroup 6 0x1cfa04ec4090139145615988f28a2712043a8413388aa04ca283c2b50a2903fe15980fe898f0ac42b344ab896214d221bc395105d10ce01588f886d311ec3f44317898e26a217ec3a112610b8e00b89b684f3005413c429d883e2542145c28b14910a1e00a852c84eb09d429c4269899e276a0eac41f095505b61f587348263113414e40f38a2e131c23884e304f62dda066c509088a141a021c3690086176a05ccad30a350236005800709020c5a040c2d708fe285c289851708aa130c40240378016001c05380a3006e217c52540338c120ee44aa80330252038c06d405986d202e201bc00b14322932019c6390b6a1ca430782b50006182447783b9138e181c2c989550b020bf41b6800b000e038c06e80db041e0a1c31882fb0c920b5c219838b019a30c41168269006605c40ba80370152020402c80a30f9629fc3e3403381e623bc4e385810016120c3ba82e3011a10dc09885b3006600dc054805901461f2a019c02d02ea00cc0ea816d0eb6292c56887208eb70d8c1b287208867015c17e80070c920e2c07186070b26033430489550772037430782b50006036c079828711de0b8c046833d08651ca630488ef185918e630488ef185a16d430782b50006182447783b912aa038c06d89a70c720234602463980c61fba2dac5b50c1223bc1dc89c712aa018c1b680e301ba216439488570eb6018c007821d0c712166304895501c6037447789c70c0e164c6188219001e215c0fe821d10b218e64c3885a8b6b18244778c05066e182447786070b260bf4003833f16d60bec324838b0b6a07e461845b585fa18244778b6b05f60ee44e387290c7110ce09884330b691ca61dc860912aa038c10c80dc8c732aa400382d70c0e164c3048581005a002c05187290c7220a2554c00b0fce1fe453f87ea83b7076c5924aa7883e10f420580c10ecd01ae1b28333065a01ac32447c783f21f1a54fc35d069921e61f2836908b90f161e2845c90bf0d9416b47278e4e219c1dc88788e4f0eec1df885e8bcb0e2c31d425584aa1792392ca0313ed1c6e124819f157d0a3614d828d0a7d0a4622282908e332cbc2b143b5843a0ed238bc41f08761172042c0850e361c5c04887188e471c9c39280d901ae1c8a3d0c2d904051e561fa87a102fa1e52531c48507960bc24f8c9f114c52a6e52e8223880e1172110c22304420ab254ac01302952736014848518f51376215854f09ba2732545c00b000e273c17b4a2586c628924adc4cf071120be558895a87470e8c16d431b87da0c6a413c2b90056074400840e9848a03a2325c3bf01c60c145788b9c8a3700ac244816e8a3312041868473094a146c28c83ed0ea1137e2a38332862f0c3418b429988ee137a04ec2bb0c96097c4788011022e027414c8ae48f172a3c11343f58f1620bc0bf882684930fd41248522950f07d42f645398a722c1a53fc01d01f929f622a845b079d13ce00d84f294f70d0c014830905e529d6305851d07321922538c1e70345299615a84ae8c470ad4311462f874218ba531c2b308c1125e23284968fc7082436947d584de00ac2448be10faa1f8a52ec389070e29161e38a1f873a11721f8c361066501f623c84cb0742190416c84e307e2266a03ac00700ea2fc403e4a1d88c611a4273479b890a1e6a50cc35b06d2028a50bc6490a260d8c1d1431788e60bdc17a831708e6273a022c02509122a3c0228170941b112c04f84ac93fb0d8c2be461988ee0e8426582d30c3219224fcc1750ed1026e1af809a8c0711fc238860293eb15fc2cd46478b4a191a4f3c17102ae05bc0b4815493bf10ec207461d843a18724edc007000a276624283cb07120e144e9c2f9171610f420e8b4f08b9239e26783cb153d1e4e1378792895710f41ac845c894f120425588e7094d27460ec82ab054a2b824e7c4430af926fe2398017033e27744c18b5507c61094221831708b91db6186848108e60f2c26782f705e20014005876d0f860e2239dc2b90e7526de23d852c935311fc50e493583f228f243bc21d0e97001c0f6852b0bb20e2c2c08b030c9114ae0f6874b18610c7e18f80170a56277231cc01d08f618e40aa81f302ea30c457d838b10ed12f608b811104e62c7204dc09b17b505ae28784bc82d305a40b58934934b122455149a388ce268a05bc1e5016d268e0d58b21035124be182892f12f126665fa803a93232ab455388f092ff2b3c5478359164d0a3e088828f022917ae2f5849a9073086c41c464b94a21024556825f0c96045224bc497071125d617c8b8b0cad0646011819092d700944c1830f142d1b0e0e085570d861b8c14d855e92bf10f41a6495784c20a340d4493188ee132c5024901873a1d9448082e517fd240616a82d3000e11941c3476587020e0c23289f88ea311cc3b6893116da001412389cf13ad1d3e16d89a505a509c6138873984ba0ab2250c1e709421ce218dc31b0ba10a3e147813c8e6b1094399c36108b91ca61b2890081a71ca4069873501b21cca069c0d301aa1d92394c7510e52035c3a744fb89f6273a4a8c3590665251e26783c9071124fe2258334927b09bc14682ac8f830074015848902de2a8c3b487c1126b0a4c3ab492d8732117212dcad9055a096c59a4637874218da48dc9751465245e1f889908f370f3417c47898f3607ec3c441d583aa1792482c24101d1)) (q (ReplayFast.packedGroup 6 0x31428185630a6e0a8415184fb01920814235888d111e087415440c9876a031428183c70796158c14d8a5700ea1344252853706ea0ac4106848b11621cec0648896841b0ed406283c70796158c03a82a309f61344252853706ea0a02062c07509a20ed41e383cb094a0dd420483f707820ebc062853f047222c41ba8075076a11ac1d783cb168e08fc10682818502234a273c309004a27945c3846304830d644f1423f91a60a041208237047e1f542f788cb09c3135c421882910b21e3a26bc8d5178a21b2140c28111960a2e28788d485031c0436984d70e2508e6268853f04960ac4446880d111e0974140828b019212240158239043a07242d387ec81930ac44478853043e089c064428b8562090c11b84e085030ac4447888d09a214fc2908281051613863ea8853043e0aa636f86e109aa1b5a140c2b1111e089410e80c98dc21b5c26b86ca818b01d426883b5078e0f2c25283c108ba0ac4507855305420aa41538225018a22c439d888d111e11d410e882d03f61b2a062c075076a0f2c1e0852105020dd426089350612263c27088cb018a123437f86d101921a4a062c6770dd6031434644e18e021b4c0648694894b284c1488a00878b0f341e2444589020c3423984a4881b001c02e8648876b0acc451407d8dca1ba426a86e680eb0ed415982b1110601d4328850100fa01d21dac3b500ea1324157840d13da132403a83b5081a0ac422286511111111603a83b5079611142b184c900ea0ed420683cb0aaa0abc1d782970536295c4ac84d3056211dc318888f10a605f442f440d87961114158846305d612042b182a105462b0c44583a10f42139a1dac3b509a60ac415a8c4e876b0abc264846f00ea140403ec4450e3101d647c84c900ea01f4528840909c214f203ec07508e211e415888b51656203403e802b004a00a40ce83f515961a6c3f6407d856222d440684d300ea18c444b805d11f22cac1e5888f00fa0ebc10e83b50fda2a543ce818110910ed609580df0b3616844aa89110b96176449287c710a501d645a82b111f22cac1e5888f078201f41d78075043a1674518802b004a03ac113879d024b038c33a4075916a049403a82b1116a23e459583cb111e13241d783b5081a14f2092c2b1101a2cac01280290f3a303456587ed01c604ac3364075824a151c15888b511f22cac1e5888f00fa0ebc157821d127a06bc03a80110b3b0ac400980190f3a20b447281f90b3924f61588927163e20b245ac07d11f20acc23b83a10036267c504864906520f9422e83c7114501f647c84c9126a22d429e88f9126a0e8423b84c9116a138c2748243087601f44bd826f040522d61d085470a920fc4235827511690fc617e83f10c3124d6158888a817f300c05f8a4b054a28ba498c48113d923e615a88c291e70a7c42b489d8aae122c287851d0e291f8e2ab86e28ce70b4c3058c0d05b6006c17d864100c205044798181119a07fc071889d0ce505063c787b90f6e1ecc0ff850f0fc50186030878f0f721edc0a087b280c30184479c841107a210c3e4c50f0bd7038c34141418bd62a02030c0e315f619e433785810c2616f432e8141150201843ee402f8ede1f243e781c1005d23a615a883b118221a4463870382fa057236ac703018e031436a81270d3117ae28785ea8c8f2fac4da45298d0a14a434344f781ba191c27b489d8c82082242bc5570d0d1e562448385083a0e22189c48117160c4c17b4729890e18441e5841d07090fd63ca83f50e52060442b432388a610ec19182f090bf087c51d8a2109f121660bf8bc2906f289c62082a917f91ca60bd83f4893305fc24c431386261172156c18703120ab21f9cb6b13922d0a01fc03f07e60c8a0e5c05d08ca2be20e2c1c5039628b4394441d80561072418c535135a271a1d5c1fb0755119e02e8467002a2a4a3f7c05d0fdd20be0148a308b93070463485c914ed20161dc80de8fdf0f2c24b47e980ba2fe23e5cba50b862bd23e3c46312691efe2e085cd17811e2600d832905a916e60b382f10052120401285b903411dd6037899c879f0f941e7476b9776176a3adc47912cd1d462878a6709e91cfe19f82de87870e6c1e18380885f10bc06e413b86160f0417b405d80ba04ec4e243e988ae0fa417f84148e6f034c396818102fa1e2239aca81128627ba09bcacb026e112c17c41a382e608e40d182a504491a7e19582d48277017423b847302761a7c62888e88d3f0174239891d119504ee4368c7118421cd40df805d08f611dc10481f90e6e04ec5a6833708c6002c00387fb0ed6318c34f8539069a257c2248adc8d3f03042b6881882770cdc15a87fb11861cd406081bf103204ec34f473783f20174231800b05ea0c3c3da805d08e6232c231800b05ea0bec0c085350b7a160457d428185021efa39ac1f908c6002c0b98c5502dd1a7e2b6812b0d3d1ca649e81aa8e43013c49c471f837e2b9a318c631106115662ac8ba480bb0174445471d8152024a31ccbdf08b202f2110c221166518c623c889c8c1f05fc53744a597221292017c71d106e1c7c01787368c13255c0d546078a2e0c5c28482971735176e0fd85348b6b0fac3c645b3883e2654207441d883a2d3c2194593831a2a8a2b3c02b0912005c535830f0a72273c17a45399746278a29ac1810285127e232849e820f014c083452d856a) (q (ReplayFast.packedGroup 6 0x255c0e1826f03fe20fa1fec68f07fa1a4a27bc41f084a0e0a1bcc00100ea24d41da89cd005227841e383c105221164194836106c60d9456785e30aba03ac1bc84f3874213c628e84ef847e232a1bcc075075e028c0528129037e194c438837910e51356071866e898b00a417944bb897612e438840878cda021c33d44c386ca2f6a252c02505e5124e307817f12c107660ec85b889231104256427b9582154413d89b2891b198c37b80870d4d11ae17882f308c61d8a216c27b0aa10ff625a8698825f046c15a86890d321a4434b812f07f910561d084cb0701104e1c4838309960eb20f4ca2703d220da205c6810d0e12dc33843e98e0e035435543798aae0de21e2c5290cfd0e1e0fe837f843214aa092c5270562157411382ef10b61e9410c812485df155c177870b09de1b8a1bcc6d50d0d0dde332865f091a199a18dc9d7088a001418d432b800a275a177c7150e1213c436f426d8e2a1b2425b870c838726cc58c81c2823b017423740fb84da104c07d8b970b5a0472154c55712350a461da8061058a0b1c16483e50002279447c83c707961174215828114ea303414588cb00020a443da818102fe20fc3e08871044e143c10e86de85231edc0c0817f107e1f04437428b8d6e1af435d866f09aa0bb2030c06107c60ed452288f880c30acc030828b0ba200144f088a28517018420683b505161d1c4ca88f9070e11a423282f5000a15f2145c061076a2b3c20682d900ea0ad41d7801b065619241e2846308ca11dc17a802505160e1c41d88c110d2231c462879917850a2e21d840b07821c5a030c8f90886103416c8061083e10b455b839f08ca15f400b8209181a20fc46981ff83fe1a2c43e86ce80c3110c030845c837b0f8c50f416595c206a457b82a50379037e4a78326817f01741bf8ba6800324d447c800100c30f041da400180c2000447c80df08b20e741da83cb051602fc20682d905a6130c55b84cb0a26059205fc06101be116447c828b06ea00041da802908a20b9414882c9105e02fa064c0c90d490a4647c80df073a0ed41e5830d05020a2c22c80610ce50a2e00083b500c211cc23d81658b62067206fc2b311f2000403080df11460f1c0148c7908ba27844f1830909120b640ce40df80c220cc00088f902ea0ebc1d083b50796291463c8309159e00a44f088cb016602de17688d900ea23cc46d40b391aa2f0c4364061906600040598061002e0f941f183e880c3000441980b311f2018452283b480c3018447c80df076902ce00b8021063202c40244061816623e2000c2b1111623e41da83c100c229144198001049a0d941af896a80030ed447c806110660e841bb8165000202dc10287b501c622c45a388cb05161a0a11dc65d01c61ed2102c7fd0f6e1f7417680ab0cb9018647c83b5078e0f040b2800102ea0ebc06f80b704760bec186830908ba0a043058061085620cc10287b70fba0bb4148865c840b081415482ef0f650aa614882a90fbd0bbe3dc829b843a191a148c0ab05521ffa102c2050cc101860b283b504760c3447c83c707820c2422e82810c16000406f82fb02ea19044198060850311dc26583270856108417e423b82ca0ed447c800101be02dc11d828105a600141e38291066a2782148c165076a23e400080df016e08ec14082d305b20f1c0ce8335159d0a0647c8833000a103416c807508c6119423b847305ea0e1c5a3819d0a9600c41ae828080630a4446580310d0619dc246868080630bb414d86f10cce00c43da429b89aa0a6a176c0e30f6d0a6e37f848d0dd50a4634287130cd21bcc3878031091a1eca11dc40d05b2037c2e8864905aa06742328ab7159e0d6420a40df802e0c3c27389e5081a0b5420a8465156d000647c82b301be00020b2c2b311f2037e1e588a2812b006c23b83a114120dd43998648800323e40008095126a02ce1da83c1078e0c3c06f845d016620cc126409591f20ac415782b30f4e1e741e083c705da037c04a845d0652296204ac3c70522067401580df0129000647c82af005a0a6c1da83c1078e11ac00080df08ba0ca452c819d0056025206fc01b073a1a7a04ac01b07820f1c22e83790f110006235829b076a00b415883af111e2224000800500320674419848901c6087433b84f70cea12340b28a710d01000614d82b1111223e41da888f005a05d415783af000200ac177819d10a62f0c3ad888c80030ac43f688f9076a223c23583c114622b2c406812b0002214c10f82270d410006351802d00020ebc567821d066e1a8406f823b0b3e19b44a4809488d723e41da817505620ebc17d82ed0552223a176c2ed078e0f04157801b06121174120837485370acc14d88a286eb0e744cf429b91f205d415883af078e0a44447829b05f60aa610e88e513ea2bea14dc8f9078e0a4414d42a18c8a168c472429b856201d444888f9111e0f1c1e0802d02ea0ebc14f85570dea217c4298acf03260d34077835f0d0e00c43354291861a13ca140c4c515a2079c28d424180ba004203ac2b500ea230a11fc23f0e1a1bc424886ba847f08fc359848d0d7108fe249848f0ddd08e609586a080eb0ed41e584d100ea1164200820d0856109c50a805d140a24d2106c541052214f2102c66709aa19a2064c6ad09aa1aba062c3090c920b4c002824080eb0ed41e383cb09a201d415884a506ea) (ReplayFast.packedGroup 6 0xa9415580ef027a081441f84d700c106860d089f2838724d40b6801700360dac002814f037e0acc42e81c10fe20294050835d037b112c1a3416d926a00840b682d708e613040d0c1e3153905b649a83b502cb0c34566414f837e053c28d83b4829f24d401084a114b2079c0df84c108e6064c16b801b02c9050602e8496825f1154191412588a2114c1d34111800e017416b40f79306118c53540ed890a133c4ad8505001625d206cc235061201d43058525090a09a4267823d05b6142c1ce89750f1a002c4ad40bd81d620fc14580b38302050204cc02100ea0f1c1e581bd08ba02261408672810f0004547819c810b0e74522872515361634178407587320c2c20682d305aa00145ee407384d21fbc16d406d837e02140a7848c80c31fe40ff8084807f2c4c0d0402f88f62a32010c2b5118624d401783b500420d841868291010d008601f83b5126a0084036807500020f2c1e0806106520d8c1b28b6d0bc601cc3fe87dd168e0262039c45908ee0e8406480c480db00fc1da802f018224d42f884f700da2a3c1688399011201ca04cc8cd0f6e02ac1bb4073855e004401280eb00e5022606084cf14c60d6454d407390de236410d822705da19d201fc3b5005e24d401f808700e500fe000803e80e7134c1da802f018224d427b806d05a20b3c1cc808906f22a6c203894708d229ac178878b104a112c08b8111097a01cc0e1883f04122152044c935005e0ed403682cf05a22a3c51b84d306b20d8c1b288ff05e6298c2528a75104a08ec1138125119608fc0ba81d90166026433d80890ce1026607180d70f2e1ee436187ba810f030427b8361058a0c2c1118382807f134c1da8935079601841b0836316da00fa036c0c109ee0e0c1c2840708d21194062845d0e922dd2030c93505220c34030402f8566228c49a802f00da0d84186829080db24d401783cb078e000403a806108b20d8c2078b6d0c3200fe5a384ee805f24d4010803f06b200bc4af8045899e12141ac8611070201741628a8a805f24d401f835900420114239830d13ae067c046848113d20f5c00284f712be24fc2e88b730cae2b1c412878b010e148415182ab054e091c0e780bd09ba19642548a2517fa00bc03687e502361c8a043c445126901b60b6881d025e1f7a022c935007e0d6419b8021056a01b438d834d12be114c5ab80eb01da0114535830f055609142348b85071208fc3fc8c3b0b9221aa036c03f004201b419a80210ffe1fe449a8453089610f420a851d0ffa143c0f4406d926a00fc0108087002e29ac187824d0bde118c2348489093a0f5c32480990eea311c3e1838914ea015c03680d9044e1d741f4814f0e460f7c1aa87050d4e1b0413580f6810f00fc0108935010e0b1c16282c905ce0ba41a48383026e105430580d9053f0bb407ac1ff01ea08e6287823881eb03d438441ff81c61eca06cc2b50d0619b4095881d1876143c40d4087807e0084547893f044e021c06c8674810f24d41eb81fe807f008449a8b0d11fe00fc17983d714c60bc423584a5000a002c2318469073229d41c480eb0eb2049404381ff85da07fc11cc0e30f7107fe0ff86a7044e053a0ffc12b01aa1e0440588170dda00d45e14087804219ec3368087012219742618670824b00843bc87f90ffe1f243fe403f926a23fc586802105f60d8416382c505920c2c187807d007e002c17c80eb08d212141c082270eb2266c21f812502da1fac400821f0fc505b6113816d043e1a8436c80d50ce905b6405821d0471053e06b80d50d41049601087ff119e1ee4438849301c6021a01fc9350be213dc1c283830c2e133c21f822714ea235401bc2ef119621cc46d88390f75008615882b3006e0d6447c8021110600fc03a800105ca0f2c1e08331065a22440a7829f0e2e10ac3ce80eb01c60f1201fc021007e0ac415985b1110500fe01082b111f200dc1598883068a07fc0b6802906b20abc17f84f7070a285430b832f0626245c2678891105e262401f812485ff0ac401088f9006e0acc441834503fe05b4429821905ce01741f38891154e0e04267888f044e15743f141ff85620acc0108883005223e401b835905ee11a42428481111e22240ff8381083e0cb20ffc03705620acc0108883068a23e41ac8425065e11741cd83ed07de223417f850f0bd61e72010c8f9006e0d6415981ff08e60ff4216838b05a20b141cc83a106f2273c452844b03fa1104010831f10ba08644da85d90bba23b42cb8161148e304a220c2b307161e9c07580e30a56036633e80d90cd910b60ff89dd05660ff43d388f9006e0d641a38a4108a6110c21e807d070222a426780eb114e038c42b43fd83fe00dc1ac8029061a01844eb41ff83fe232a1bcc425125907fe01b8359052223e40ff82c5076a0d14185899b00fa10541c084cf0aba234c121c8d5113a235a0ffc03706b20a4447c82b303fe10941cc8c79114507fe1ac840d07060e1421e81d508d20d1c014813a83d31c2434180f581aa1ab201bc03711f101f650188be806f0ed41bc893514f6273401489e1098a2c3417c830b058e0b14164830f044e11a44178385070203ac20f899b1406110421f8037014601bc03681e9019201f446940c988d2032429182a704862cda064c469143a10b4271407d89a6182c2a580c900fa2074177881e80fb134c1fe80f500fa))))) (q (q (q (ReplayFast.packedGroup 6 0x29605280b2833b000460a416d800215ca0b2c001121d00fe014803f05ed053e000821b02c606fc5598922828305ec06c413d92fe296209bc02b0021045e1dd82a115dd03de000851b134a06fc107834f0c860cdc55e40ef802e1214187802501dd03d62428007001603be17b8539079a15f2076c001043626ec2b981f30b9a30a44b740d98002268206bc4cf08ea261206ac41507ae08d418b843f133502f60fd821d077e272c30e85bf0bb200d45db40b989960aec4f540b780022a82059c637082a08d409d81d505f102961e583c7078211dc1d08281018a117204dc4890135028e000892a81370aec3ad403f807e0bd204cc00109620d3c4a2862c811310842074087899e1ca2042c4710e7501d6200839e80930fbc1f5804880e715ac0b0405980022502025c423022d00fe1e08c78806f00042ba403188ce0a1a000c2b1111600041da40218a0a1d54285400191f2008403a8001009600c43b683cb046a03ac01b8455061229ec5318a59151e00fc292823d054604f4039403791f200c426783cb004201d401b805d0c22127c1c2403791f200c413483cb0eda008403a82db05ae03640764031804223e4000804b00ea00dc1e38031148a117402c82d3061a022202cc02111f201d401b8031148a19041e3845d0002012c075846500ba11dc2398a5d0a3a10843da828b107e06044654031806e0ebc018802111f201d4000804b01d60c2452c8acf010a11dc2398058810b00c41848acf0042296401b83af11f201d4000804b01d60b5c16980050742278402cc0b709c2021201bc031004200dc18482f305e2001423182d6806f008447c8075046a02f428e8031161a000402580eb055e12fc02c8087003a2964320847b11ea1da4587802f05f60e2c0d281d703e6078411382070546073c01482f90022028c234837b0262150c01b87b906fe21c2043c02111f20004025807501d602f411a851d00622c3425f808680b3016435886c90d8e19c424781fe810f021411380730262021c383868101ae1b72043c087096a1bec24786b4810f029435f40318002008447c8031046a01d402580eb010e2404210839d017a14741458641107e02cc4654031810e008447c89010842116403a839d0c82000402580eb05ca0b4c23b84730a3a12fc018823f0136146c0424087804223e403a800100da021c1e382e508ba0d745b684f0810f008447c806d00ea31e4000804b01d602f428e803f08ba195c4af81cb0896021c01584890f8202e428d8be3013603541f3854f053e19e434086830cda197434383c50cfa10441ab83db09d9021e01088f900ea02f4000804b01d601641138073003a1da45878a35040e0a8c0e786c5013219c2039c209010a1cdc39681fd108100fe01080bd11f201d4000804b01d60c241ae8a59151e08fc0424001807e008447c8001017a03dc0ce802b0282021c03a807308661d941668ba711f20abc1be801080e700fc0108001017a03dc0ce8489005601cc0d18b0d03922d32039c021000202f407b803f033a00ac043830911f201d411a8bcb00e603b61ce8485099e14142da80ec807f008400088f9046a00fc0ba88d310da01640af85cb12122a9201fc0ef004223e403a800101ee02f411a8a5908f60c24320839d007e29545e5802b09122c3420e89750ab603b410283e70486232a06ac6a90e0a035433f40ef8042000407b80bd003a190447c807514b211ec184839d12d200fe00081e50086184c63c8b0d007d02f61958a0a814b123c38a409981aa1a72036c477074208d44c982d280b301641da406186b6195a02cc93500c202945b6802111f201d405e805905ae0b4c13484f280b324d4052806116da232c47c805909a2133c0108935017a01840528b6d037e012c184809901b208d403a80eb01ea2cb42af4059804224d405e88f900c202945b681bf00960c2404c80d9046a01d428d89fb059a0e7422e80eb01de0e24076800b0182089c07a8449089a029c57b8659156a016403687fa81eb01840df840b04da08e417640ef817a008449a88f900ea01843e1878d09761bf425b86f8817b008449a80a511f2012c03a806116da06fc28d846500ba11ec23b80eb010a03bc18482cb14ba0e1450a83cb0a96182c05e40ef814a06fc28d893500c22db401088f9009611ec03a80eb010a11dc02e846508c608fc28e85250796184411e850b0a7606b2042c86b107a1ecc0bd84d4809701d400b898312d60c3c012804b11ee119402e835f010a0b52052c71f014a00a443681c10ff5029649a8021000203dc4eb819d14b20c2423d80a503ca184c5898834814b0abc0108935000203dc4eb80a5002206740ba81bf056a03bc25982f9090a03d443481c10fed03d649a802114b20bec23d823501ea07043ff87f90ef220e43fe40f58f2e21c443781fd10ed03be49a8021000203dc4eb819d14b20c2c184864108f601840df82b505ce03bc434823501b20e74060837b10de2954076855b0cae04dc07a840a81df070449a802114b20b9c077855b0ff503be01089350c820ad41ce88c2814b001400e89d7033901860a7893502da001400d801706d601841b380ef037e0acc42e81c10fe202940de80a081df24d40b28061838624d40b6801700360dac00e8005029e06fc01081a113c20bd405282f308c612141d782d311d213041d083e3078e) (ReplayFast.packedGroup 6 0x17f447785a1085d0276060809c805b00b462888ca811f07e41c9896480bf02bc5d4402d805a01740078997013d012e098853e805b017c23982b7132e00b455688f1009606bc0df8ad50269017e025802d11e206fc04e805f0f6207e414a405f955a06bc47881bf01e2149c02f8ad50f39017e1c9825516f5012e016808f013a0994091825f11e2012c078852700be230c13280f102f22d8c446412384be23c40258265013a03c4293812300bd04061bc8101089d048e2648aad035e23c40df81f916f6249c0a2809f0bfe083c2de847f0a2e142447683af02be0a2c170409f850a235202fc88302f2227a025cb55152a027c025403f843207e4073892703da017c49b402d805a11cc15b89971872023c1328134805b2064047802d007e0aec0918c390f39048e2458b6f0fa201440fc82450692225c4cb888e807f00b401f8819011e13440a581230f69052e3df82130bea0e9209ac2850f71048e15d8b6f024601443ed412385760914142848b18be265c46a402d805a230a07fc1af0ca900fe01f88a3057224c410c827c807f00b404780ff110e220c2408b55062a067c1a1803e81ff023c016881911460ae42408b55062a067c54a893106860824091803f0fae23141d481fb026900fe268803f079628542008427041900b6016881901fe052a13ec1f7035e1cac48c817b0f6d099615b85fa829711cc15b848b011e052c0288265005226fc4eb872f0ede0ebc15e817b0e6909961da87d309d62dbc1a2414b8296023c13e89bf04c909f615b827c8297134c23982b70916023c1a98051057a006c0a5850707690d4e04784c9056e22c413ec5fb04f90d3e125891117e500b640c80ff011e00b41a788830f3a0ae449883ab11190d3e451802905ab120462b4265848a09943db427d84ca1e9a016c36d1032023c01682d511060dec15c8a951262223410483a9024607ec1ca827c85ab01fc40c40038006286a15ec35b0fa50a2e17d860284cb1e443df4213869e25f2047c37d103207e410c81ed0bae023c556412d86fa2064109828b057a084c096837d10320d4c1be8819056e11cc12f88f1155a265c0df81af0ffe086c1db81630e56172c3fe826512b10af61ed837d103226441098806851726443fc421386fa206416a821305160af216ac37d103204b415e828b06e211cc15b837d1032056c4cb83c5118d0af6096837d10320b5402783db07b20af41ef83cc857b0af415b848511e226444a681bf0fb2225c3f481fb052a1eca1efc21b11e22ab44c881bf035e1f640b183770b8a27fc3d943db86fa20640968473056e0dc41da89bf0902253415b87b912b20eac46c437186e2172c48481f914510b560fc82d487b3264445043cd9322233a1b8c21b18650d4e04e8802825b04b4445421393220274460412d86fa206404e88c303f22ab40d781450b8218340ad837107ee04b20bcc1f9072609542e085dd174a05140bc8177042509562fa860d06a5084e0f681ef042609521a9c37106de0b0c160843108220f641a983fe85ab0b5455643c5881204b2025caf3009504b612f88f1025a2ab204ec09d146d0f0e02e8c5a876b265c45343a78606000c3b085f7074b0ebc51c8bc886fb0df43fd439d87961844473838508b6257c529437f89020f9a152c1f905490df602981f901cd0dee44187d106ee1e721bcc47f16bd0dde15c8a7886d70bec01d4367857224c21b1c05315710d6e15c87d912621f721abc05103fa039a1aacb4504450a2e1dc82191275076e10c828a815f02bc024406f80de076a1a7c5ff0f7d0d2610d82a4848b05b42ee81fb048a24320edc1db03510a7e028829e85230864148434780a60cc21a2c7ab02f605760ae88ba8147014c051433182da15c2168c17b05a229ba197c21f048d099623489330c35095613282548657079c0fc8bb103d1053e0f188ed029d0c8e1dc8514848b26ac122431f843a02da18bc02b034a27a44f0835d0b110c4e10e84d8808b00ac3b68044861708740ea42ff926607a217cc16d17a5019e0d78066859f07e40cac1e903fe24242e18a3c831f06540c7408589960212144c3cb099e0b3c005828885ef0d342f284e685df005c02e82b714d10ba62ed85c303fd0b9e10c810a85cb133c22b8453081e0f0a030c0a50796133c308838507320b9452d4045814a0f2c267813b05ee2e2c17c802114060114480806085cb10fc01042d788b2103a16ac1af048904be1e584cf0c221634097838485a305b42e6412f93a6296c012812e859f0f2c3038610800300042c842cd80021c82165c001178d0b1e0008750858b00042ac42b58002171a159c00116c90ac600088ea82d700040b542af800218ca152c0011375041e00081068543000454841098002042214fc0011879039e00080e6852300045d9428b8002254a136c0010c850416000810484d700042d5424780022d02085c0010215091600088fc848700041d2423f8002298211dc0010c9d08e600089bc846b00042b4422380021592103c00112050816000893883ff000431641e9800224520f3c001095d0796000846083c7000431240038002000a033c00100cd0766000856c83af00042e741d58002242a0e5c0011245070e0008c18837b0e8430c83d705a610ec3b341a596da10d428c8a0683470e842f8862f0502277a0d0c017004a29ac18785e105e9)) (q (ReplayFast.packedGroup 6 0x134427580131032014c09580570f2e0e5c2634057804a00544a5875f0492182c28f81970099010e14a83af054a024a020c01309a221b423c8ba680271fec41f80430026015c0168021008226fc61c87b8808300b401088dd119e05f402040578026015c021802d00420186062817880af010c0168013004200b41a388190182015c23b80a5074217c414083c10191015e02b802d11a2247446d4043808620fa02cc21d008b155c25882c68087010c0098045004221c403680130042237424480a511b2233c25882e9016a1ee2022c01310da011446a40438086027402c810710e5016604e80c1002600ac397811902be013c3f040439032014c0af4041838212c402c40138ff6010c00982691086087402088290146206404e8060808309a4421821d000e010442284b1021209b407b8819075e05d43ca8a8f0996021c17d884102d620f2020c00709a202743ca828b1031004e0208043000e04b40ad80d9002602640694041808609a40208871043a0414439809d1032014c04240418086010406d411989620c2c07b81ff049605d45a940db8912318c00282ce808309a400384d10f2a0ebc0208093813a2062020c489000a014c09582430242091c11a85f7066e0d0419d820f043a08542c78955159e26940b9888f01b60bec0ba8041037e0b0415f82cb0f72024c20b83dd015a08b2084c05304a60ac2059c90903d101de258832a80ab00ac24482ce808701dc02180550182206405987eb10021f9c10c8104816702cc0298235040a23b4484810904a62d82084cc6910e50156021805502121f343f381db1051042602a804300ee0ae406c87eb10020864258814114d21de206cc0bf096207fc01b8579009e31a43e740bf90e6076c3f04055808601dc02a87e7016720a4030c0991089015e10f82ae80ab015c021807700c21fac4008219096202dc0ea803701b2094c128805502ee08c2030c077008602cc05f8c630796133c1c2838b04fa00940ff857918d201843cb8c0710d502fe05f8819146200940698107013221c2083c21d020b12c40ce40d390e61eec10c8c63028102fe0298377017e094c158810510e102fe43982d10f7502ce44888530fda026610c82ae808701dc1b6804301321f343f38845009e04dc404811b04a604ac0eb4099808601dc09b80c110320d8c04c805d09120ae421c4099805612240b6815f11ba094c0fc81ea80f312c4129830a808704dc02e802b1462206424480770572010c3f3884500a6094c0b685dd08de28cc2678842808701740158489057202fc5478b0d17160cdc5a68043100211bc0fc84cf01321ffa021c05303b205b40df85c10a360cb40ba804314e601e203bc4d100ee042402e8ba680ef01dc09b809d10320d8c059816d0b9a041c096886c810b034c059407780ee0214084c3c301822064059805301a705b42e680d3020f31a441440d3805a057c43840b38fd600b43f3408580ee017424483e680ef04dc0598085090a0f2c308874d07ee2064084810700a604ac1258119040e25240d6812f037e1c7403b4085826e02cc04e808481671fac09687e6810b206409b80b3044e1344029812b0486047410385f7075e25244fb838507ee10041c58109020e092c08c81bb035a06d41bb81bf039e024c151828d0152066c2a980770736021419280eb01a60b0c1fa411d848e047410e8870826f0ae409b4121848e25c40ec411d805a0cbc42140b395961d644fb4061804212140904021899e121415c876d004204740304021890a0f2c059876d099e03043088385080e0e640a580210612298c2b08bab0546149215ec0d9144602da15ac2bd0569039610d80e4857b1fa413c42b5804a062c23e848914be290c0b842b384a6072a144c2b518d1063e00e847b099628241d0818f018a09ec5ba832707021884064423f803206e407240e7847e0a2407342ab88f2007450483a1031e0b645ba836105d601f2144c1f313f106962a2838907ee12aa0c7c0c5014905e60c781a5051223fc1ae8178825f13dc196836106b20bc2030c061025d0a9610e8246852b00ac2448b0d17160d344af83ad117d02ee26780ba8277122426782b9005602ee3f7846e816b00ac24482b9027629ac0d08017061e0f1c02e8acf16fa26241a680b501750a4e3e0813d02ea0daa132c019146108f601580fd04d200ac1328481031a05bc14984750a62089411e84a6851f0ae432d428b875e091a07ac05d01e906f623b81bc8513116c18d428187420a02022c4890089069624081a484f710ac13d408b88ce022a13ec4cf13b109962418592801300244d1424580ba2202016c13f005908b61168a86842701743a5408188e20202106c1e7069e059207fc24b01fe06a20c9c1f905f1063e3b68481018a06941e3818e818b11cc24086370189063e0c78005153e27820c7c30d08e627f450541798902069422289f3055614820afc21d054904862678178810f0304043864d0056120423284cb02be0c440c782bb0182004409083c7080e104a090c45d0242007a0bcc289073901b6015848900d9057e290898d0326269209ac0c10269052e22e80c108060e0c214828e826b100c1cf40c593ae27841d083c7018a0d32091c16d056501b64f489e1078e2d3419a834d06ba01b40d24121818211440908403051d02be016883e80bf002c003805e813f) (q (ReplayFast.packedGroup 6 0x7e4518021003e01c41b3848900261ff43f685b70fed01c600987790fda1fdc04787f8803f228c0fc80210056122417c802b0572014c57380111032007c556825f00e2043c2488114817f0734034c069107e262c0e480fe80d3234c03480d90026228c05f883f01ce23540fc861d060208cc46540e781b220fc02e8007111623541d0864903f20bec30e40db925e232a06cc0bf00d2072447880c280d302fc0e481030352262c12e88f115ee009c4bb806904c5034e1dc81e50c7617fc0694049913e231c0fc821d077e012453640d387162e6420640c9887a04ca062c139134d02fe05f81c9035206bc0e684b1107e284446e40bf865620fa05dc30513e102d63f988e4814b0c0418187b28147115422d83d114f5026e00b84d1074228242068319063a280c03e83c90a02025426f853c8133005c14c409788ee267c20d80f30aa1021e32483610e8d01b6129806c80ff08744e1406d877e0aa202fc05100b305fc1828b8d05be1cc431a84b90931012e10e8116809325cc0f6404388e6120415c823316920d9c18b403f805612240c94025804a008400a803f061e11ec16c8a59084a02d201fc02100260a3c0e8888a804300fc0ad8021002e0c3c01282b90022044420680a3084a0124199805f00dd00fe0108017061e009400982b9007e004402e840d01ea159c1c588710086244a01fc017004a004c15c80bb10d1008641f804b007e0094010828500b2021c16a88ce80b300b40be8059090a1f2a02cc8dd09620b12010c04b007e00844478c511112067c18a83af04322124490817506f22232010c1f9009600b4448815b09d6086c51480210bb217740cf863f0c1a0ebc27c83730a6614bc0e5403f804a004c15c8887107607444c487d700b2231c62888c1062a086401f8849072e05d41bc88c480b307e4009802d1192086c25880b68097026402c8025009601b403f8853105221c4043c48518ad01fe01282b9091201fc0528843129a0e4c428891e80ff009403f8489004a0ae444781f9129a318c0ca406d80da214c414839316f60cac258825480db13ac01282b90912021c03680a5107a0e4c63681e5092a21444ac884080db009403f888a8097026402c8819004a0174025809700da223c03f8842809713ac012805910320264025809788c6214c62b88288097009415c805d1312119423180970096318c0f2832b013620b205acb1f016901260248b7c817709042b340b58666028e22d836516f9024e5c081ac8097097c4788aad171e2bcc2a4804a80db16c4036407f8912315a036c02515ce064457984ad141a1e6a02cc07f002e26fc18780f10132004c15c80930146016447d805d081a03bc1c580b5005a02ec59e80930026026403f89bf01e2028c02c8017057223ec02e80ef061e10341c580b5005a237c03640b59086237c057884481470ae403f8017004a004c05a807f012602fc17780a301b220fa05fc07f0126005c1878099017e19241c580c5013201fc04980bf002e0c3c324838b0192034a06cc983163e005c1878649084a0094009833317460d9417985e3049a065c4c740d3802e0c3c324838b034211a44c1802503fe18ec31485df075e0fdc17983350892150c125825d039607bc42181f3162e0da2064c02d018b07fc314857907f6200449488dc817f0c3c012846314d60bd41d7844305ed02ee016838b0c520fec03688dc812701fc00b80130572024c47d805d0ace21b205ac24101dd024e03f809310d901fe445807f013102c61ca8bcf1381029642982791059028e0168c6280070e44001409b872631b204cc0131185016623d830f05b229642128025163e0ccc4ca834300b1024e00b830f00262a3c567844317460d32043c01303b9021625882b280db1c0c4684021911e214c44487031059004e00980290572008424280ba80c325b402e8b1e80b302c460140218042235202bcc63029d010600c8aba80430084020804598c60a42021c1f910510106010802d043602740fb8819107e06e414f87da8043004c2d8886c80271fec02080570042004c23d801d00862374258826b03fe21c42c284890f8204f4171817505f62bec3dc40438082015c009804308f60074631826a80870084030821d00b2010c439886f008a21aa021c0590026007415c802b18c60754021825312ba206202cc021031e004a02bc041002611ec26882ab013a0f9c58f8819174e1214029805701ce21c202bc3470f9e21bc166821d109d0106020809900b10106009804108ea08f402b8059043208fc05f405980ae004c020823d08ea21cc58f87cf009e048a02bc013008211d41bf404180ae318c144804080af015c46a84d100260ae424283c316620e7202bc04100ae24a44768c6303c5015e020809d068e2062020c04100ae21b409d888f002604ec46e84b1005607fc0f2824316b2206402782650fbd015e020886d00ae0a541e588d480af122400982b90c55010e08588da8083010402b804310d621bc02c8872808713ac00982b500da0ebc021406d805612242d48b0c808700ac00982a510320994631804280af010400984cb00ae21cc2ab84b1043a078c0f4830b04da02dc31f861504a60ebc0f984f51032143406081a509c9015e04d8012808708740f280370b46013c06e80e30edd01060208043008213ac4298227043a0274435886f0a1e) (ReplayFast.packedGroup 6 0xc0f1408d80060792045c00305fd020e1df821d0169019610e861e80bf000c148404f80062a5a024c00313a900de0c585e8805f000c01b402b86060c144074029963e01da010c01903722cec4d8863917f9000e041802918c621b400187fb1842009c0e4898b163e23c40d4824b0fb620640d780648007008401580030e7e228a015c08318c6014c027881918561f6a010c0210006228c041805f05f60c0c445802f14b223d402487da8043000c4518083005221b456c8c6300be05d40c4818d011a2cec3ed8021060a232a001c02910da020c631805f0572004c2d8802b0912230c3fd80610c561f6c469804f0156000c22f888b0b020a4a041c059005300a4631405f80be318a00ac18b08ce022c00a8157010608dc0e486da80cb046c028822303ae162c094806501520282034cad9010d017e02f806900cd021e0468b3480d3017c03480870f69023612c8738810f119c0458b1f010501a602f806915b230840e4898b0352024c3da8aff0f262c5a034c05f00cf0074436405f815e0162023c775008d00fe060803e80b7079430688670e4e087411d852d147e02dc286898110c9016641f802d805a21b40e6806680af194404d8098807b133c527402d827e01a44364029805a009641f801d807a007402c848101d611e415c895900ad007602c801d01de086c01e802516d20cc43ed87b51116016c465401d803a016401481b901c900a601e80eb003a017c2648059004a13ac23c80e501da06dc06b87db00a2013c40c87fb04be00a4046809701921d1c1d1405f80b2086c075847918c60af202cc8d5007a0ae42b780ea808b0a6450483a106ea030419480cf0c9100f607788a301d611e401e804500b21f6c02f801501e20344056808701d603b446a405f80be014440c809d0f6a3044461405f82da17342ee83b10f6a235418180b90ea60e4c461405981d6011401e84790fb6016400a80f1015a017c043c04f0ff5017e5c686010ff611b4465405980b2021c6224059814a01643a9881907260274461405980b2232c02f87b480b31f6402c876e810f1f6c465805b0f6900f644588a30fb6021c01e88c2810f00740758299010e03043008c4310310396075847901c9021e00e80eb08f2132c50483a1010e08a2056c0ad036627440aa403d803a03ac23c803c815b02b4049c1b7012502b6056815881e3065c10040eb91a603c407588c3072a228c01283870f6903c60758b63118503ae07580ef84320532075c8d301d6027440c83570fb503ae63182e681cf004c32482db132a0d843a3833317ce22fa06dca7d079e15f206cc125132a0b6a06bcb1b163a0b6a068c199020215da067c0bf0641027e26483a1141219244ca83610e8e0ccc26f841508ae138c1ea85170641025e2a18131022500f610c83b9013e00f404b40bf88a60f942078414817b007414c405b82fe016a05cc2bb01ad01ce10c807281630d8c40c409384e2024a056c1c50351028e5628524812f17342ee820a811b004c051408388fa0002040c055105501de05f800080d301a4000407180260742033c13f0001015606c800080930c94033403d8c1a0fca01dc3a1012d007e4be87bc8037122424388ae801b0efc4258a32800320fc3fd800d003e00045bc8053009e20643a0809d00ee1f82006c01f11862dec2ff80b080031fec038800d00aa007c01d833f0036056c26580c1096214540f481e703ca0ebc2ca8909122217fc1c285bb071607e45b08ba5028a07b40678283049e074c11780350f3a00040c2403b867e132c00d809d007a1eec26980b90076234201ec0c111220e9c3dd401b818217c41d0803f075e294428a87e1009e211a006c01f00e2003416e8c6301ce1ec4464833f03ca00dc2ff804f007a02342dd87d71182221c17d801b0102012201ec1e50bfe160c041403b809e060418280d10b7606bc2fc85fd17b206ac2bf89110b0e2424115824b007600f429a849b03e202b41f081f5036217542e9857b0bce085c288400d803e01c4006805481070604182803b010616ea006c2dd06961ed405e848313da2ab447881c7001a1d5c19f81f90d990346497897903020c140418998817b2ab40d7833f01b501c606880bd00aa1ff404e80711001034606880bd00aa02740fd8c630419034605e8055013a236c3db801f05ba0cfc258834b03c600dc477804f011a16ec3ee888d060a006c466820903f20bb45b980eb0e7902f600f80d10fee1ff43bc85f30fda0adc0fd80bd07721ffc41887f908e62d2440084b114ca059405b86230c762444141824f04220cf419c838d071e05140a181d30bd9034602a88d303f6007c06888c3003e039e19188d681a32ab40d781450b7a23bc46180b1867e3012047c04f0fb5023619f8c0a80e312c40e140558ff6007c61a8818803f20fc03b8055003e22f202dc3070b0617d401d805b16290086027802080ab007c6318054808709cc4d8403f80360a62010c0ab06a9007e41f801f1146001c00988271116004c461800f00ba2d24046848912b2004c2b3802111a62dc4465402183f21ee43db80b10f65007e41f88a30912004c010801f0086194401f87fd0fee1de45b887f8807f1ed42448651008607e40158013057200fc02780530022206400d8aad0fae1f743ec81af16f62f3c1ca876b086e165c306863d01a2136c1b7843101f5)))) (q (q (ReplayFast.packedGroup 6 0x21b2009c2190026058c0b0808d02ea06fc00083b90432018c00580070bfe168c1708c05100a037417d8337025202440708035014e01343bb401391da024a007c00106da002c00380fd00a90036059800180be003c016801310da0004006801b0016001c03b80fd0076233a00dc03f0016001c03b80fd00ba08741df801b03e607b403285dd01c60a8458f87708037002c1df821d000e01dc07e805d008a010400d823900da1f1200dc0510fb1003603b800d006200a403b801b043a025c05a809b0b4a07cc125825300fe01144c5877a8037006c04682a10ee5003603b801f03e6003200fc05d000e055c0ba801e801b038c02780970b32177c5e880ca8003003c016801310da01dc060805d000e00f4000815703e6009401f800d01c60c1404b808d014a16142cc85df0bfe084410a8afb007230c406581ef138e16ec0c183510832099c1de83b30bd900fe01880768057002c00383bf0c3a313403240258016001c03b80fd10460efc30e806505f603840718a890f050006005800700ee03f4060818b004a1e0c41180e3077e020c032802b03fa0004410402580ee062c0ba80c1001a007e0128afc801b1e1c1df800d0092007c3c2403d90da00a601d8076803f00043be401d80ba002c00389e6803701740144013803607cc0608013003a20fc01d8045117622f403c8812803b004c431401b8026218c41f8031007603040098097011a02942cc85df043a07bc3d7881501c605b407c80ca801f006c10c803d001e20fa00dc00f01560202007c00f003a21d2007c0550036007c0ad800e8037015401d803f115e02b400d824b03122cd200dc05500ba002c003815502ae07cc02980b50035011e02e8007008d007e02a801f0077002c003805d15b200ec0ac8b0915b2121c110401f807e22b402a8031118e007c1df8049016e1e7a00fc03f00aa002c00380fd11262384455803101720efc024801e807f00fc0388894807f015406187c1031200fa02bc1fd0425003e02e800b000e21d4007805702b2055c0c3803b890e00ea02bc4870016030c5ad8bd900a7051c0b8816902dd003e43a803110ea003c005800700ba015c0298157046e2b6c1124053841e0b741e9818901d2089414b88c70f620efc071864b0e8a155c029405785ba0f4c03080e900ad018616e83d300ba001c0ab890500af231c10e83bf0e86038c3d8400f80ba2c7c061805d001e002c0038045169201a412f8b5b054626e423480d90ac628aa029c00b000e21ec07e88e2808f033406d8508808b0174003815902ae077c0c48086806301740188014807f2c8c0db825a807b07e4052403b836e0882018c18b151900962c08092802f02640a9400d877e0a6a000c0170a4e132c23b83a1001a00041eb85f1082a27ec060802d107e09ec01885b309c6128c54640018076003400080170a4e132c23b83a1004a00f4228845508761864016883f04f60ccc06f8a8c804b005c29383e5004a06f201ec00100260f5201dc00d0742190402c400d8002005c1d08013004a00c44ee803b074200c44ee8025003a20fc00080170a4e06f440c82fb04a600340bd8072801b094c00687b88077007441f803b02f61dfc04287ae807700740ae883e8063009400080170a4e132c23b83a1034606f40038a09006210543028ac104ea06aa018c0170a4e0004265847707420c9c1408b0a804b000426584770742004c0608135053218bc1c2843b07aa116c1f285ae80030e8423b8001018202f441f84cb070a0ebc09a803f00622dfc27482031712049c137802480630e8400b85270002030405e883f09960e141d7803d007e26bc2a6827504fe009608781a7025206fc329802c8003005c29383a105ca000406a841b079200ec01840018742005c29382e5037a11dc2658025079202540188b7f09c613a427e84ff008a2bb4000896300ce20fc1018b89005a09bc0d381bf008e004c62888a0808f132c23b83a1045218042bc8a851195000600980170a4e06f41728025079201141b083210592132c1d08477012a00c42748b7f0c6e000413b80670405011600b852708ee0e8400982fd05ae1d3a018c0170a4e06f4018808905f900c6576842b07e1009600b8527037a11dc1d084cb0c6e004c2f8841513f6001c553862101920d840228907000200942a8827515c500965bf84e9021a01bc58f8b8900f5005e0128017017a01da00bc025002e132c1d086370026001c2068a09008e01dc1b0847714fe26e419080311506121c56087f509c5011e1d0840d0182005c22b80be804b00944364017804a11dc31b8053002e282402b886d00030004541818b1372011a02bc3a108ee005c3248319063a01f431b801300ae0f5405d84470886189a029c0610ff60e84528881900a600ba030c637056e01ac030805880d70e8452884cb08ee18dc009809f000e18bc1c28075080a01ac4c98879180501ae23b8013013e001c1d082d300ea01ac31b862f053a29442028c02804b00740578025019e0e843dd89dd18a22342067cc390049032606085b3048902ee00b84770742039a05cc8ef012502660f9805b813207ba001c00300b502de00180ba816b000c18f40b38006034a056c003061502ae001832a8153000c29640a5800602da050c0030c75027600181e88137000c0ea4099800602ca04bc00303fd022e04589ee8127) (ReplayFast.packedGroup 4 0x6a001c05f001a003c000836d00ba002c003800310c2015409f8013116e00a41fc83bb043a009454c88b3003e2042014c00d001e000c000836d00be00b4430402586260002009c00106da003c02f800d0006218402a813f00ba002c00380131166009418983f8804b0034001800f002622cc000836d00be218402a8063110a01742668487003a0a1c0ba81890f52028c023820f00ad004e000836d001e017c006800310c2015400380288007017c006800106da017401284eb0152004c015805510fe1324001402b80020094054800d1172004c02f800d000e218c014c9b900d1004e009800d11790096012805f00020db402a886c804b017c00680250076218a012c00d1175004e009800106da0154006803100761eac02588ba8027003402f8862801b0094436800d0025009600680010772003c0318025005200ac0198035187e226201ac001077202da015c00100c6022c3d1402980020db402a806300ba00a2012c00106da0154031805d004a00a614380370316121c0f9802b111d009600083b9011a02842ff85a300c600a401289c70f4a087405a80c701b9009600083b9011a18341b9809d1212168c00780631136009410e8c5c805b00ec02a4025801e0004031880f00020db402a8007003f26e400dc25b04ae2cd2007c05f001e)) (q (ReplayFast.packedGroup 3 0x2c4c130898b01610036002886d00d20a8c0c48007151a00540588027183a072413181e108aa0d7c062400790da0a9c0028ad91842119c01080b0800b21b456c8007183a00340028023002226c408f8013055a05440f981ab002f092c02d4013838e2132008c86d000e3074008400d90da001c006846317b206ac0c4824b002d0036436800700260a9c599820f001a06aa009c86d17b2001e43680130392040c0008149000d004e0dc8011811e1fea000c00112ed003e0008010801b092c04d400b804e30740a481b71769001e4c586db0496083c04d4003966a01da000c05f10da000c000836d00aa1224061801d0312) (q (ReplayFast.packedGroup 1 0x6e400c80430c1100064368001037200645468041001207cc0078167002e1eb2000c86d0022001456c80b10206002c0004011801a001443682a3054e) (ReplayFast.packedGroup 0 0xbe00bc02c886d15b2001400680011842119c00380030162))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19015 : (runProg 6 (evenMask 217) (s19015,get4 s19015 0) p19015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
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
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h11 h25 h37 h50 h51 h54 h55 h57 h69 h74 h75 h85 h89 h101 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6609 u37 37) u54 54) u101 101) u118 118)
  have u80 := (R (R (R (R Z6610 u37 37) u54 54) u101 101) u118 118)
  have u64 := (R (R (R (R Z6611 u37 37) u54 54) u101 101) u118 118)
  have u128 := (R (R (R (R Z6612 u37 37) u54 54) u101 101) u118 118)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s19015 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z7151 u37 37) u101 101),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1348,Z2327,Z3651⟩,⟨⟨Z302,(R (R Z7625 u54 54) u118 118),Z302,Z302⟩,(R u96 Z1561 96),(R u113 Z2604 113),Z4107⟩,⟨Z634,Z1821,Z3042,Z4663⟩,⟨Z1005,Z2130,Z3352,(R (R Z6785 u37 37) u101 101)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7476,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1395,(R u112 Z2377 112),Z3764⟩,⟨⟨(R Z347 u69 69),(R (R Z7770 u37 37) u101 101),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u96 Z1643 96),Z2673,Z4207⟩,⟨Z706,Z1869,(R Z3101 u128 128),Z4890⟩,⟨Z1040,Z2170,Z3427,Z6842⟩⟩,⟨⟨⟨Z183,(R (R Z7543 u37 37) u101 101),Z183,Z183⟩,(R u96 Z1451 96),(R u112 Z2431 112),Z3854⟩,⟨⟨(R u65 Z450 65),(R (R Z7797 u37 37) u101 101),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1736 u2 2) u50 50),(R (R (R Z2888 u118 118) u119 119) u128 128),Z4347⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u55 Z1997 55),(R Z3156 u117 117),Z4985⟩,⟨(R u55 Z1167 55),Z2217,Z3495,Z6871⟩⟩,⟨⟨⟨Z263,Z7599,Z263,Z263⟩,(R Z1515 u89 89),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z4023⟩,⟨⟨Z565,Z7821,Z565,Z565⟩,(R (R Z1789 u3 3) u51 51),Z2989,Z4507⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 Z2067 112),(R (R Z3261 u119 119) u128 128),Z5271⟩,⟨(R u96 Z1241 96),(R u48 Z2261 48),Z3589,(R (R Z7015 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7406 u54 54) u118 118),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1357 u74 74) u89 89),Z2340,Z3699⟩,⟨⟨Z310,(R (R Z7742 u37 37) u101 101),Z310,Z310⟩,(R u32 Z1582 32),(R u113 Z2617 113),Z4123⟩,⟨(R Z644 u9 9),Z1845,Z3049,Z4683⟩,⟨Z1017,Z2135,Z3363,Z6793⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7493 u37 37) u101 101),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1412 u75 75) u89 89),(R u112 Z2387 112),Z3771⟩,⟨⟨Z353,(R (R Z7775 u37 37) u101 101),Z353,Z353⟩,(R u96 Z1649 96),Z2677,Z4235⟩,⟨Z724,Z1963,Z3108,Z4921⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z2186 u74 74),Z3445,Z6850⟩⟩,⟨⟨⟨Z189,Z7554,Z189,Z189⟩,(R u96 Z1458 96),(R u112 Z2435 112),Z3860⟩,⟨⟨(R u10 Z478 10),(R (R Z7802 u37 37) u101 101),(R u10 Z478 10),(R u10 Z478 10)⟩,Z1751,(R u113 Z2924 113),Z4411⟩,⟨Z921,(R Z2025 u101 101),Z3191,Z5067⟩,⟨(R u85 Z1186 85),Z2227,Z3501,(R (R Z6893 u37 37) u101 101)⟩⟩,⟨⟨⟨Z285,(R (R Z7605 u37 37) u101 101),Z285,Z285⟩,(R u32 Z1531 32),(R u113 Z2512 113),Z4043⟩,⟨⟨(R (R (R Z612 u74 74) u75 75) u80 80),(R (R Z7834 u54 54) u118 118),(R (R (R Z612 u74 74) u75 75) u80 80),(R (R (R Z612 u74 74) u75 75) u80 80)⟩,Z1798,Z2997,Z4547⟩,⟨Z979,(R u112 Z2074 112),Z3319,Z5628⟩,⟨(R u96 Z1247 96),(R u112 Z2275 112),Z3616,(R (R Z7090 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z7455,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u25 (R u11 Z1363 11) 25),(R u48 Z2350 48),Z3733⟩,⟨⟨Z320,(R (R Z7747 u37 37) u101 101),Z320,Z320⟩,(R u96 Z1602 96),Z2647,Z4171⟩,⟨(R Z666 u69 69),Z1850,(R Z3075 u64 64),Z4719⟩,⟨Z1023,Z2144,Z3385,Z6803⟩⟩,⟨⟨⟨Z159,(R (R Z7526 u54 54) u118 118),Z159,Z159⟩,(R u32 Z1424 32),(R u48 Z2402 48),Z3794⟩,⟨⟨Z386,(R (R Z7782 u54 54) u118 118),Z386,Z386⟩,(R u49 (R u1 Z1669 1) 49),(R u55 (R u49 Z2692 49) 55),Z4259⟩,⟨(R Z748 u16 16),(R (R Z1973 u101 101) u118 118),Z3120,Z4938⟩,⟨(R (R Z1119 u21 21) u54 54),(R u11 Z2193 11),Z3458,(R (R Z6856 u37 37) u101 101)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z7560 u54 54) u118 118),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u25 Z1479 25),(R u112 Z2472 112),Z3868⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),(R (R Z7807 u37 37) u101 101),(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,Z1756,(R u113 Z2936 113),Z4455⟩,⟨(R Z930 u81 81),(R u48 Z2039 48),(R (R Z3208 u118 118) u128 128),Z5202⟩,⟨(R u32 Z1206 32),(R Z2238 u75 75),Z3510,(R (R Z6993 u37 37) u101 101)⟩⟩,⟨⟨⟨Z290,(R (R Z7610 u37 37) u101 101),Z290,Z290⟩,(R u96 Z1547 96),(R u113 Z2550 113),Z4067⟩,⟨Z618,Z1812,Z3018,Z4579⟩,⟨(R Z986 u81 81),(R (R Z2108 u9 9) u57 57),Z3324,Z6725⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R u112 Z2285 112),Z3632,(R (R Z7137 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z7463 u37 37) u54 54) u101 101) u118 118),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u25 (R u11 Z1374 11) 25),(R u48 Z2361 48),Z3758⟩,⟨⟨Z335,Z7756,Z335,Z335⟩,(R u96 Z1606 96),(R (R Z2651 u50 50) u51 51),Z4187⟩,⟨Z671,Z1857,Z3086,Z4737⟩,⟨Z1031,Z2164,Z3420,Z6811⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z7537,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,(R u96 Z1444 96),(R u48 Z2411 48),Z3823⟩,⟨⟨(R Z401 u80 80),(R (R Z7788 u54 54) u118 118),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u113 (R u65 Z1701 65) 113),(R u55 Z2797 55),Z4299⟩,⟨(R (R Z773 u75 75) u80 80),(R u55 Z1983 55),Z3141,Z4971⟩,⟨(R u85 Z1127 85),(R u11 Z2204 11),Z3467,(R (R Z6861 u37 37) u101 101)⟩⟩,⟨⟨⟨Z249,Z7594,Z249,Z249⟩,(R u85 Z1501 85),(R u112 Z2478 112),Z3881⟩,⟨⟨(R u11 Z531 11),(R (R Z7815 u37 37) u101 101),(R u11 Z531 11),(R u11 Z531 11)⟩,Z1762,(R (R Z2970 u50 50) u57 57),Z4491⟩,⟨(R Z934 u81 81),(R u112 Z2058 112),(R Z3234 u64 64),Z5241⟩,⟨(R u96 Z1232 96),(R u48 Z2247 48),Z3555,(R (R Z7010 u37 37) u101 101)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z7616,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1557 96),(R u113 Z2557 113),Z4087⟩,⟨Z626,Z1817,(R (R Z3025 u51 51) u57 57),Z4635⟩,⟨Z991,Z2113,Z3328,(R (R Z6740 u37 37) u101 101)⟩,⟨(R u25 (R u10 Z1315 10) 25),Z2307,Z3642,(R (R Z7146 u37 37) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R Z7153 u54 54) u118 118),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,(R (R Z1354 u74 74) u89 89),Z2328,Z3672⟩,⟨⟨Z304,(R (R Z7733 u37 37) u101 101),Z304,Z304⟩,(R u32 Z1573 32),(R u113 Z2605 113),Z4111⟩,⟨Z638,Z1822,Z3044,Z4671⟩,⟨Z1008,Z2131,Z3357,Z6787⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7477,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1404,(R u112 Z2378 112),Z3765⟩,⟨⟨(R Z348 u69 69),(R (R (R (R Z7771 u37 37) u54 54) u101 101) u118 118),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u96 Z1644 96),Z2674,Z4215⟩,⟨(R (R Z718 u74 74) u80 80),Z1870,(R Z3103 u128 128),Z4904⟩,⟨Z1041,Z2176,Z3428,Z6845⟩⟩,⟨⟨⟨Z186,(R (R Z7544 u37 37) u101 101),Z186,Z186⟩,(R u96 Z1452 96),(R u112 Z2432 112),Z3855⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R (R Z7798 u37 37) u54 54) u101 101) u118 118),(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,(R (R Z1737 u2 2) u50 50),(R (R (R Z2890 u118 118) u119 119) u128 128),Z4375⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z2010,(R Z3157 u117 117),Z4996⟩,⟨(R u85 Z1175 85),Z2218,Z3496,Z6872⟩⟩,⟨⟨⟨Z267,(R (R Z7600 u54 54) u118 118),Z267,Z267⟩,(R u32 Z1520 32),(R u113 Z2506 113),Z4027⟩,⟨⟨(R u11 (R u10 Z567 10) 11),Z7822,(R u11 (R u10 Z567 10) 11),(R u11 (R u10 Z567 10) 11)⟩,(R (R Z1791 u3 3) u51 51),Z2993,Z4511⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 Z2070 112),(R (R Z3262 u119 119) u128 128),Z5330⟩,⟨(R u96 Z1242 96),(R u112 Z2269 112),Z3613,(R (R Z7017 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7415 u37 37) u101 101),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1358 u74 74) u89 89),(R Z2342 u101 101),Z3703⟩,⟨⟨Z314,(R (R (R (R Z7743 u37 37) u54 54) u101 101) u118 118),Z314,Z314⟩,(R u96 Z1599 96),Z2628,Z4139⟩,⟨Z650,Z1846,Z3051,Z4691⟩,⟨Z1018,Z2136,Z3372,Z6796⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7494,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1413,(R u112 Z2388 112),Z3773⟩,⟨⟨Z354,Z7776,Z354,Z354⟩,(R u96 Z1652 96),Z2678,Z4239⟩,⟨(R u11 Z735 11),Z1968,Z3114,Z4923⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z2187 u74 74),Z3446,(R (R Z6851 u54 54) u118 118)⟩⟩,⟨⟨⟨Z190,Z7555,Z190,Z190⟩,Z1466,(R u112 Z2436 112),Z3861⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),(R (R (R (R Z7803 u37 37) u54 54) u101 101) u118 118),(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,Z1752,(R u113 Z2927 113),Z4423⟩,⟨Z922,(R (R Z2026 u101 101) u119 119),(R (R Z3205 u118 118) u128 128),Z5120⟩,⟨(R u85 Z1188 85),Z2229,Z3503,Z6895⟩⟩,⟨⟨⟨Z286,(R (R Z7606 u37 37) u101 101),Z286,Z286⟩,(R u32 Z1533 32),(R u113 Z2513 113),Z4047⟩,⟨⟨(R (R (R Z613 u74 74) u75 75) u80 80),Z7840,(R (R (R Z613 u74 74) u75 75) u80 80),(R (R (R Z613 u74 74) u75 75) u80 80)⟩,Z1799,Z2999,Z4563⟩,⟨Z980,(R u112 Z2076 112),Z3320,Z5629⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u112 Z2279 112),Z3618,(R (R Z7099 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z7456 u54 54) u118 118),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u25 Z1371 25),(R u48 Z2351 48),Z3735⟩,⟨⟨(R Z321 u3 3),Z7748,(R Z321 u3 3),(R Z321 u3 3)⟩,(R u96 Z1603 96),Z2648,Z4175⟩,⟨(R Z668 u69 69),Z1852,(R Z3077 u64 64),Z4723⟩,⟨Z1024,(R u10 Z2145 10),Z3412,Z6804⟩⟩,⟨⟨⟨Z160,(R (R Z7531 u37 37) u101 101),Z160,Z160⟩,(R u32 Z1426 32),(R u48 Z2404 48),Z3799⟩,⟨⟨Z392,Z7784,Z392,Z392⟩,(R u49 (R u1 Z1675 1) 49),(R u55 Z2789 55),Z4275⟩,⟨Z765,(R (R Z1974 u101 101) u118 118),Z3121,Z4940⟩,⟨(R u85 Z1122 85),(R u11 Z2198 11),Z3460,(R (R Z6857 u37 37) u101 101)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z7589 u37 37) u101 101),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u25 Z1485 25),(R u112 Z2473 112),Z3870⟩,⟨⟨(R u11 Z518 11),(R (R (R (R Z7809 u37 37) u54 54) u101 101) u118 118),(R u11 Z518 11),(R u11 Z518 11)⟩,Z1759,Z2946,Z4459⟩,⟨(R Z931 u81 81),(R u48 Z2041 48),(R (R Z3210 u118 118) u128 128),Z5235⟩,⟨(R u32 Z1212 32),(R Z2239 u75 75),Z3528,(R (R Z7001 u37 37) u101 101)⟩⟩,⟨⟨⟨Z293,(R (R Z7611 u37 37) u101 101),Z293,Z293⟩,(R u96 Z1548 96),(R u113 Z2551 113),Z4071⟩,⟨Z620,Z1813,(R (R Z3020 u51 51) u57 57),Z4583⟩,⟨(R Z988 u81 81),(R (R Z2109 u9 9) u57 57),Z3325,Z6729⟩,⟨Z1307,(R u112 Z2286 112),Z3633,(R (R Z7140 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R Z7465 u37 37) u101 101),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u25 Z1375 25),(R u48 Z2363 48),Z3759⟩,⟨⟨Z336,Z7757,Z336,Z336⟩,(R u96 Z1607 96),(R (R Z2652 u50 50) u51 51),Z4191⟩,⟨(R u10 Z676 10),Z1858,Z3092,Z4743⟩,⟨Z1036,Z2165,Z3422,Z6815⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R Z7539 u37 37) u101 101),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u96 Z1445 96),(R u112 Z2428 112),Z3842⟩,⟨⟨(R Z403 u80 80),(R (R Z7789 u54 54) u118 118),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u113 (R u65 Z1705 65) 113),(R u55 Z2807 55),Z4303⟩,⟨(R Z774 u80 80),(R u55 Z1987 55),Z3147,Z4979⟩,⟨(R u85 Z1129 85),(R u11 Z2205 11),Z3488,(R (R Z6862 u37 37) u101 101)⟩⟩,⟨⟨⟨Z251,Z7595,Z251,Z251⟩,(R u85 Z1506 85),(R u112 Z2481 112),Z3885⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),(R (R Z7816 u37 37) u101 101),(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,Z1763,(R (R Z2971 u50 50) u57 57),Z4492⟩,⟨Z936,(R u112 Z2061 112),Z3250,Z5242⟩,⟨(R u96 Z1235 96),(R u48 Z2248 48),Z3559,(R (R (R (R Z7011 u37 37) u54 54) u101 101) u118 118)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z7617,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u96 Z1558 96),(R u113 Z2558 113),Z4091⟩,⟨Z628,Z1818,Z3031,Z4639⟩,⟨Z992,Z2116,Z3333,Z6747⟩,⟨(R u25 Z1316 25),Z2314,Z3644,(R (R (R (R Z7147 u37 37) u54 54) u101 101) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z7155,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1355 u89 89),Z2333,Z3679⟩,⟨⟨Z308,Z7735,Z308,Z308⟩,(R u32 Z1575 32),(R u113 Z2615 113),Z4115⟩,⟨(R Z639 u9 9),Z1828,Z3046,Z4675⟩,⟨Z1014,Z2133,Z3359,Z6790⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7480 u54 54) u118 118),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1409 u75 75) u89 89),(R u112 Z2385 112),Z3767⟩,⟨⟨(R Z349 u69 69),(R (R Z7773 u37 37) u101 101),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1645 96),Z2675,Z4227⟩,⟨(R (R Z720 u74 74) u80 80),Z1924,(R Z3104 u128 128),Z4909⟩,⟨(R u85 Z1070 85),Z2179,Z3430,Z6846⟩⟩,⟨⟨⟨Z187,(R (R Z7545 u37 37) u101 101),Z187,Z187⟩,(R u96 Z1456 96),(R u112 Z2433 112),Z3856⟩,⟨⟨(R u10 Z472 10),(R (R Z7800 u37 37) u101 101),(R u10 Z472 10),(R u10 Z472 10)⟩,Z1749,(R (R Z2892 u118 118) u128 128),Z4399⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z2021,Z3158,Z5046⟩,⟨(R u85 Z1177 85),Z2223,Z3498,Z6873⟩⟩,⟨⟨⟨(R Z268 u2 2),Z7602,(R Z268 u2 2),(R Z268 u2 2)⟩,(R u32 Z1521 32),(R u113 Z2508 113),Z4035⟩,⟨⟨(R u11 (R u10 Z568 10) 11),(R (R Z7824 u54 54) u118 118),(R u11 (R u10 Z568 10) 11),(R u11 (R u10 Z568 10) 11)⟩,Z1796,Z2994,Z4527⟩,⟨Z967,(R u112 Z2071 112),Z3317,Z5357⟩,⟨(R u96 Z1244 96),(R u112 Z2273 112),Z3614,(R (R Z7074 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7445 u37 37) u101 101),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1359 u74 74),(R Z2343 u101 101),Z3704⟩,⟨⟨Z315,(R (R Z7745 u37 37) u101 101),Z315,Z315⟩,(R u96 Z1600 96),Z2645,Z4151⟩,⟨Z651,Z1847,Z3052,Z4711⟩,⟨Z1019,Z2139,Z3375,Z6797⟩⟩,⟨⟨⟨Z141,(R (R Z7523 u37 37) u101 101),Z141,Z141⟩,(R u32 Z1414 32),(R u112 Z2389 112),Z3774⟩,⟨⟨Z359,(R (R Z7777 u54 54) u118 118),Z359,Z359⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2679,Z4243⟩,⟨(R u11 Z737 11),(R (R Z1971 u101 101) u118 118),Z3115,Z4924⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z2188 u74 74),Z3451,Z6853⟩⟩,⟨⟨⟨Z191,(R (R Z7558 u54 54) u118 118),Z191,Z191⟩,(R u25 Z1472 25),(R u112 Z2437 112),Z3864⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),(R (R Z7805 u37 37) u101 101),(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,Z1753,(R u113 Z2930 113),Z4440⟩,⟨Z924,(R (R Z2027 u101 101) u119 119),(R (R Z3206 u118 118) u128 128),Z5132⟩,⟨Z1191,Z2232,Z3505,(R (R Z6951 u37 37) u101 101)⟩⟩,⟨⟨⟨Z288,(R (R (R (R Z7607 u37 37) u54 54) u101 101) u118 118),Z288,Z288⟩,(R u32 Z1535 32),(R u113 Z2518 113),Z4055⟩,⟨(R (R (R Z614 u74 74) u75 75) u80 80),Z1800,Z3005,Z4567⟩,⟨(R Z983 u81 81),Z2083,Z3321,Z5666⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R u112 Z2280 112),Z3619,(R (R Z7129 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z7459,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u25 (R u11 Z1372 11) 25),(R u48 Z2352 48),Z3739⟩,⟨⟨(R Z322 u3 3),(R (R Z7749 u54 54) u118 118),(R Z322 u3 3),(R Z322 u3 3)⟩,(R u96 Z1604 96),(R (R Z2649 u50 50) u51 51),Z4179⟩,⟨(R Z669 u69 69),Z1854,(R Z3078 u64 64),Z4727⟩,⟨Z1025,(R u10 Z2146 10),Z3417,Z6808⟩⟩,⟨⟨⟨Z161,Z7533,Z161,Z161⟩,(R u32 Z1432 32),(R u48 Z2405 48),Z3800⟩,⟨⟨Z398,Z7785,Z398,Z398⟩,(R u49 (R u1 Z1679 1) 49),(R u55 Z2795 55),Z4283⟩,⟨(R (R Z771 u75 75) u80 80),(R (R Z1975 u101 101) u118 118),(R Z3126 u57 57),Z4946⟩,⟨(R u85 Z1124 85),(R u11 Z2202 11),Z3462,(R (R (R (R Z6858 u37 37) u54 54) u101 101) u118 118)⟩⟩,⟨⟨⟨(R (R Z218 u21 21) u37 37),Z7590,(R (R Z218 u21 21) u37 37),(R (R Z218 u21 21) u37 37)⟩,(R Z1490 u21 21),(R u112 Z2474 112),Z3875⟩,⟨⟨(R u11 Z519 11),(R (R (R (R Z7810 u37 37) u54 54) u101 101) u118 118),(R u11 Z519 11),(R u11 Z519 11)⟩,Z1760,Z2958,Z4467⟩,⟨(R Z932 u81 81),(R u48 Z2047 48),Z3211,Z5239⟩,⟨(R u32 Z1219 32),(R Z2240 u75 75),Z3530,Z7006⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z7613 u54 54) u118 118),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u96 Z1549 96),(R u113 Z2552 113),Z4075⟩,⟨Z621,Z1814,(R (R Z3021 u51 51) u57 57),Z4587⟩,⟨Z989,Z2110,Z3326,Z6734⟩,⟨(R u25 Z1312 25),(R u112 Z2287 112),Z3639,Z7142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R (R Z7466 u37 37) u101 101),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u25 (R u11 Z1376 11) 25),(R u112 Z2375 112),Z3760⟩,⟨⟨Z343,(R (R Z7760 u54 54) u118 118),Z343,Z343⟩,(R u96 Z1608 96),Z2661,Z4199⟩,⟨(R Z695 u16 16),Z1859,(R Z3099 u128 128),Z4785⟩,⟨Z1038,Z2167,Z3424,(R (R Z6840 u37 37) u101 101)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R Z7540 u37 37) u101 101),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u96 Z1446 96),(R u112 Z2429 112),Z3849⟩,⟨⟨(R Z404 u80 80),(R (R Z7790 u54 54) u118 118),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1712,(R u55 (R Z2813 u51 51) 55),Z4307⟩,⟨(R (R Z775 u75 75) u80 80),(R u55 Z1994 55),(R Z3152 u117 117),Z4983⟩,⟨(R Z1147 u118 118),(R u11 Z2207 11),Z3489,Z6863⟩⟩,⟨⟨⟨Z256,(R (R Z7597 u37 37) u101 101),Z256,Z256⟩,(R u85 Z1507 85),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3975⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),(R (R Z7817 u37 37) u101 101),(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,Z1765,Z2973,Z4499⟩,⟨(R (R Z958 u17 17) u51 51),(R u112 Z2064 112),(R (R Z3258 u119 119) u128 128),Z5248⟩,⟨(R u96 Z1236 96),(R u48 Z2255 48),Z3560,(R (R Z7013 u37 37) u101 101)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z7618 u54 54) u118 118),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1559 96),(R Z2574 u118 118),Z4099⟩,⟨Z632,Z1819,Z3033,Z4647⟩,⟨Z993,Z2119,Z3339,Z6783⟩,⟨(R u25 (R u10 Z1317 10) 25),(R Z2316 u37 37),Z3647,(R (R Z7149 u37 37) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7158 u54 54) u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1356 u74 74) u89 89),Z2334,Z3697⟩,⟨⟨Z309,(R (R Z7741 u37 37) u101 101),Z309,Z309⟩,(R u32 Z1578 32),(R u113 Z2616 113),Z4119⟩,⟨(R Z640 u9 9),Z1834,Z3047,Z4679⟩,⟨Z1016,Z2134,Z3361,Z6791⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7491,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1410 u75 75) u89 89),(R u112 Z2386 112),Z3769⟩,⟨⟨(R Z352 u69 69),(R (R Z7774 u37 37) u101 101),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u96 Z1648 96),Z2676,Z4231⟩,⟨(R (R Z723 u74 74) u80 80),(R (R Z1948 u37 37) u54 54),Z3105,Z4915⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z2185 u74 74),Z3443,(R (R Z6848 u37 37) u101 101)⟩⟩,⟨⟨⟨Z188,(R (R Z7547 u54 54) u118 118),Z188,Z188⟩,(R u96 Z1457 96),(R u112 Z2434 112),Z3857⟩,⟨⟨(R u10 Z475 10),(R (R Z7801 u37 37) u101 101),(R u10 Z475 10),(R u10 Z475 10)⟩,Z1750,(R u113 Z2921 113),Z4407⟩,⟨Z920,(R (R Z2024 u101 101) u119 119),Z3190,Z5061⟩,⟨(R u85 Z1185 85),Z2226,Z3500,Z6887⟩⟩,⟨⟨⟨(R Z270 u2 2),Z7603,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u32 Z1522 32),(R u113 Z2509 113),Z4039⟩,⟨⟨(R u11 (R u10 Z569 10) 11),(R (R Z7826 u54 54) u118 118),(R u11 (R u10 Z569 10) 11),(R u11 (R u10 Z569 10) 11)⟩,Z1797,Z2996,Z4543⟩,⟨Z968,(R u112 Z2073 112),Z3318,Z5592⟩,⟨(R u96 Z1245 96),(R u112 Z2274 112),Z3615,(R (R Z7087 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7447,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1360,(R Z2345 u101 101),Z3706⟩,⟨⟨Z316,(R (R Z7746 u37 37) u101 101),Z316,Z316⟩,(R u96 Z1601 96),Z2646,Z4159⟩,⟨(R Z665 u69 69),Z1848,Z3054,Z4715⟩,⟨Z1022,Z2142,Z3384,(R (R Z6798 u37 37) u101 101)⟩⟩,⟨⟨⟨Z158,Z7525,Z158,Z158⟩,(R u32 Z1418 32),(R u112 Z2390 112),Z3793⟩,⟨⟨Z380,Z7780,Z380,Z380⟩,Z1659,Z2680,Z4247⟩,⟨Z738,(R Z1972 u101 101),Z3119,Z4929⟩,⟨Z1095,Z2189,Z3452,Z6854⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7559 u54 54) u118 118),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u25 Z1473 25),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3866⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),(R (R Z7806 u37 37) u101 101),(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,Z1755,(R u113 Z2933 113),Z4443⟩,⟨Z928,(R (R Z2029 u101 101) u119 119),(R Z3207 u128 128),Z5196⟩,⟨(R Z1199 u119 119),(R Z2237 u75 75),Z3506,(R (R Z6963 u37 37) u101 101)⟩⟩,⟨⟨⟨Z289,(R (R Z7609 u37 37) u101 101),Z289,Z289⟩,(R u96 Z1546 96),(R (R u113 (R Z2521 u81 81) 113) u117 117),Z4059⟩,⟨(R (R Z616 u75 75) u80 80),Z1811,Z3009,Z4575⟩,⟨(R Z985 u81 81),(R (R Z2107 u9 9) u57 57),Z3323,(R (R Z6723 u37 37) u101 101)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R u112 Z2281 112),Z3620,(R (R Z7132 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z7462 u37 37) u101 101),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u25 Z1373 25),(R u48 Z2359 48),Z3756⟩,⟨⟨(R Z326 u3 3),(R (R Z7754 u54 54) u118 118),(R Z326 u3 3),(R Z326 u3 3)⟩,(R u96 Z1605 96),(R (R Z2650 u50 50) u51 51),Z4183⟩,⟨(R Z670 u69 69),Z1856,Z3080,Z4734⟩,⟨Z1029,(R u10 Z2156 10),Z3418,(R (R Z6810 u37 37) u101 101)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z7536,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R u96 Z1440 96),(R u48 Z2410 48),Z3821⟩,⟨⟨(R Z400 u80 80),Z7786,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u113 (R u65 Z1695 65) 113),(R u55 Z2796 55),Z4287⟩,⟨(R (R Z772 u75 75) u80 80),Z1977,Z3134,Z4969⟩,⟨(R u85 Z1126 85),Z2203,Z3465,(R (R Z6860 u37 37) u101 101)⟩⟩,⟨⟨⟨Z247,Z7591,Z247,Z247⟩,(R u85 Z1500 85),(R u112 Z2477 112),Z3880⟩,⟨⟨(R u11 Z522 11),(R (R (R (R Z7811 u37 37) u54 54) u101 101) u118 118),(R u11 Z522 11),(R u11 Z522 11)⟩,Z1761,Z2965,Z4487⟩,⟨(R Z933 u81 81),(R u48 Z2050 48),(R u55 Z3222 55),Z5240⟩,⟨(R u96 Z1229 96),(R Z2241 u75 75),Z3553,(R (R Z7009 u37 37) u101 101)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z7615,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u96 Z1556 96),(R u113 Z2556 113),Z4083⟩,⟨Z622,Z1815,(R (R Z3023 u51 51) u57 57),Z4627⟩,⟨Z990,Z2112,Z3327,Z6738⟩,⟨(R u25 (R u10 Z1313 10) 25),Z2295,Z3641,(R (R Z7145 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),(R (R Z7467 u37 37) u101 101),(R Z87 u74 74),(R Z87 u74 74)⟩,(R u11 Z1380 11),(R u112 Z2376 112),Z3763⟩,⟨⟨Z346,(R (R Z7769 u37 37) u101 101),Z346,Z346⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),Z2668,Z4203⟩,⟨Z705,Z1860,(R Z3100 u128 128),Z4816⟩,⟨Z1039,Z2168,Z3425,Z6841⟩⟩,⟨⟨⟨Z182,(R (R (R (R Z7541 u37 37) u54 54) u101 101) u118 118),Z182,Z182⟩,(R u96 Z1450 96),(R u112 Z2430 112),Z3852⟩,⟨⟨(R Z405 u80 80),Z7794,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1735 u2 2) u50 50),(R (R (R Z2887 u118 118) u119 119) u128 128),Z4311⟩,⟨Z883,(R u55 Z1996 55),(R Z3153 u117 117),Z4984⟩,⟨Z1148,(R u11 Z2209 11),Z3493,(R (R Z6864 u54 54) u118 118)⟩⟩,⟨⟨⟨Z257,Z7598,Z257,Z257⟩,(R u85 Z1512 85),(R u49 Z2500 49),Z4011⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),(R (R Z7818 u54 54) u118 118),(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,(R (R Z1788 u3 3) u51 51),Z2986,Z4503⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u112 Z2065 112),(R (R Z3259 u119 119) u128 128),Z5255⟩,⟨(R u96 Z1238 96),(R u48 Z2260 48),Z3561,(R (R Z7014 u37 37) u101 101)⟩⟩,⟨⟨⟨Z300,(R (R Z7624 u54 54) u118 118),Z300,Z300⟩,(R u96 Z1560 96),(R u113 Z2603 113),Z4103⟩,⟨Z633,Z1820,Z3035,Z4659⟩,⟨Z999,Z2125,Z3351,Z6784⟩,⟨(R u10 Z1327 10),(R Z2319 u37 37),Z3649,(R (R Z7150 u37 37) u101 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19015 ok19015)
