import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s20913 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138554572243056) (lf 90117) (lf 90117)) (node (lf 3825639449) (lf 1107993268392067122) (lf 3825639449) (lf 3825639449)) (lf 122610245066907) (lf 3424553)) (node (node (lf 14026940553) (lf 1157562556476244038) (lf 14026940553) (lf 14026940553)) (lf 17114325175) (lf 1777873) (lf 3178869)) (node (node (lf 12684861595) (lf 1098956382188912654) (lf 12684861595) (lf 12684861595)) (lf 12249124504285802504260) (lf 69827109511255) (lf 92369446043676)) (node (node (lf 4228243495) (lf 1107970178647621658) (lf 4228243495) (lf 4228243495)) (lf 16443482325) (lf 140204310257855) (lf 136351119769646))) (node (node (node (lf 40134926016521) (lf 9372062974519473537064) (lf 40134926016521) (lf 40134926016521)) (node (lf 8254890043) (lf 9076743949046417866822) (lf 8254890043) (lf 8254890043)) (lf 8389369933) (lf 3350935)) (node (node (lf 30238650327047) (lf 7305586267904576503816) (lf 30238650327047) (lf 30238650327047)) (lf 2105533) (lf 1941613) (lf 3441021)) (node (node (lf 105014031999119) (lf 1107963581578461198) (lf 105014031999119) (lf 105014031999119)) (lf 100949364644900102929432590) (lf 13872528070710259286072) (lf 95668115193886)) (node (node (lf 7583703085) (lf 9002902905366661087258) (lf 7583703085) (lf 7583703085)) (lf 135804250415303) (lf 3227907) (lf 113261912113206))) (node (node (node (lf 11544002704) (lf 82472029437974) (lf 11544002704) (lf 11544002704)) (lf 8389107771) (lf 8523604059) (lf 3457357)) (node (node (lf 84628054252200188107210760) (lf 1125974681820905480) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 47834058006599) (lf 69826572574767) (lf 98965710602256)) (node (node (lf 29140078338053) (lf 882787994900414486) (lf 29140078338053) (lf 29140078338053)) (lf 7583965257) (lf 1702429936633724986) (lf 100066832859176)) (node (node (lf 168229171789875) (lf 108859033698340) (lf 168229171789875) (lf 168229171789875)) (lf 5973401685) (lf 3490065) (lf 138550948364346))) (node (node (node (lf 95668115996815) (lf 108860308766758) (lf 95668115996815) (lf 95668115996815)) (lf 16980091037) (lf 14966972575) (lf 3440987)) (node (node (lf 10404369013426366930954) (lf 693632410490978318) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 114912455614601) (lf 2007157) (lf 94568200896536)) (node (node (lf 3959791627) (lf 7748524306153106620438) (lf 3959791627) (lf 3959791627)) (lf 185823505580115) (lf 139105067245805) (lf 117659287601196)) (node (node (lf 65424633258023) (lf 1062958370958917670) (lf 65424633258023) (lf 65424633258023)) (lf 14564368537) (lf 3391773) (lf 139651802185806)))) (node (node (node (node (lf 4630585349) (lf 139654889193596) (lf 4630585349) (lf 4630585349)) (node (lf 12416639157) (lf 1107994367903711282) (lf 12416639157) (lf 12416639157)) (lf 16846119123) (lf 3244331)) (node (node (lf 14295474329) (lf 141304022384750) (lf 14295474329) (lf 14295474329)) (lf 9371806279240076607646) (lf 909351) (lf 3424633)) (node (node (lf 34636696870935) (lf 78072707956750) (lf 34636696870935) (lf 34636696870935)) (lf 15906480325) (lf 8523800631) (lf 109961632350236)) (node (node (lf 104465417232526) (lf 84669777625114) (lf 104465417232526) (lf 104465417232526)) (lf 48934106488855) (lf 1153061709118423230) (lf 102266661453876))) (node (node (node (lf 110512261243017) (lf 9298239979323086733370) (lf 110512261243017) (lf 110512261243017)) (node (lf 67623924949019) (lf 9224471024023693590598) (lf 67623924949019) (lf 67623924949019)) (lf 14832853197) (lf 3473729)) (node (node (lf 10256777044239291965446) (lf 9076473698983914684424) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 2105521) (lf 1639371844329504812) (lf 3359103)) (node (node (lf 8191210140627843104910) (lf 7231817313704694988822) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 14966972615) (lf 16712130777) (lf 109961766567966)) (node (node (lf 11879702701) (lf 9224317877447106904090) (lf 11879702701) (lf 11879702701)) (lf 135804116164807) (lf 3318163) (lf 131953610063926))) (node (node (node (lf 1171471) (lf 84664811528218) (lf 1171471) (lf 1171471)) (lf 4094009373) (lf 6376054815) (lf 3195219)) (node (node (lf 119307280507017) (lf 9076689871766028861448) (lf 119307280507017) (lf 119307280507017)) (lf 118211393167559) (lf 7449731119) (lf 112159850332176)) (node (node (lf 30239724216359) (lf 1098960780235423766) (lf 30239724216359) (lf 30239724216359)) (lf 14027448521) (lf 140204578660539) (lf 113260972589096)) (node (node (lf 33538661834789) (lf 1108019656671526948) (lf 33538661834789) (lf 33538661834789)) (lf 5973385289) (lf 3326231) (lf 117661166649416))) (node (node (node (lf 1187857) (lf 135247849373729) (lf 1187857) (lf 1187857)) (lf 4228309039) (lf 778321) (lf 3440993)) (node (node (lf 120409073885339) (lf 9076491716680959082510) (lf 120409073885339) (lf 120409073885339)) (lf 14564270277) (lf 68727329169461) (lf 102264782405656)) (node (node (lf 163831125229578) (lf 945838392502534166) (lf 163831125229578) (lf 163831125229578)) (lf 14631469267) (lf 9445872513900345000124) (lf 138550008840236)) (node (node (lf 135802102669463) (lf 1126008766681628710) (lf 135802102669463) (lf 135802102669463)) (lf 1794139) (lf 3408159) (lf 138552693194836)))) (node (node (node (node (lf 1543626759) (lf 7896017195049270280216) (lf 1543626759) (lf 1543626759)) (node (lf 12416622761) (lf 1126029657402867762) (lf 12416622761) (lf 12416622761)) (lf 9224371956933029675162) (lf 3162419)) (node (node (lf 14228357272) (lf 639585916427550728) (lf 14228357272) (lf 14228357272)) (lf 96718788214909369626001440) (lf 16712081609) (lf 3539321)) (node (node (lf 86441664369572614550798350) (lf 891790798927478798) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1941709) (lf 136905775308983) (lf 117658213859356)) (node (node (lf 12752117902) (lf 891797393312727066) (lf 12752117902) (lf 12752117902)) (lf 65426781003799) (lf 1056889) (lf 117659824472116))) (node (node (node (lf 109962438312073) (lf 88519813152776) (lf 109962438312073) (lf 109962438312073)) (node (lf 104466222637210) (lf 9224480056511715786868) (lf 104466222637210) (lf 104466222637210)) (lf 16980353237) (lf 3178821)) (node (node (lf 118209782210711) (lf 891787497707962376) (lf 118209782210711) (lf 118209782210711)) (lf 46734143692805) (lf 132507057627309) (lf 3473791)) (node (node (lf 270361) (lf 9224065673668950442006) (lf 270361) (lf 270361)) (lf 999913480378695822) (lf 16711884985) (lf 117658348077086)) (node (node (lf 11879686313) (lf 108856349081636) (lf 11879686313) (lf 11879686313)) (lf 135804116066455) (lf 3482023) (lf 109963645616186))) (node (node (node (lf 25840603750407) (lf 3355738145) (lf 25840603750407) (lf 25840603750407)) (lf 12685107373) (lf 14967070935) (lf 3342675)) (node (node (lf 1269787) (lf 5682272792713718054926) (lf 1269787) (lf 1269787)) (lf 1646665) (lf 111225898279995991998988336) (lf 119856431841296)) (node (node (lf 26940786663461) (lf 945838390623223830) (lf 26940786663461) (lf 26940786663461)) (lf 16174948557) (lf 139654822838458) (lf 131952670539816)) (node (node (lf 134153036562613) (lf 115454224252966) (lf 134153036562613) (lf 134153036562613)) (lf 5973286937) (lf 3473689) (lf 131955086458956))) (node (node (node (lf 10035389090458612408328) (lf 141303082745906) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 8523341871) (lf 106390194915959185433296928) (lf 3244397)) (node (node (lf 119859250954395) (lf 78072707842062) (lf 119859250954395) (lf 119859250954395)) (lf 14564270217) (lf 139104933028021) (lf 116558433779736)) (node (node (lf 7315234853) (lf 1107967979624972310) (lf 7315234853) (lf 7315234853)) (lf 64327135158341) (lf 69827243729007) (lf 102266258800686)) (node (node (lf 135252279746710) (lf 134148204118054) (lf 135252279746710) (lf 135252279746710)) (lf 12765696389844770185242) (lf 3522847) (lf 136353804124246)))) (node (node (node (node (lf 4765048839) (lf 9298077833243826683932) (lf 4765048839) (lf 4765048839)) (node (lf 16711622825) (lf 1126035154961088562) (lf 16711622825) (lf 16711622825)) (lf 8389369947) (lf 3309875)) (node (node (lf 1237015) (lf 5682272789415183171592) (lf 1237015) (lf 1237015)) (lf 2105535) (lf 16644964552) (lf 3342715)) (node (node (lf 122606218076311) (lf 945833994456023054) (lf 122606218076311) (lf 122606218076311)) (lf 15906611405) (lf 136356019486902) (lf 138548935098396)) (node (node (lf 3288719377) (lf 1098962979258777626) (lf 3288719377) (lf 3288719377)) (lf 103367511432038939215052822) (lf 2105593) (lf 139650057355316))) (node (node (node (lf 11611119761) (lf 88520215805966) (lf 11611119761) (lf 11611119761)) (lf 1548349) (lf 9298154428528259072156) (lf 3457353)) (node (node (lf 117659959279767) (lf 891787497707978760) (lf 117659959279767) (lf 117659959279767)) (lf 117111747322053) (lf 131957301805228) (lf 85771570872336)) (node (node (lf 1319065) (lf 945838390623109142) (lf 1319065) (lf 1319065)) (lf 7583965263) (lf 69827377979451) (lf 138549069316126)) (node (node (lf 16174686377) (lf 108856349179940) (lf 16174686377) (lf 16174686377)) (lf 9076770979996205891734) (lf 3244303) (lf 117660227125306))) (node (node (node (lf 96217938927759) (lf 135247849357345) (lf 96217938927759) (lf 96217938927759)) (lf 12685058205) (lf 14967038159) (lf 3408215)) (node (node (lf 32437673615371) (lf 7305586271203111387150) (lf 32437673615371) (lf 32437673615371)) (lf 12101460473106039095304) (lf 16175177905) (lf 139647641436176)) (node (node (lf 11879653513) (lf 1107967979624480790) (lf 11879653513) (lf 11879653513)) (lf 16174948497) (lf 114852675792889672658419772) (lf 95669054717996)) (node (node (lf 31339772698647) (lf 137447141163046) (lf 31339772698647) (lf 31339772698647)) (lf 16711885015) (lf 3277083) (lf 117661569302606))) (node (node (node (lf 97316511015049) (lf 141304022384690) (lf 97316511015049) (lf 97316511015049)) (lf 12819325087) (lf 2105567) (lf 3457393)) (node (node (lf 10478164998020239958042) (lf 891790796242862094) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 1786060) (lf 138555110105268) (lf 136349643374616)) (node (node (lf 1433647) (lf 84664945770522) (lf 1433647) (lf 1433647)) (lf 16443416787) (lf 115457138711701987074490430) (lf 116559910174766)) (node (node (lf 3825655849) (lf 1126034055449444390) (lf 3825655849) (lf 3825655849)) (lf 14832853147) (lf 3309861) (lf 136354072559706))))) (node (node (node (node (node (lf 90119) (lf 139654083887216) (lf 90119) (lf 90119)) (node (lf 8120639541) (lf 945864778902454322) (lf 8120639541) (lf 8120639541)) (lf 16846151899) (lf 3457321)) (node (node (lf 114910844559497) (lf 141301337931858) (lf 114910844559497) (lf 114910844559497)) (lf 12819226783) (lf 9445732885817342951584) (lf 3309941)) (node (node (lf 1810589) (lf 1107963581577871374) (lf 1810589) (lf 1810589)) (lf 14027432133) (lf 69827109511223) (lf 95667980976156)) (node (node (lf 3154436111) (lf 1125984577425539098) (lf 3154436111) (lf 3154436111)) (lf 16443416773) (lf 1153061709118619870) (lf 138550143057966))) (node (node (node (lf 40134926082057) (lf 8043618181331607306286) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228341811) (lf 1062958371093446726) (lf 4228341811) (lf 4228341811)) (lf 6241755165) (lf 3375425)) (node (node (lf 47832447049751) (lf 7748308125674411048968) (lf 47832447049751) (lf 47832447049751)) (lf 1515697) (lf 68727060930637) (lf 3473789)) (node (node (lf 122606218043535) (lf 1125977980356378638) (lf 122606218043535) (lf 122606218043535)) (lf 14027448519) (lf 13872528070710125068344) (lf 98966650126366)) (node (node (lf 3288670225) (lf 9076689881661633511450) (lf 3288670225) (lf 3288670225)) (lf 119311441649815) (lf 3252619) (lf 116560447045686))) (node (node (node (lf 13691486352) (lf 882787998994300950) (lf 13691486352) (lf 13691486352)) (lf 4094074925) (lf 6376087583) (lf 3359055)) (node (node (lf 10330573028833030774792) (lf 74774173073416) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 5839069255) (lf 62129856700463) (lf 100065222246416)) (node (node (lf 1315075283132653572) (lf 891795194289373206) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 5436416017) (lf 140204713140443) (lf 102265856147496)) (node (node (lf 168229171806259) (lf 1126008766681628708) (lf 168229171806259) (lf 168229171806259)) (lf 5973401673) (lf 3211543) (lf 139650460008506))) (node (node (node (lf 113260302041231) (lf 141301337702438) (lf 113260302041231) (lf 113260302041231)) (lf 1564735) (lf 17114587295) (lf 3318163)) (node (node (lf 10404369013426501148682) (lf 693632411296284686) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 14564270279) (lf 68727597867093) (lf 95667712540696)) (node (node (lf 1342104577880981514) (lf 891795196973989910) (lf 1342104577880981514) (lf 1342104577880981514)) (lf 185823505596499) (lf 139105067180221) (lf 119858310889516)) (node (node (lf 65424633258007) (lf 108859033698342) (lf 65424633258007) (lf 65424633258007)) (lf 16711885001) (lf 3473693) (lf 117661971955796)))) (node (node (node (node (lf 4630814725) (lf 6198817656675055681552) (lf 4630814725) (lf 4630814725)) (node (lf 12416639145) (lf 1126008766681628722) (lf 12416639145) (lf 12416639145)) (lf 14698569883) (lf 3260715)) (node (node (lf 14295670937) (lf 5534662808028219293704) (lf 14295670937) (lf 14295670937)) (lf 516129) (lf 974919) (lf 3449251)) (node (node (lf 52228882915351) (lf 1107963581577969678) (lf 52228882915351) (lf 52228882915351)) (lf 1679557) (lf 69826975031351) (lf 112160655638556)) (node (node (lf 12752126127) (lf 1107970178647638042) (lf 12752126127) (lf 12752126127)) (lf 52232641470535) (lf 1153061708849987774) (lf 109963242962996))) (node (node (node (lf 92369178460297) (lf 9298113888429124780108) (lf 92369178460297) (lf 92369178460297)) (node (lf 8254873627) (lf 9224480031222948347974) (lf 8254873627) (lf 8254873627)) (lf 16980353243) (lf 3506497)) (node (node (lf 100615985504407) (lf 693629111956094984) (lf 100615985504407) (lf 100615985504407)) (lf 9445588753034933305504) (lf 1639378441399271468) (lf 3383707)) (node (node (lf 8191210140627843072142) (lf 8707556839604143472662) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 13893165199) (lf 16712130745) (lf 112160789856286)) (node (node (lf 11879702697) (lf 9224434971037418749978) (lf 11879702697) (lf 11879702697)) (lf 135804116164759) (lf 3326211) (lf 136351656640566))) (node (node (node (lf 25840603766799) (lf 141297579343898) (lf 25840603766799) (lf 25840603766799)) (lf 8389107757) (lf 8523604047) (lf 3227987)) (node (node (lf 119309428007063) (lf 1098953083654619144) (lf 119309428007063) (lf 119309428007063)) (lf 13826064583) (lf 69826438094895) (lf 113259361976336)) (node (node (lf 3691372583) (lf 1107967979624382486) (lf 3691372583) (lf 3691372583)) (lf 16174948559) (lf 139654890217690) (lf 116559507521576)) (node (node (lf 64324987412517) (lf 1126035154961088548) (lf 64324987412517) (lf 64324987412517)) (lf 8120901717) (lf 3375385) (lf 136352864600136))) (node (node (node (lf 10035244966473436872712) (lf 141303753916454) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 4228309023) (lf 778273) (lf 3473761)) (node (node (lf 120409073901723) (lf 9224065669270903930894) (lf 120409073901723) (lf 120409073901723)) (lf 119310502109321) (lf 1675407239156768820) (lf 109961363914776)) (node (node (lf 1417261) (lf 9076743922658138800150) (lf 1417261) (lf 1417261)) (lf 14631485651) (lf 9445872513899808129212) (lf 139649520484396)) (node (node (lf 135802505322647) (lf 115456103563302) (lf 135802505322647) (lf 135802505322647)) (lf 67626206978131) (lf 3440927) (lf 139652204838996)))) (node (node (node (node (lf 2617368583) (lf 7896026202248525037592) (lf 2617368583) (lf 2617368583)) (node (lf 12416622745) (lf 135247849963570) (lf 12416622745) (lf 12416622745)) (lf 1810525) (lf 3195187)) (node (node (lf 116560313417880) (lf 639585917232857096) (lf 116560313417880) (lf 116560313417880)) (lf 1564861) (lf 16712081577) (lf 3187075)) (node (node (lf 86441664369572614550765582) (lf 9002902898769591320590) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 130306155323589) (lf 140204310192311) (lf 119857237147676)) (node (node (lf 1450033) (lf 945840589646479386) (lf 1450033) (lf 1450033)) (lf 65427317907527) (lf 1056881) (lf 131953475846196))) (node (node (node (lf 1812062219) (lf 88519813742600) (lf 1812062219) (lf 1812062219)) (lf 137451705696443) (lf 16980353229) (lf 3293509)) (node (node (lf 100066162573463) (lf 74774172958728) (lf 100066162573463) (lf 100066162573463)) (lf 1459208065542299652) (lf 139104127393965) (lf 3506559)) (node (node (lf 270353) (lf 82465922514966) (lf 270353) (lf 270353)) (lf 1712209) (lf 9445854497302812229816) (lf 119857371365406)) (node (node (lf 11879686289) (lf 7382286372) (lf 11879686289) (lf 11879686289)) (lf 9076798002144061571270) (lf 3514795) (lf 112162668904506))) (node (node (node (lf 43432789794823) (lf 108862456250404) (lf 43432789794823) (lf 43432789794823)) (lf 12685107357) (lf 14967070927) (lf 3391829)) (node (node (lf 32437673631771) (lf 675618011981463566) (lf 32437673631771) (lf 32437673631771)) (lf 40136939708425) (lf 13577380161132323012656) (lf 131951059927056)) (node (node (lf 22542605918217) (lf 1062931982679687190) (lf 22542605918217) (lf 22542605918217)) (lf 14027432081) (lf 2072701) (lf 136350717116456)) (node (node (lf 1499191) (lf 7382384678) (lf 1499191) (lf 1499191)) (lf 8120901657) (lf 3490073) (lf 138552156323916))) (node (node (node (lf 9731956873) (lf 141303619682354) (lf 9731956873) (lf 9731956873)) (lf 8523341855) (lf 1827037) (lf 3285391)) (node (node (lf 119859250970779) (lf 1107963581577854990) (lf 119859250970779) (lf 119859250970779)) (lf 7969930299079227113608) (lf 136905641074869) (lf 117657945423896)) (node (node (lf 15906250925) (lf 1125982378402889750) (lf 15906250925) (lf 15906250925)) (lf 12544308438262711230546) (lf 115457138711704186634747966) (lf 109962840309806)) (node (node (lf 135252682399894) (lf 135247849963558) (lf 135252682399894) (lf 135252682399894)) (lf 14832853203) (lf 3178789) (lf 138552827412566)))) (node (node (node (node (lf 1122313) (lf 9298113862040845713436) (lf 1122313) (lf 1122313)) (node (lf 16711622809) (lf 9076689904751377694788) (lf 16711622809) (lf 16711622809)) (lf 6241820749) (lf 3326259)) (node (node (lf 30238650343447) (lf 675614713312362504) (lf 30238650343447) (lf 30238650343447)) (lf 1548473) (lf 16644964520) (lf 3375485)) (node (node (lf 105014032031887) (lf 9076743918260092289038) (lf 105014032031887) (lf 105014032031887)) (lf 1695823) (lf 139654554370230) (lf 139648446742556)) (node (node (lf 7583703087) (lf 1107970178647736346) (lf 7583703087) (lf 7583703087)) (lf 119311441748167) (lf 2105585) (lf 102266795671606))) (node (node (node (lf 13758603409) (lf 78073982926862) (lf 13758603409) (lf 13758603409)) (lf 4094124085) (lf 1826911) (lf 3539273)) (node (node (lf 1253401) (lf 74774172975112) (lf 1253401) (lf 1253401)) (lf 13691846853) (lf 138554371571884) (lf 86871082516496)) (node (node (lf 1319057) (lf 82470754353174) (lf 1319057) (lf 1319057)) (lf 5436465169) (lf 68727731871803) (lf 139648580960286)) (node (node (lf 16174686353) (lf 7382384676) (lf 16174686353) (lf 16174686353)) (lf 9076798002144061472918) (lf 3375377) (lf 119859250413626))) (node (node (node (lf 113810124972175) (lf 17247387686) (lf 113810124972175) (lf 113810124972175)) (lf 16980091061) (lf 17114587351) (lf 3424599)) (node (node (lf 50029859659787) (lf 675618016813301774) (lf 50029859659787) (lf 50029859659787)) (lf 119310502125765) (lf 132507057660081) (lf 85772107743256)) (node (node (lf 12416524425) (lf 7305793441184017317910) (lf 12416524425) (lf 12416524425)) (lf 1728595) (lf 114852675792889672658288700) (lf 100067101294636)) (node (node (lf 34638307680295) (lf 107759522054182) (lf 34638307680295) (lf 34638307680295)) (lf 14564384921) (lf 3293467) (lf 131955220676686))) (node (node (node (lf 114908697059465) (lf 1107993268392067105) (lf 114908697059465) (lf 114908697059465)) (lf 17114325179) (lf 1810649) (lf 3482023)) (node (node (lf 1279072875734892573) (lf 945833992576614414) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 1786062) (lf 136355885252788) (lf 138548666662936)) (node (node (lf 3288719399) (lf 84665751076890) (lf 3288719399) (lf 3288719399)) (lf 14564368581) (lf 140204578889951) (lf 117659421818926)) (node (node (lf 3825655833) (lf 1126035154961088550) (lf 3825655833) (lf 3825655833)) (lf 138003542139035) (lf 3326245) (lf 138553095848026))))) (node (node (node (node (node (lf 141837671120900) (lf 138555109113976) (lf 141837671120900) (lf 141837671120900)) (node (lf 3825541145) (lf 1062958370958917682) (lf 3825541145) (lf 3825541145)) (lf 14967070875) (lf 3522857)) (node (node (lf 7674638256168252850312) (lf 1157559258746617938) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 17114325167) (lf 974959) (lf 3252619)) (node (node (lf 1302559) (lf 1125977980355788814) (lf 1302559) (lf 1302559)) (lf 15906513101) (lf 66528440148023) (lf 100066027552796)) (node (node (lf 7449468967) (lf 84665751093274) (lf 7449468967) (lf 7449468967)) (lf 9003002018649834406084) (lf 1153061709118619838) (lf 139649654702126))) (node (node (node (lf 92919001391241) (lf 7896026217641687826484) (lf 92919001391241) (lf 92919001391241)) (node (lf 3959840795) (lf 1098987168515080262) (lf 3959840795) (lf 3959840795)) (lf 8389369885) (lf 3408193)) (node (node (lf 47832446984199) (lf 675614718278418440) (lf 47832446984199) (lf 47832446984199)) (lf 2105529) (lf 68727060930605) (lf 3506557)) (node (node (lf 8191075032088930599054) (lf 693636808537489430) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 14027448463) (lf 16712130805) (lf 100066161770526)) (node (node (lf 7583703081) (lf 9224263834251578359834) (lf 7583703081) (lf 7583703081)) (lf 135804250415255) (lf 3260675) (lf 117659958689846))) (node (node (node (lf 13691617424) (lf 1107967979624341526) (lf 13691617424) (lf 13691617424)) (lf 4094074909) (lf 6376054863) (lf 3457359)) (node (node (lf 10268893321) (lf 1107960283043086344) (lf 10268893321) (lf 10268893321)) (lf 5839118407) (lf 8523735119) (lf 102264245534736)) (node (node (lf 1315079681179164676) (lf 945838390623125526) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 7583965201) (lf 140204713140411) (lf 109962437656616)) (node (node (lf 1482805) (lf 135247849963556) (lf 1482805) (lf 1482805)) (lf 8120901719) (lf 3277079) (lf 113263120072776))) (node (node (node (lf 113261375783055) (lf 141303082745894) (lf 113261375783055) (lf 113261375783055)) (lf 4228341791) (lf 9371950412022486253726) (lf 3375457)) (node (node (lf 102815008792731) (lf 7305604285601620901902) (lf 102815008792731) (lf 102815008792731)) (lf 119310502125705) (lf 68727597867061) (lf 98966247473176)) (node (node (lf 163830319906826) (lf 9076689879462610255894) (lf 163830319906826) (lf 163830319906826)) (lf 120410953392339) (lf 139104664527069) (lf 131952938975276)) (node (node (lf 65424633159703) (lf 1098987168514752550) (lf 65424633159703) (lf 65424633159703)) (lf 14564270233) (lf 3490077) (lf 131955623329876)))) (node (node (node (node (lf 1543577607) (lf 6641539518842936737816) (lf 1543577607) (lf 1543577607)) (node (lf 12416639129) (lf 115456103563314) (lf 12416639129) (lf 12416639129)) (lf 138003407855771) (lf 3309867)) (node (node (lf 14295670941) (lf 5682236760618164142088) (lf 14295670941) (lf 14295670941)) (lf 1056825) (lf 974887) (lf 3473785)) (node (node (lf 86441664234464075638292494) (lf 882783599672721422) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 15906611405) (lf 140204444672215) (lf 113260167282716)) (node (node (lf 11812593806) (lf 1125984577425555482) (lf 11812593806) (lf 11812593806)) (lf 65426781003847) (lf 1056895) (lf 113261777895476))) (node (node (node (lf 109961364504713) (lf 9298239990318203011150) (lf 109961364504713) (lf 109961364504713)) (node (lf 138001394393243) (lf 1108000964973805650) (lf 138001394393243) (lf 138001394393243)) (lf 14832853149) (lf 3522881)) (node (node (lf 118208171548823) (lf 9076491713382424199176) (lf 118208171548823) (lf 118208171548823)) (lf 46734412161093) (lf 139104396091597) (lf 3408255)) (node (node (lf 270367) (lf 693636813369327638) (lf 270367) (lf 270367)) (lf 14966972559) (lf 16712114393) (lf 113260301500446)) (node (node (lf 11879702673) (lf 1107970178648227866) (lf 11879702673) (lf 11879702673)) (lf 135804653068487) (lf 3350935) (lf 138550679928886))) (node (node (node (lf 43432789811215) (lf 1157562553523453978) (lf 43432789811215) (lf 43432789811215)) (lf 8389107741) (lf 6375989279) (lf 3277139)) (node (node (lf 14563877001) (lf 1125974681821495304) (lf 14563877001) (lf 14563877001)) (lf 14362935495) (lf 1974385) (lf 116557896908816)) (node (node (lf 10846928735012546469894) (lf 882787994900512790) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 14027448465) (lf 139654890217658) (lf 117659019165736)) (node (node (lf 11363716799950966136882) (lf 107756703334438) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 5973385241) (lf 3408153) (lf 138551887888456))) (node (node (node (lf 10035389090458612408334) (lf 108856349179937) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 8523341879) (lf 761889) (lf 3490145)) (node (node (lf 102265185861787) (lf 78067876003854) (lf 102265185861787) (lf 102265185861787)) (lf 13490495625) (lf 1675407238955171892) (lf 112160387203096)) (node (node (lf 3288703013) (lf 9076861016248450646038) (lf 3288703013) (lf 3288703013)) (lf 1744981) (lf 9445872510601273245884) (lf 98967723868206)) (node (node (lf 104465954168982) (lf 1108000964973576230) (lf 104465954168982) (lf 104465954168982)) (lf 67626072694811) (lf 3473695) (lf 119861129461846)))) (node (node (node (node (lf 2617434119) (lf 9372062965723380514840) (lf 2617434119) (lf 2617434119)) (node (lf 16711622837) (lf 137447141654578) (lf 16711622837) (lf 16711622837)) (lf 6241869909) (lf 3227955)) (node (node (lf 14228553880) (lf 639585921259388936) (lf 14228553880) (lf 14228553880)) (lf 1564857) (lf 16174882985) (lf 3219847)) (node (node (lf 87421577519247) (lf 9076689875064563744782) (lf 87421577519247) (lf 87421577519247)) (lf 15906513101) (lf 139654621749462) (lf 131951865233436)) (node (node (lf 3288719405) (lf 1062934181702942746) (lf 3288719405) (lf 3288719405)) (lf 65426780905495) (lf 2105599) (lf 136351522422836))) (node (node (node (lf 122891) (lf 693632416597884942) (lf 122891) (lf 122891)) (lf 137451571470490) (lf 14832738461) (lf 3342661)) (node (node (lf 117658348617879) (lf 1107960283042971656) (lf 117658348617879) (lf 117658348617879)) (lf 1459212463588810756) (lf 138554573168844) (lf 3539327)) (node (node (lf 1319071) (lf 82466727821334) (lf 1319071) (lf 1319071)) (lf 5436465229) (lf 2056315) (lf 131951999451166)) (node (node (lf 16174686381) (lf 135247849373732) (lf 16174686381) (lf 16174686381)) (lf 8191327264458147414166) (lf 3547567) (lf 113262180548666))) (node (node (node (lf 43433863667727) (lf 10805428260) (lf 43433863667727) (lf 43433863667727)) (lf 16980091067) (lf 17114587355) (lf 3424597)) (node (node (lf 50029859676187) (lf 675618012786769934) (lf 50029859676187) (lf 50029859676187)) (lf 44535120453641) (lf 13577380161132188794928) (lf 136349106503696)) (node (node (lf 10920724719606218145800) (lf 82470754467862) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 16174948553) (lf 68727732084845) (lf 138549740404776)) (node (node (lf 31339772796967) (lf 134148203626534) (lf 31339772796967) (lf 31339772796967)) (lf 14564384981) (lf 3522841) (lf 139651667968076))) (node (node (node (lf 11879456911) (lf 135247849472033) (lf 11879456911) (lf 11879456911)) (lf 12819325111) (lf 1827033) (lf 3375473)) (node (node (lf 1286173) (lf 78068681326606) (lf 1286173) (lf 1286173)) (lf 14698537165) (lf 139104664330421) (lf 119856968712216)) (node (node (lf 15906349229) (lf 9076897045045469675542) (lf 15906349229) (lf 15906349229)) (lf 12544308438262711230532) (lf 115457138711704186634616894) (lf 112161863598126)) (node (node (lf 1515577) (lf 137447141654566) (lf 1515577) (lf 1515577)) (lf 138003542139091) (lf 3227941) (lf 139652339056726)))) (node (node (node (node (lf 22541666230281) (lf 6715425577628246376478) (lf 22541666230281) (lf 22541666230281)) (node (lf 9150418326558640242840) (lf 9076743947946906239044) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 8389369941) (lf 3424565)) (node (node (lf 47830836387863) (lf 675614713446580232) (lf 47830836387863) (lf 47830836387863)) (lf 1548465) (lf 16107765928) (lf 3391869)) (node (node (lf 122606218076303) (lf 1062927584767868942) (lf 122606218076303) (lf 122606218076303)) (lf 61028197523471) (lf 2039929) (lf 92369580261406)) (node (node (lf 3288703017) (lf 9076680874462378754074) (lf 3288703017) (lf 3288703017)) (lf 135804250415315) (lf 3162371) (lf 109963377180726))) (node (node (node (lf 13758734481) (lf 78072707817486) (lf 13758734481) (lf 13758734481)) (lf 4094124077) (lf 6376087639) (lf 3391821)) (node (node (lf 10330573015638421454856) (lf 1098953083654029320) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 14228717765) (lf 8523751535) (lf 92368640737296)) (node (node (lf 29140078370853) (lf 1107967979624366102) (lf 29140078370853) (lf 29140078370853)) (lf 5436448841) (lf 69827243499579) (lf 95668786282536)) (node (node (lf 32439284441139) (lf 135247849472036) (lf 32439284441139) (lf 32439284441139)) (lf 9076798001593970114710) (lf 3440913) (lf 131953878499386))) (node (node (node (lf 113811198713999) (lf 108856349081633) (lf 113811198713999) (lf 113811198713999)) (lf 12684992669) (lf 14967038111) (lf 3359067)) (node (node (lf 50031738740763) (lf 9076473702282449567758) (lf 50031738740763) (lf 50031738740763)) (lf 13490512069) (lf 16174948529) (lf 86871619387416)) (node (node (lf 101166882300040) (lf 7748515298953851863062) (lf 101166882300040) (lf 101166882300040)) (lf 50033618231379) (lf 114852675792889672121417788) (lf 102266124582956)) (node (node (lf 34638307680279) (lf 1107993268392067110) (lf 34638307680279) (lf 34638307680279)) (lf 14564368585) (lf 3326235) (lf 136353267253326))) (node (node (node (lf 114910844559503) (lf 1157559257941311558) (lf 114910844559503) (lf 114910844559503)) (lf 12819292335) (lf 1810641) (lf 3506545)) (node (node (lf 1286299) (lf 1062927584633077774) (lf 1286299) (lf 1286299)) (lf 1679437) (lf 138554908508340) (lf 139648178307096)) (node (node (lf 3288719375) (lf 891797393312612378) (lf 3288719375) (lf 3288719375)) (lf 16443449557) (lf 140204578889919) (lf 119858445107246)) (node (node (lf 8120639543) (lf 891820483057057842) (lf 8120639543) (lf 8120639543)) (lf 14967070931) (lf 3211559) (lf 139652607492186))))) (node (node (node (node (node (lf 2483101701) (lf 139654620758136) (lf 2483101701) (lf 2483101701)) (node (lf 8120639513) (lf 108859033698354) (lf 8120639513) (lf 8120639513)) (lf 138003676356763) (lf 3162411)) (node (node (lf 12147990681) (lf 141303082762348) (lf 12147990681) (lf 12147990681)) (lf 17114325151) (lf 909383) (lf 3408249)) (node (node (lf 17044242358287) (lf 1062927584633176078) (lf 17044242358287) (lf 17044242358287)) (lf 1712333) (lf 8523800663) (lf 102265050841116)) (node (node (lf 7449468943) (lf 891797393312628762) (lf 7449468943) (lf 7449468943)) (lf 1761367) (lf 9445881521099733975230) (lf 100067638165556))) (node (node (node (lf 110511187435657) (lf 8855364999165921312826) (lf 110511187435657) (lf 110511187435657)) (node (lf 8254873651) (lf 1107994367904038982) (lf 8254873651) (lf 8254873651)) (lf 14832853205) (lf 3440961)) (node (node (lf 10256777044238889312262) (lf 9002686722688942260232) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 1450145) (lf 68726792233005) (lf 3539325)) (node (node (lf 8191210140627843104918) (lf 693636809342795798) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 114912858267791) (lf 136905775554777) (lf 102265185058846)) (node (node (lf 7583703057) (lf 9076743924857162055706) (lf 7583703057) (lf 7583703057)) (lf 135804653068499) (lf 3293443) (lf 119858981978166))) (node (node (node (lf 13691617436) (lf 1107967980363235350) (lf 13691617436) (lf 13691617436)) (lf 8389107765) (lf 8523604055) (lf 3162451)) (node (node (lf 14563877015) (lf 9002902895471056437256) (lf 14563877015) (lf 14563877015)) (lf 47834057990151) (lf 8523735087) (lf 109960827043856)) (node (node (lf 1315079681447600132) (lf 82470754369558) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 14027448525) (lf 139105067032763) (lf 112161460944936)) (node (node (lf 31339638579237) (lf 137447141654564) (lf 31339638579237) (lf 31339638579237)) (lf 5973401625) (lf 3293463) (lf 116561655005256))) (node (node (node (lf 113261375897743) (lf 7382286369) (lf 113261375897743) (lf 113261375897743)) (lf 8523341883) (lf 778333) (lf 3408225)) (node (node (lf 120407194837147) (lf 693632415322816526) (lf 120407194837147) (lf 120407194837147)) (lf 13490512009) (lf 66528305913909) (lf 100065759117336)) (node (node (lf 163831125213194) (lf 9224263832052555104278) (lf 163831125213194) (lf 163831125213194)) (lf 14363033811) (lf 9445872513900345131228) (lf 136350985551916)) (node (node (lf 93696104730989123407757334) (lf 1107994367903711270) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16711884953) (lf 3359007) (lf 136353669906516)))) (node (node (node (node (lf 4764803079) (lf 6715425574329711493144) (lf 4764803079) (lf 4764803079)) (node (lf 16711622839) (lf 1108000964973576242) (lf 16711622839) (lf 16711622839)) (lf 16846119067) (lf 3326251)) (node (node (lf 12080873624) (lf 639585916293333000) (lf 12080873624) (lf 12080873624)) (lf 401441) (lf 581671) (lf 3506553)) (node (node (lf 86441664369572614550798358) (lf 9076680867865308987406) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1810637) (lf 140204444672183) (lf 116558702215196)) (node (node (lf 104465417232526) (lf 882790193923768346) (lf 104465417232526) (lf 104465417232526)) (lf 47834326425623) (lf 1056893) (lf 116560312827956))) (node (node (node (lf 109962438246537) (lf 725157614459142152) (lf 109962438246537) (lf 109962438246537)) (node (lf 138001528610971) (lf 9224480037820018114642) (lf 138001528610971) (lf 138001528610971)) (lf 14832804045) (lf 3547567)) (node (node (lf 118209782161559) (lf 74769341120520) (lf 118209782161559) (lf 118209782161559)) (lf 42336097181701) (lf 139104396091565) (lf 3441023)) (node (node (lf 270365) (lf 9076491721079005593622) (lf 270365) (lf 270365)) (lf 122609439662223) (lf 16712114361) (lf 116558836432926)) (node (node (lf 16174686383) (lf 1125984577426145306) (lf 16174686383) (lf 16174686383)) (lf 135804653068439) (lf 3449251) (lf 139650191573046))) (node (node (node (lf 43433863553039) (lf 10804838436) (lf 43433863553039) (lf 43433863553039)) (lf 12685107381) (lf 8523603999) (lf 3293523)) (node (node (lf 7969822190145161576584) (lf 9076897037348888281096) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 14362984647) (lf 13577380161132323242032) (lf 117657408552976)) (node (node (lf 1384489) (lf 891795194289471510) (lf 1384489) (lf 1384489)) (lf 14027432137) (lf 138555311210682) (lf 119858042454056)) (node (node (lf 11363716799950966136868) (lf 108856349179942) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 8120901705) (lf 3424537) (lf 139651399532616))) (node (node (node (lf 82209907429036952849072136) (lf 141300532297778) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228243487) (lf 663585) (lf 3514795)) (node (node (lf 119857371906203) (lf 78068681310222) (lf 119857371906203) (lf 119857371906203)) (lf 14027399305) (lf 139104933028053) (lf 113259898847256)) (node (node (lf 4094009381) (lf 1098960780236013590) (lf 4094009381) (lf 4094009381)) (lf 51132995625029) (lf 2089087) (lf 100067235512366)) (node (node (lf 135252682408119) (lf 1108015258624950310) (lf 135252682408119) (lf 135252682408119)) (lf 104576584825608357357961242) (lf 3490079) (lf 131955757547606)))) (node (node (node (node (lf 4764917767) (lf 7822338307344378200092) (lf 4764917767) (lf 4764917767)) (node (lf 12416524441) (lf 1108019656671526962) (lf 12416524441) (lf 12416524441)) (lf 6241869901) (lf 3277107)) (node (node (lf 14228553884) (lf 9002650693891923230728) (lf 14228553884) (lf 14228553884)) (lf 1564849) (lf 16711753897) (lf 3244411)) (node (node (lf 105014032031895) (lf 9224263827654508593166) (lf 105014032031895) (lf 105014032031895)) (lf 15906480325) (lf 139654621749430) (lf 136349911810076)) (node (node (lf 3288719401) (lf 84669777723418) (lf 3288719401) (lf 3288719401)) (lf 103367511432038939215151126) (lf 2105597) (lf 138550545711156))) (node (node (node (lf 221195) (lf 88520215789582) (lf 221195) (lf 221195)) (lf 137451705688218) (lf 16980353181) (lf 3424585)) (node (node (lf 117659959230615) (lf 74770146443272) (lf 117659959230615) (lf 117659959230615)) (lf 1459212463857246212) (lf 138554573168812) (lf 83572547584016)) (node (node (lf 1319069) (lf 891795194289356822) (lf 1319069) (lf 1319069)) (lf 5436465225) (lf 69827377979483) (lf 136350046027806)) (node (node (lf 11879653521) (lf 137447141064740) (lf 11879653521) (lf 11879653521)) (lf 9076798002144061571222) (lf 3211535) (lf 116560715481146))) (node (node (node (lf 81605370723245044522893318) (lf 17247879204) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 12685058221) (lf 14967070879) (lf 3359063)) (node (node (lf 50031738724379) (lf 7231799294908138962958) (lf 50031738724379) (lf 50031738724379)) (lf 99135164195684672269221896) (lf 16175177937) (lf 138548129792016)) (node (node (lf 10920724719606218129416) (lf 1098960780235522070) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 14027399313) (lf 114852675792889672658419804) (lf 139649252048936)) (node (node (lf 31339772796951) (lf 135247849472038) (lf 31339772796951) (lf 31339772796951)) (lf 14564384969) (lf 3244315) (lf 116562057658446))) (node (node (node (lf 14026940559) (lf 141303753916466) (lf 14026940559) (lf 14026940559)) (lf 12819325103) (lf 1827025) (lf 3441009)) (node (node (lf 1279055281669775386) (lf 882783596853903374) (lf 1279055281669775386) (lf 1279055281669775386)) (lf 1687756) (lf 138555110105300) (lf 131951596797976)) (node (node (lf 129754989985965) (lf 9224480004834669281302) (lf 129754989985965) (lf 129754989985965)) (lf 14564368595) (lf 115457138711704186097745982) (lf 113261375242286)) (node (node (lf 3825655861) (lf 1108019656671526950) (lf 3825655861) (lf 3825655861)) (lf 16846135515) (lf 3260709) (lf 131956025983066)))) (node (node (node (node (lf 40133852274697) (lf 7896017198347805163550) (lf 40133852274697) (lf 40133852274697)) (node (lf 1531963) (lf 9224480030123436720196) (lf 1531963) (lf 1531963)) (lf 6241820701) (lf 3359031)) (node (node (lf 47832447000599) (lf 675614714251886600) (lf 47832447000599) (lf 47832447000599)) (lf 1548449) (lf 16644636840) (lf 3416479)) (node (node (lf 122608365592731) (lf 1098956382189502478) (lf 122608365592731) (lf 122608365592731)) (lf 12322848423588720590862) (lf 113643749955258445950812216) (lf 94568603549726)) (node (node (lf 3288702993) (lf 891797395997245466) (lf 3288702993) (lf 3288702993)) (lf 119311441748119) (lf 3195139) (lf 112162400469046))) (node (node (node (lf 13758734493) (lf 78073983516686) (lf 13758734493) (lf 13758734493)) (lf 4094124061) (lf 6376087631) (lf 3440973)) (node (node (lf 10330573028833030774806) (lf 1107960283042988040) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 14228750533) (lf 69826572574799) (lf 95667175669776)) (node (node (lf 29139809902597) (lf 82466727837718) (lf 29139809902597) (lf 29139809902597)) (lf 7583965261) (lf 1702428837122097210) (lf 98967321215016)) (node (node (lf 168228903354419) (lf 137447141163044) (lf 168228903354419) (lf 168228903354419)) (lf 1777753) (lf 3457297) (lf 136351925076026))) (node (node (node (lf 113811198828687) (lf 108862456250406) (lf 113811198828687) (lf 113811198828687)) (lf 16980091053) (lf 17114587343) (lf 3391835)) (node (node (lf 50031738707979) (lf 693632410356760590) (lf 50031738707979) (lf 50031738707979)) (lf 110514274869385) (lf 1153054011597390000) (lf 92369177608216)) (node (node (lf 3959808045) (lf 9076680872263355498518) (lf 3959808045) (lf 3959808045)) (lf 185823237144659) (lf 114852675792886373586534460) (lf 113261241024556)) (node (node (lf 30239992635415) (lf 945864778902454310) (lf 30239992635415) (lf 30239992635415)) (lf 16711885013) (lf 3375389) (lf 138552290541646))) (node (node (node (lf 11879456905) (lf 1107994370789785670) (lf 11879456905) (lf 11879456905)) (lf 12819292319) (lf 2105565) (lf 3539313)) (node (node (lf 12684861595) (lf 78072707858446) (lf 12684861595) (lf 12684861595)) (lf 1495254456089575501) (lf 2023543) (lf 86871887822876)) (node (node (lf 7449485359) (lf 84669777608730) (lf 7449485359) (lf 7449485359)) (lf 14832804037) (lf 140204578693311) (lf 131953073193006)) (node (node (lf 3825639465) (lf 107759522054194) (lf 3825639465) (lf 3825639465)) (lf 138003676356819) (lf 3309863) (lf 136355548954736))))))
set_option maxRecDepth 524288 in
private def p20913 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c40024acf82ee1daa55ac1ef1543083405a4a9d83060592530c0a70b8a169251fc5a70c3206fa116c22d045e0aaa425c3e701291a1e343869d0ab51aae33386108d3f001c0a14693801a169a345c25f0ad91a160df8681947e051a317c2250c5d19ee1af8a4d056d19ce07e80f08b8706fc2e180a68ce30f4442545d3883e174a2d9c5910b650b5e19e82d68cdf04c455a430188360c02335c5931541198e0978a9c8c43084453045238b22148a290c5910a4103e609780f881ef04bc07b45758b1a15d22bbc58d0aed15ce2c6857280d704cc035451f8b22147a2acc58f0ab101c60998070899f164c26744d58b261352061c131018502f609880bc817f04c405f40c1826203022adc58f0ab5157e2c7855e8aaf163c2ab455d8b1e1572268c59309a117be33785ee8b5718842d5461b8c42186a2eec6210bb9172631085c88bb7198c2ed45c78cc6171a322c67b0c89190633d86408cb71a2c32d46558d16195231bc68b0c6d197e34f865e8c7b1a7c31e465d8d5619722ecc6730bb119a634286708ccf1a4c34044718cd611c2332c66908e118ae33384708b3b199423842918c560a42002c59d000916ae2d580048b3f167c002410d825a0432087c12d021d0446096811080df04cc0374113825a044a55ec45d15792b162ca8ac489eb165c27a4ac18b2e2b02559c247156501b6099806c9523164c5484a7b87ba29ea042c13b010904ae09a812a824f04d409344df8b36137a2b6c5970ad9162e2ca858a8a6716642994125826a0492094c135025116262ca85888b0f16542c345858b2a16122c1c5950b0515ae2cb856a8ad3165c2b445678b2e159a561c13b1585189e0aa82910c4e180634586008c5f070c30581668c47188c148462d852218bc3164617838605a4305c60b0c2d2b3608a8062954f01cc022419180e601820c6c18d052e06422dcc0330b7116962d280049113165c2ca854c905b121c4444827954e166c2cb88270a7220b2565c5970b2a103c2a5440b88160bea34bc5410d2e0d8a564c1150171183e30785410c421a62563c11500cd28e629e853b0c5116e6083801100ae001451c85b89097030c16c85d590961752562c4550b152b0e1ac81bb01092b06130856a957f0d3c214848289a7164c2694abd827202b409544f589ea10c42b4446d88da119c04e8ab5021e2aee2f385ca95730f5c22c834909052ade2488493005d0c06156833d060129162388a4502250b5e1e482ad05ad2ad61e3809d017d03ee099842301f52ace2c7841d09d2157a2dfc4710b7e02fa43cc02500c121361c281d10129212e317863a8d1f19f42e0c66f0b8101b60d3834500d918a62cb8595101116ce098820707a616cc05f45e58cde17922f8c6290456089443c45b58b6a17c2314c84d044e212a2f0c62909a9174e1e5812f040e030c2f080f88b67174c2d9868f0a452ac61268425155f04bc07d46038cf6180a556c2910182189c2e7c68b0b9d2aae3138290950b2a141484aa98262030c03885cf0d1616f230fc6ab0c3d2a9e2cd859510052a963478aa38cde174a550c19b09a92a7e0578a5a953b093407d4a458bce19922dfc5cf0d1619a22d8c5b10b7d19d633a85e78d56179a30ec5990b2e165428a851709f20e1c0e981c506be29140df41cd8c3a073254dc0c5016d2a6604684f6952f2a341594a9585da0aea546ca8d028917862f0869f0b9919e62d886788c731a3433d86388c0b16d43024a93825e1094126855f0d4a16cc2f280fa9523069c1a284d48d3b1a7c34e4a8f8b5a051a546c5f90c67198c319461d8c3a1a2c350488794ae1a1a432c887030a2192545c227148d19361b180050c9a19cc2d24a898b2a117c2414a8783620572542ca750c4d29ee1a78a7a94e311c4538837494f311c453c8574950711c452c8a798d521992216c137085a29e20c7c27d031d1a2613e851a8b5f0a4431385af0d121482540c13704a609d41554a7f85460a540c44a7d849e08c253dc2b905e529e6229848294df0d242298a6f09060bd41ee82be94ef06ac0ae4a6f884e10a415f46258c4a0a420c7c1ab031d290e5378290902b16342c88814904316342c888208b87290c2e14a758b5e1a22539c29702b929c633386538d3e194a336c5b30cda11c2537c6230d531aac3544a6d87ba025234ac6950b8529ae1b08a6981c6192c2ebc6850bad299e345861c94cb095c0e84a638422023a530c25703620aaa52fc18713a5297613a82308bf70d8c2fd85c28c1719cc30540cf82720f940674a5b8272033a2bcc58d088e15e252cc58d0af1295e34f85e094ab164c2698629852219e433d86288d2f192c341c6850d2d195e35586568c9f19d4321c6ab0c8516a632784ed0b521a0a2e2c6730b89294e01b8609146516862d0800494a300d40c181688c1318342d3c0050b52169a2dbc6950b6d17ee34a86488b47002c30481430b4617d22d6c5ad0bf5293e18582be8c0f17cc3034a4d8c62191a51ac005146a051a525c1c1148a0d82524c6630c9d291e1b181c3148b193c331861894871a543094a418b32165415282990a2a145c1d581ec947f18442f9c6930be528f60e581c0947719cc30b4a398d0a168251bc00b028518c63498630875316642ca83a90a2928d62f986930b39215e0b88856946700dc0b448838d0a18222fec6950bf9218e441818510c5) (ReplayFast.packedGroup 6 0x2cf405281c296e72b142a648d585a62b42000c2250001209613a8236903f0c1c5b9481d82d61a12408c2e100590b9617282cc8c430bec59c8620901f209440e809d101d2036406881f01362042468c8d5044a2342406c0a3013e2032591c103012d17de0a28b230bed1aae14285888d2316d434845678ada29742a641758856159a0b9c17502e608da323c34d066118c622c83308aab0f542aa44ed8d5613b2253c1cb00160d7c2d486470be618c40a384a71629187630e88ec96f70b8c1d182cc8c3b1224478442f884e10bc17c455587b60252204c4090c3a155417d4b7985ce0b32592c1cb1649170e05d85c28c0f00dc1128aef147900060b886070001024e09c813701252dde30c83e90c660be45bac2fd16292dce18782a496e3072c11483ed14952dbe1f48b6e90df21bc17d4827802e0e3c59e882696df0bf417c4b4982622d22556c1311559178609985e08b5f04c42d74a79825a29e2338c1310ce12b6601b8ad88c3f066c30f4b6387a62d8a56ac42515a92db61c182bc94df0f4c53745f188a217c25a1c27f168518a61438628949b0a1c526451187b214422b5c4330ad52b0621b8ac096d70a5c15181ec85ff106c17f4b69835206225b3c19b09a5187e26184d283cf03040f3861f0b952d9622a858896c7081c2904b618b9e03025afc67909a92ab61e982071559157e212855e96bb173c05f45e1834e0d142f04b5b844a07843cd45a9839616a41af465d86220be22efc65d0bbd2d6609d8137008114ee20c853b07e12d5e292849896ab149424d45af840e0f4c2d74b35889e2cd2343c6870a452d4e1488aa3017d2d46286858a969f034c39946658cca2d3632d83969697188c30f81e69693026c0fd8ad702252b660c28ad8968f28e41524a9d806a2a725a2c4510769216643a81cb10b12d0e058845d024d2d060188084967f00cc2d5430986120be2000c1710002059a59ec0370b552cee1668349059d181e303814694d32afc1f68a6896730be41a382fa966f15842a7462988c6161a16dc2db057915561a3855506d618a41b44b0788a60be2340c38f03be291a09ac13b026a0cac031400180021a040e04af78a4a13e2555c5cf15552bae227827302212b56126855a957f0fb41b14ab985ce0b2a546c03100560f5c1ab82a49517069c1a284d2877b118c2c543b9877a11d41dc4a81809609bc0894a6f840e147a526c463025529061f6836094730f741ea82cc929b0d7c52682b491130a0422d85130b1513d612d84f4910b0cac17b487d86ae127243bc28708c604a2439c2810b1121c6272895690cb0a14432486f85960b3c416c451105921ae22f858890cb117c2c5486388a611641b5485788120daa416c3d708f120a60d88251046d209e328835e904700d42d5476988ba0492314c3d50c431164152461d88120be2288c51115d517c61ea8365076d166e22d82810a26161a2ccc30905ed15ae12f84b30ad5165e1eb83e5016d165618b82ba8aab10a42178368898b011c02181b30109120e4a8837112990a6614c8af688ff0a6456a43f585320fd2116c299045911e614c8abe885b0a6455c43a9853229ba164c29908590aae14c862085530a6454042a58532120a11bc299055508d611a8293046d0a66444829885430fa417c4299960e0a9441682a1053221c41198227160e0aa414c818b10ca1dc2152c2a5105a2c1c2cb859505520a8414c823310ae05dc3ae876b0a721da2152c82d160e166c2cb82a905420a641528a3902ee08cc3ae87bd094a1f02152c82d054a1554314857105420a6411985990b2a0ea411388770a2a166c2cc8487097a131443782c9104d0ea62aa86290b36165c25e8828854b16642ca82a50a2a0ea2152c2a507531224242886a854b0e1c41685990b2a145c0e982a510e62a2c44283a9090e21f2152c5990b2a145c15082990466165c23f847905520a9427b84f906da062c52081ed0162187442d84110be2208a42dc08d01d91876520818510c6187442d488180162a3415a482d905a22042cd859909320b9c15482a502ba126a53cc44f04e629e259ac2730aed2cce1b8867a96631aa42bb4b2f8a9603ac2a64b2d80e600b2595c5e501f12ca610383d30a421a3626986790d192c9e1158168964b077c0df42b380160aca591ca3b037d2c8607e8046963f071458ec0fd012d2c6e07e80ee9633002c3044b17803e2aa258ac00b056d2b2e526835e91130a8414c8889159608c2589c60902d128de0a7816b146d183e3078168960f166c2cb8b0696231e1425f877e8b47168c0b34b0f8d3a18aa586ca910d1e01b2164c2c909312c2e33c86b096130c4417b4b07862212d2582c28302512c0e13e8b01841a07ba56cc22515b12bfe120855b0c4b1a743124afd84f208c257dc40d06d52be6206855095ef095c0d482aa82cb18240b24adf87222b7a521ca430aed2bd61af82d1070e0b32579c009001a1682578c1c315df28ec2d24aed8a9e15341408ac495d7083c2994ae983c6070a16fc2df059907ce3d281f183e60a540f84ae783c2227a56ec48d15b90ffe0bb871e87eb0fd41ff848295cb01d40204ad195a20aca571c35109bd2b861a584de95bf079400a80a88d3f054c34f4add891612144f14adb8d2a02a256cc1e10c2d2b5e2f7829085bb0b741664ad5857a0aec1ea842f09052b4e1ec853295a3)) (q (ReplayFast.packedGroup 6 0x2c24389b281b3000406c8037104e08945c2836d0c322fb2114c1c501bf02ec04a40d980022fe41b888268003000404c81f101b2002c12480df03c612340688099026a2ee415b88ec81bf002c4da800b17e10366000822907ee03641c881e317b604d45c540d9872200542e385c50c322ba406c80df0bf50fde5788225006e0fdc1f4813505f6240c18d85b913e50fde2ec8af312062f2445f42b7820e1c92150c371164a186c19540d9802a2b7c06c85c4845300041244109802a28fa000c0010211038e55c82e717b900061148bad07ee12ec09a800b01c60db45e98697038a158401b82250002070447e8aee81c70ad42ee861b006e089415b8b3d05fa0a8407143f787ee12ee25d8489109e2eea25dc85517750fde0688099026a2ee41ad800b07ee0dc40c68af113e22e3c08381870e410fde00582b50a7e2cfc57882b705fa2212114cb9f0452002c1fb836d17a61a5c0e2856115e200044f043f7801608a4292809906b612ec57882b710be278417e862f05ee0be40e98bdd07ee10b428c44bb8a4a158434b8af7038a12ec0e985170a3215ec1ea83b48977002c0df86850c3205ac3198b750975150622c851a856f0adc33d8b7d0c6914fe112842b8396292c5bb8a3c8657194431a8b6e8453175c1b882291362072c1128ba914962f7c4f04229802a2e7c0058606821310ac08489f515e2002c4e34109885608a41f684ff06560db41b8836f0a8214fc11489f103be00dc30b810903060e1c5f0891e8a8314fc512432b84520fb452086510c36070c0ef89e30a8223fc1958ab9117600dc55f454184520fb4019886e885710ac1b683710a8203441ad86830d3226dc019801113f2002c32549f98b4a28ec4fc49b78912241234cc32b17222f822a0c541085514fe5e98697038a154c0e086990a7d1506114848907da0db404c8bd9070e1504460c52517a6146428a8209178915061b8835b13ca2de45f088bd171e00240198af2885715042154683891227a2325c489136d15061c384890a8227a45bc88c100122df415a454187da08a4520864b11061a0c2a084c7164d270e4f489c3164a28a2215c48901a20d6c5d085f516e20bf417c82f708a61044217842b0d2d2e862448bd9136d2dc61af8651001617d459f82fd110a2dc45e089e8910b27944428900929b158425d46138016253206dc017071e078c2e28ba101be036c3098ae89743005c1c78ba106c52ffe1ea851897fb127c0dc84de97bf0fa432e49f9806e089457885c5038227e45ef89fa97f3123c5fc4bfb8246018a5fcc48713e12afe0048af28d2f149427b45d7944a12244f2424995ba279c085c489091a289a084c03707da08ac55f8a690d2e192c084810b0bae220c52c80e102ce1ab41248a57155d2fde4f3848713e52fd62b084b48b8f00542e385a68c1f116c2c145718ae2183a2e3c3910b8d2fce10581ee976f0a1c2c545c78b8e29245db4bf1891227122e2c39103c6169432685c5147602a406e8ae885cb0e8c1724bc38ac22f0c59b4bef8ac213f25dcc769024a0ca4167469380121a4a47ec015002223f231cc0150c712bc600a8af095e7003457985a50c9a175c51d8bb897db2f7c0e04beb842e296a186c32306520a9418683f905f12fa632b839896e30dc45b846098026089c01a8608895306cc5c441438952050a593c037164d2f9e22d8588979b12245164bc7978e2f344d64be583c62efa5f1c1df03c627b25f0c32b059d2ede5db8ade97b700cc008810717b61692317c171006e18ba54ec03515392f7e0e28bd28bb300cc00881070bb216925d8cbb10a292f762928b57093e06e45704bdb8b8a02a25ecc22b07da2afc34b864b1106131c5194bd794b22f5608985b58b6a1ad25e9c52509f52f461c38b7911652f3e2928514979b12344c44bcb844e26325e4c32b15712f1e24484851315038e07180a103852f1614081ec975f146428a8baf059d2f0e2a5827b0b152f064428904977f24bc0ef898a953b004c54e4a51850a21aa304c60914a128fe0ef8a3e95e300dc112863983be2bc218cc5210c720b6218ac315063116e60c385b8865f0cbc19382a4977b0a5c0bb4a15881e0be24ecc9d90912285254ec5a7153905960b8816497772e3420183f717290596008818702c92ee607180a3038517662ec80e2971b0bec5c682f894d709f40c4486f820e29aa09ac13510dd0ad632886350569270624489c096df2c545b78360967f004459f4bb781b60d8a5dac17115952ece0088822976314645d7c28110d52eb617183a1059921be442832b10dd2eae13c812696670e3c5994ba982e2182e1128acb0c1628f25d3ca4d0aa12b2e01b8aca974b2d8c55280c0974711840934adb881e0bea54ec60d1539184e56d8612959708940b345f595962c520a3c161028d129e1b884a6895317d42544ba18c92291c34a80d901512e7e4e0848913611a6630d8698973b06b411b4887910e2d8a5cdc5530a952e66141812695eb11cc23d83b486330c6415242b595ea0ad25cbc0fd01212e5640f82a506460bda5c9c1b5037601125c8c2fb05ee11442148410971f24041b888fa971b0ca440f4b8b890a23fa5c4c25702ed2e1e0e8825901212e1600b85a69707093c0e8466982060242255c147095617d633485f491030b4c4404b81862a02040224b7f8206011a5bec2250c36) (q (ReplayFast.packedGroup 6 0x172413f807f041a171605581ec80ff04c4099807f00e61ada03fc5c90bba171401c807f026229ac2f9c6e90bc31b840af86e28bbb04c409986b68b9303f42e445d784fa2e720e7c6a114ce073a2e4c12d0bae171c2e4871f004a021c062820d0e461c745b5813d0552212442882250e4d176612982308baf00e42e4c133025a1aea2e3c12d02621b722e2c0e504a629722e1c20d153d16de5ac82a5103e2dfa2d6c209104916ae1bc836906ce2f4c22882c9077516a6406880e8b432d1c19843f9885e0fe22cfc989020e251a1dbc3b9076e0f5c165453f80c22e8c03244bb8476129a255c5051279129e0ff86228873118402d8124885709f40d78236880b12e425a825f086215a21fcc3d50c410fde21383d508a20a921b1c34d059505960b282bc86570d4424c431b86920c361a584988593212c27d42b5820610e2150c49f045312640dc815c83e709fc0f741dd96722a2417d41d7846a08cc13c80ee82d3116c2a84165857e20b41b441618422085424f414d84b607420a3c0ed08ae03c20a2c30b057504e60c1818713d5042e3bf8759094a1e0a006c2271495000e2478003001627040008003001600242468489138a22cc42a897f16f20e84006401183be0054008410995760442001c48f0005038e1358b4881bf164c2f040a98b1a29e2053c58f15250296247810a80af0ce430f40038006015c09a800103be0264244861d12fe060c01a86090c2e271c10f840f174e03ca02bc003173d003606f84051719000e001805703be054c2fb81c5000204d4244800d006a029415a836d163a239a006c15303be003434986390bf217fc34f815f0299015e0ef800302a617dc0e2800d0002015c24480a5133e0b2419540a58b5a186c34f81610385015e15085ab02120cac0e2848902160db45e98a24802300d42cf81090bfa060c0a6813d1539001607e80ec800700040018005014a26c44768979115e004401a8bb315722de44d9859f0b42194418d8387030e16dc441836302d2015c1f4821f020a03ca052c0050006000404c81df173e02942448bd10a7d029601a88df111e20dc55c8329031a23c406f8185175a024e0f8876e800b000c0008005012602941c382cf059a0ca45bc82e3115620c406f40a58126029c0f18b8b002200d42d384bb14c218641b680a4814f02a4000835b014e004401a864d07d20be417e8ad105a2038c09c813b005a20c2071c0350cba2e345d689ef02ca27ca054c001056a184c2fa8bb305a20bf4470883912060b2c16682f907420ca405440a791c220e45c788911206038c55c8b7907420c32049c00101260e1c16782cd0652029c01a8b7905c6223441780df971a02a61fc8b94814f18e4244822716f20b8c4198bbb1199024e15081df002a12ec1b681df012607140848685006a05c40b08a4709120fa432e891c8127077c04c835b01be00d4049818d014e0fa417d8b8d06522eb417181f1059a1dbc0548185123d029e1b180a70ca1037e0ef801501be2982054cbd309f614b41db40a783be00542e4861b014e029611481be800b0004052885d10c223e44c38011006a208c00285a7065617cc30c836d07ee075c0ee8b1d038a28d40a2816d02de189a052c001002a077c15080a5070e0e44054832b06da02640a380351226230448a41478132051c58f8108828f268446089a28153000430d81c3043e208c11388e50152245a052c1df002a000425d836d014a00d40a388e4814b077c00a80a4828f03f458e8091038a170a052c10904522982001c13500062e7c1c88387026a02640f989e7014a0db41b888c113c902961c889e70002261c1c3832b0b5a186c1fb81d3014a14642d5852513ca072c0a3842a87ef070c10f82270ce6103c4f442c986da2c720f9c2a103be0e441c38135000202640f9832b06da0d742d488c103e221fc46489a30f4e01cc07e84050592010a0f9c2a103be04d400080990c3606fc0e181c5043e089c24481f3133e0fdc0548a2a87ef149428a8519050207b4106835f81fa023a0f9c9a1138602a620786728007129c0018135000207cc4be89b110a622c40ef80a906be0d8c1b683e905f60be407e832d05930244066881e815301cc32486510d2a186c05480a70386041405d821f00c603b459680f3064a0bc416441f3826a00041ad81f3130e22e41fb84ab13ca0dc40e5842b0656058454741f3800604d4000809906b6077c15084bb06da16a40f981df17a60714342817102c2291c24483e90cba288a2d4c9a1118e01cc07e8b1d0082071440e44bb8656184c2fa85c90c360cf405381bf040219c2253c135173e04d4000835b0976261c45c83f700e612ac4f28371094e16a42fa85c513c2154c17e8ab7096912ae03981350a4a17141b68bd30d2e07142a980fd0086010417e831102d612ac4f045c58656184c2fa85ad05a20bf424f8a37154d12ee00a81df021216ac53081c5065602ec25d45b9880a0bea0f9c3b903e514fe00a81df021216ac53081c50ca202ec1af84bb86da02521fbc099077207c44f381e30f490ade0c1861681b7094411840d98ac2152a00bca5b01290006000848f01b2005c005848b1369005e06c8001091e005c1c780db006e209c1128b850c9a0db41b8860d0c320fb44fb81c113f6071427e856113de2ed44da4249844a070430a88831595036600080d9091e) (ReplayFast.packedGroup 6 0xb3c05b86cf013e223428586d908aa118c1b58063105229fc0a488ae91770eb416748318476091c3e047938546217c00d8085052a20c43c5c45705f51a1e00d885f0a8201b410a820f04360a8c372868700461b043c5808507c60a7c45d84910f2522ee3c686e50f0e0a8c14a8833016e1e4404f818b0eda052426189468ceb19d4089483385460a5441948b38d821e343b680650292013c44848af8dc6007435f485f8432231c24e884b86a20bda39fc8b7117a072c45745418a5e01b410c8215041e086c15182950e7e217c29585410e92212c23b88c10c5e062c2c5873d0eae132c453c8b3114e230a425c2190a8214ac29788cb10be086c36f82150e7e083c3a0806d03ea0a8c14f884b092222ec3a887490dbe1d0422d845d0eae02cc38e84bf013625544a381e11119212e21d86df0e8200c43a2884b07a2116c22e80c30eae1c7444d85cb04da026c5a085e70092044a2a0c8cb042a086439f852f041e086c46485409197217c10a82190e7e14bc107821b07b20f8c018884a91930d24458c34b0939229e0e588ca91371af401587490dbe1d04059871d00c6026c445c04d1115212e36f80b71096221644d889f0396229a42fc21904361b7c4588885118e12743a2835910bd231e1a782f6918311dc36f8741052a02dc3a6884b111a142c2c58756916314c410a82190e7e086c36f820f0e8214bc036829f0a8214ac45888bb859e02dc3a6884b111a142c3ab845506d620a40f088b9929e0e344a848b18a6214bc29582190436083c10a873f0a821d24036829f0dbe1d04151829508ba116c059871d0eae026c458874509221d4425f897112aa07844a348b180360b4400f849d0d7a20c4561454180da0a7c15585410dbe1d04036829f0556118422c8757016620e43a688ab8a1622364ac893d039625d2442c34d0692220635e887f803e1d12437c1e303be22fa433c7c506ae1b2a430c0210dd5217e00f86bc90bb007401186c690ab116c2a5485381a6249a428c73d027a1d62427c74100461e72425c741013e1d3241cc8390f4a026c398484981660b2c15d86e70dd61bb437886f30dde1b7415682c10146256a41cc09d013e1c9241bc7090e220b04386483388ba20c60c58066905f017453f482d852a062a414c94312960e344a248278dbe052437148258eb600e438242238446113c11282270b6b043c2da85749047164c0d28622903f112422787f4903b0efc1f083e70f461eac273c4e70406147a408c2751601203e167880c8d331a644b2480d891e28222f0c23504ee17823fbc27703151e5e2da8a588e270ddc1b346e1841a0a040f746d18f4a0b043ce46a187ba0f5c1b3469f816a2c0c05c4699891e252a34ac36708a20da2349c94b091225c2343c01f003a1e2c24b873e8d0b0d340214683900a1fa427387968cf71eec06a872686570d3c1954673819a0242334c3e5042e08a2255c0b70fce1f8c37887a3013e12aa32ac7dd05821f2a2eec5dd025118fe12a82328bf71f0c26587708bc718a414383ab024d01b6217806c8b6f17ec4df8225130512be12884ae80db01b4591456584561eea257c043036605da23ec60d0bb6038223dc217008e010c0d8843f804a057221bc315096910d612f84af036a05da219c1a9031501b6036847d08f611cc2db4413849e075a16bc2c105ad0dd62718686861f2cac14842b58e1e0ab4385410380520572036c10300da10cc21b85650951040e2178a65042619a2036c42f00da0fa418782b480db01b4081843508521c4a081c42f09ee1384209810309521c3c38584a1096a12441ba870880db10bc27b84e1082603d403687fb0fd210a43e984a9094212d424887cd06eb0f24156830106ea195431f406d81ea095c23980a7156212842f185e5171216c435284a9052e06cc0d481b515aa10a4368877d0fee14d403682330092012c07881290e65105e0a98742866b10fc19a84168953010c25480468c9b09e453e464b834e01ba324c2cf1676114c14f4647822a02d22f0c0ef04a608ca23fc0c501690e0622c82bb068e11fa0b2c46100b60d3421c812905260a5414b827f010a059454d43639352089c4c94165869a02140b2864685c30b8437485b30f7d0b8617085e102be16cc3b34165818a0594081808f01220e040e842e18dc616cc3c04165818a0e8c14f82e106c6204209bc367026e05922ebc1370bad0dfe09b837e8bf304dc2fc442b826e10aa1fcc13707f1077609b81dc8c4304dc31043f7826e0fda2d6c1370b59168609b85a0862b04dc18a432f826e0cba204c137081118d609b881e82e704dc0b9462f826e2a32313c1371059187e09b8828853304dc14c447f826e11fa1fac13707e908b609b822c88f304dc23c442d826e10b21d4c13707510aae09b8a88854b04dc155429f826e0a9211bc137046d04ee36181490d7d04de09d813716b20a7c021461d86e22202309c0ef04610a9e0ae849c853f0a7c153831102ed003e00788d486ff0dec1bf82a48c0f0f7c42545ff87be0d9a2fec3db07c20d9a2fdc22b044e25ea2fcc3d508620a922eec27f016e04922e4c0b7024d134e28c8586882f105c315846f8cbe0fc216cc2c105b111ae1608320851711bc147828b08d612fc2698b0b0aed17160c1886680ff171403f812d025e1bfa2e2c5c9041a09fc2e245c980fe04bc09886da80ff)))) (q (q (ReplayFast.packedGroup 6 0x6d411682370a9e15342bf83fb09ae192a44fc42908a20a7a44cc39103ca1e9244bc8e111ea234c00088f6910320e444080c3113e22a444c88a515b2227226cc561096e13dc5f78215112e036459b827b049e136244bc06d129a158425b835109ee14b4201829e8af3142c44b8578935301b414f44d989b208da4d0cb6307a6267e55280be93270894276c1cb09da28f21bfc2bf05760d241bf407380e614fa4c1c1ab04fa062a48ac0fd008120ae0318b9900c9206e357865b073115e6285857890330b040268914902f206c40b841d083e206240bc81b102e1094415481b88361084211881a8cdb04cc336443189de10c41c244f184b613c244dc7990f1a1c8c3b6868f84de1a3a440c0bb1102226a33ec3370b1a112c1804667867a106c33e46418b1a290a180c41b079211c4320830089d7199c275457984da15e244bc897072d25fe2c68267166212ea43dc4470b1a09b4285887b150513c610a84f103a125f6139857492f70bdc201815492f311dc24083b492b7116c06c494586a20a7a48bc303053d244e229845700cd23f61a4835700c5100619282f687032dec14f42198802086216fc2df07020b2a47cc06d059a2cec2cb829e91cb2b0c04288d586a612e2465c4571196104402f842905ed23360d48b0902ed232e22b8b04884f0b3c59d8453084e28e414f48c9833a090c14848c583f6027c05f48c384ee187a2d6c24f0b5923062298347053d073e27481cf156522f61ef8bfe862f0c5c54a48b385260a740c448ab86d20d9c1f9839d053d00ce0198107071e29a2453c20903de0a4c0e848978cb61aba0f4c02103d21462449c2ef0059223e5c38094910b0a7415181d090c30b4c0a98a9690bf0fe41b4485d80f6018a428c2cf16760aaa295c2870a551806223860087a3111c1e848338bce043a417c0ab02551e4e0dc820b046d1cfe25084de8def163c1328afe8d830d0c2f246b7804e033a1d3c337074d16fe098841f0b7d1a3e227805509962f5a33ac21702b9193e02b805504de19d2190c3390986015c32783208b7b0b341984309850a161a146ca8b0d1e0c22060c5bd0b62173c238828d018119fe1bc83668abf09342af433f8b1a130419f8a828cfb0f241568a7085d30ba415e46778a520a7a2b1c29d052616242b184de8c9714b414f460584ca0442301c4ad09bd180628085748be713bc299420f8536083a2f2c04b0b53066403744e7813607ec06043cb8796139a2a0c12d067601342a0459986ba10f43324541889a291210dc21b07ce296a298c279025514be055852b88c6049a268c34f053d11ae1f3821b0a650f46285857487530cfc26843a7888a11aa197c50d15a50c261a2864a85db027406042e78686080458b4219874e0daa107c29d02b9055e09c88fa8277166418483a90b29008610c8215041e086c2978541004204ec23b847508a6118422f8459104e0dac0ab82ed0dce213c24882e685db146c17688390dba028c37942ed85da0cbc00e86e50dfa22ac379432f8db21b3c45586c085db006c03682a3105e021419782ed02a6052449e87850a161dea176c829126624fc4a481cb0f210b9e00d851b00da0a8c37387af0f4a1ea441c801d0d8620bc042876f065e130441481531275055e09d84750a5e083c010845f08b2146c229836b0436209c2308219042a055c01882ed1065055e0ab81a30e7e16a444e41578dce1e1c41c888482ab0f8c1a4829e8277008403682190a62232414f40c390ba218435b40218042217c2a0806d04320854107821b03ea14c4295829f0276209c0aa82e7092200c40d186e70f0e1e741e8808f018603d42e888250c0604f40ce81568347068c57388a885cf04ec10d820f042a08642978541004205540fa829b05460a54036818b0f260b9c0a4877f034a0ce42f281570c0219dc26a84a10ada05dc08545e582921db44288039011d0b9e3c387a90ede069402b867d0cfe17943028157027a1d6c01e88250f3e09142118aae82ab00842a0852f04320854107821b03ea0a8c14a82e70f0e1e8439f803109221ea40d281550c0219dc02b818b0edd0b9e09d885f00da14c414f852b004214bc10c8215041e086c14d82a3052a1bdc01882ed05ce17cc22882fa91171ddc3ed84c10fc117ce0c5806d053e223c413888b10660fd4119808f007217cc41c8add129520ce0368832911701b4445488f80da117422b888b86d620ce1c28094904f02cc22e80b68def021445b886f113a048c059413b90be01b4298829f0a5600842a0852f04320854107821b005604ec45b873f0f0e22cc4378a7f17f6227209dc8bd0275068e43781e5118904ee2a0820f14fe04ec107854114fe1e4c10d82190d0e00ac42f806d0a620a7c010852f042a07d419d86f70922068c3c3876f009e225c44781cb1125068e0d181490ee60f4455446f78f261bdc3bf81490f511e4e3d081490eed1bde37b87870ede130c45346f79166052445384bf0f0a116c23180b71072222c3904687904e1b9a010c85f0a8201b410c820f043614c414f87930d0e1b9c37786b700421bac24886f7117a29fc4138832917b0a8c14a818b00c920ce53f88af0986013c47f468790be01b4298829f0f261a1c2a0852f041e086c00e885d0d861b2c29584910da622f422d845d10661b6405986bb14fe12fc04d88af0292251a45ec01d0d86) (ReplayFast.packedGroup 6 0x1ae010881f00d6057400d849709260e1c0c7897d0d5e1ac435986370cf217bc0e787770f8a1f6c1a08b66839f073c3bd877307860cdc16c41cf839e015c3de418f903e1fd43f087850f9e200c02a832080d7207c09684f1031e1fd43e187e10f321d5c3c2823b03fe065c02a8339097618b414885e70c761704302811301a6027438d86fd0436022400d87eb00d61b64013803b0f9e0b5c3ea43399076122441f418f825a16344be86b30d5217bc0c781a500aa132c0e788f111fe24243c48743039205440e38622834b1db439e843b034a06743bf84350eb1073e02a84cb0c0a0894484418f8f6a1e343a48777032e12ea07bc10b0a8e145427880210a3613fc29a81ed013203dc0e7812d103e063c19c858d04e625f435986a90bde044c024818d1362226c1308237032610ec34787b509761d2221dc77109761cf219cc7c30f321c6c3ab8265047609840ff8339086a10ac18a43398fc204b440188230bce044c0248055031a1e120c7c1cf021614540108535031e1f0c38d8261046e06c40d583158ed60a2e0af8784831f207c28d802103da026427f806d04e625f435886b30cf217bc0898049031e26c413082370f26064c0db83870a4a15b425084cf0da601343ed41cf8a2a042c278802109fe14d439387310e761bfc396872304ce111c1308575046e1aa40e7871d036206ac38f815f0e41073e0c9858d04ce12ec099828b0d7606ec39a40f78a36145401081ed016a0264085854709e213fc29a80f5025e073c07b858d0876111c18a84690e4e099c2ba86a90672025a234c4ff0a6a09cc4be80d30d661ed42f7868f02261dc4024818c8673022c24b84910e461c7439a81a509750c5629a84ff013210ec22381cf059e0f24393823f04ce15d43568a5708fe03e4211841f0e5629ec39740f782161cec2a387c301a6099428d8515004207b404c87f50892043c2f48a570a8e1f0c11f80f6839f073c3fa873b0f861f843e7844904ca034c16083c3021e0e6432d85ea839f0ce421d81cf0f620c54394443b8e621ee418ac0d30791073e1e181cf0e4e1cb413382c1103615d20e7c3c3079225f406986af0f6a196c160839882171454010851b09fe01b429a854d0a9609d40f68099016a0f9c18a88c1039e119c21d833908d2042c3e687f30e721f7c1e182c1103625f2234c6ff0e220ce441b870912fa0f0c40d446781d2176219cc4670671042e0e7806d0a96145428d80210a9a09d40f680b507ce0c5446084ff0a6a109421d810b067311a4223844b06721f22085c5150a9a152c28d8275004207b405a83e7062a01b4460843b084a093409781cf0b1a026427f853508e60f24139897d0d5a1acc34e85ef0aba044c068823101b60a7402484a114d62b8c085849d0d1e012c0ae80250d9511ce398872d07f61ca221dc40308f1073e036854b0a2a146c010854d04ea07b405a83e7062a230404c84ff0fea1cec40487e1089204b42c7843b0462036c14e8239049e094c3b587990e3610941fd87cf069e040c1fa875703fe04f423981cf0fd60ae45e7838488e71294248880287f70f0c160833707f510ee2c7806d11821f8420380e908f20a7c38d87cf066610941e182c107f72fa42ce43c9903e09cc2da438791162c4426584c310050ce63ec872d0fc20f0c0544315979e1454010854d0a96146c13a831503da02d419c8089008d0ce628a851b0042153413a854b062a0ce4154804686730a74442823101d2025a18ac0db01d205cc25742b58842108c38c428f8cf6035c5a742578b2616443ff4215960e0cc2053c56117de13dc10a84d904ae0a3c0da8237067209ec06c80a708a60d2c036864a814f0a3c5f784d9036a158427b821504ae08dc19c85ad04f20e1c18a835916da09ec06c833b09621284270806d0072192c34b881708a2029c384870f0e061c3438d87050e220ad419b83c9099621ea053c12f014e1fa43e687df0fa619f440443878ac213dc248828e862b0c545f784d904ae158427b8215051e06d411b833904f612c4250849310161d1c3a4874b0e8a19f43ab43398ac20ce429684d713510cee14282770a990c562b084f717de085426c8257051e0fec25882cb0086021c059831507b20cec1dd869507710cee2b08696862b02cc0a7802f10921a5c44042a5912e23ea14cc45704f203ac094428f8ac212d427b852d0d2e11cc4ad8bef09b20a941478215094213843aa849d069e0a7c21d8339053200f403289b7062a1f7c40086d70f5a1e0c0278149098623fa19cc54f08aa153218ac535062a1a8c33c83390d962a443ed43398a6a0c543518679007e0cec0d2833886771c543f786d30fca04bc19d838686730ce426a43158aae157c01f870e854b14b42b084b5042a128427082a5007a0c5401f857f0a9a0a644e080a70e061ae438689bf0e2927063ef88010dae1e0c4dfc04f1619256e1a388c105560362147c56109ee14b414787558ac212d4036849d069e189c4ad829e851f158425084e10a6a1d243a687550e961d4419c8445070e155c1478b5f0d450c861608320901704b4099880a936f2bb44d9c27503dd0a6613b82988c570a1c0334387878218aa082c105070e20e405186e693631c6c381868f0e19155e20e85568c57163c20e862a8ae7113c5ea85728ccf113c333462b8c561a742ab447388e610a45e143fb8ac2)) (q (ReplayFast.packedGroup 6 0x5240c1875711ba06440ae418f927a09542b0823112da0a5c0b88ace82c7087c3fa836d103e24bc0878afb0bd217ac4b5869d14ea063c27081a709de058c40341a78a6a152c40480e915aa1c6a0c7c93d12ea223452584ed07d22e6a0a8c7c3037a089417f879880270db440f853512fa1ab43578a5714ea05444a5893d0792004c0ea82230a9a1ee42a9899312ea13bc3df8163878a147a0a8c36d0136028c0ef86f3136a022c3c881cb039227dc1bc838301122f8c4ee8711000217d421180f88027087c40f897d0d6617bc35785cf0d6a1634135812d129624f41e4811303aa034401b80490306004c07b80fb0eda22340e4862d070605b44af8b1902c503ee13b88b3046103de127808b046209dc3bd866f0dc5036602b85350e621cec07d81f10e4a09b41e886af0b9e036436e83c71189036602b873b01ee1cbc07d81a706721cc429a81f10e4a09b41e886b50a1616341f0808b0e4607dc0a881df04ce26d443489e703960724190818f0c5a152c06c819302da09541ff415183e21c940fb8845129624f40e4862d02f605b40a887210e3e1c7410b88c284cf1cc40f887250a16077c1c789b504ce072c1bc818e86731cc40f887250a16256441c86dd07c20c04504838f10ae099a180c06d16760b3c194829e834f1cc429a873b00ae03ec0f8872504da0f4435a850b01ee1cbc2c6854d0e4e0c0441c86dd01161c8c11d81f7037a21d44eb89bd0c5a064c0b681510e3e1c7421a8675004a1cd40d386ba864301b432443018e4e07c43928959037a089439182ff90b624ba07dc0f70e5e1cec2c68731088e015c29a80990d3e02e405a872103a608341f08271136615342a887270be60fa439b8501078a180435786b514ea196c1cb80fb13ae061450940fb86c2194430d81bf040608ec28f8859039618b40bd89b481ef1cec398805706da0d9c07d80f70aa21ccc1ae826703e20b5e55089b284cf1cc405c87250a16283c107c9ed03be25aa07dc73b0e62015c29a854d0e7203ec01089b301721c94136850b07a21ab4357869d0b9e083c27084e917061c8a107c9b30e4a1ce41e0836d031e13f456a86ff010e231436e40fb8e720db439884f70e6e138c28080fb031e204405c418f942e27dc0f8897503be1c9207dc0b50dba07c441c897481ef1cc41e0873b00ae14d42a3872704ce03dc39b85010c021ab43578a5714ea173c1e5872301f602d436e81f11072081c05f40fb810e1bfc11f841f155d03de39d85470e4e1cc402b802101f6142c07b872481f713c439185470e4e0db41b3873100ae03ec05c8725037a25645078839071e1b74504810b96f2086a07dc5470e4e008402b80f783e207bc34f80b505260a5c390846b0ac205dc0af871e80af14d427f851b0a2a0084085805701ee1cc439d84470b1a03ec39783c1031e151c39382670aea1acc294845300da230414f872b06660d3420d866d0d75063e1e0873b088e14d42a8873304aa09d4118841506ba07b406883ef01322d3433040fb81ee1cec398844700ae042c28a80210a3613fc07d855104aa09d411881ed01de022405a40fb87be1634278872300da14d42a3845311821c9c14f872b04ce08ec1a5834d0aea1cd435d86ad0d6a069c0998a570c5a03ec10086ff01121b7207bc0570a2a008428d806d01ee09f40f680b507ce063c2298155053e0d2c010849d08fe29da0c7c4ff0a361454010810b00ae03dc13e81ed016a0f9c16b820f013214d42a882550462034407783c9031d0b5e13e81ed013201b429a8333053e114c2a882550462175c21580d10792200c1a286d8841f146c28a802101ee09f40f68099025a042c27f8535041e154412a8231085603441e487f50ffa200c1e084150b261662107c5150a36008407b827d03da02d41f3805700da114c14f810d864a063207bc0570a2a042c010851b00da03dc149825503da154405a845307ce055414f834b093a031410740f7903e042c28a80210a3613fc29a80f70a8e09d411881ed01a203bc04c80b507921ff43c2826f021e17a432f83f1082a063a07bc0f70a2a042c02b881f025a008427f806d0a6a154422981550a520a7c460833306960d3415d885708620434292856d094212e4543801b05ae25f435686b10c7a16c433c830105fe1de42f286cc86031f44335877485af200c3e787d50fd6164c18041cf883e106c385410d903e04b43a187570e9a1cf43a2874b0ea21d1c13283c308360cfa07bc0570a2a008428d806d01ee02640f682750aa2114c086834b0ced043602b851500da146c01080f7013207b413a855108a605540a7849c81ef015c28a810b01ee0184024814f09e2008428d84ff00da14d40e7810d0aa2114c0aa849c821b207c0968275046208dc06881b3079204343cc878510061dac2f781ff04de164c46441cf869a06ec2948237053e09d42298550831f02243f540f78a2a042c02b80f7029e01b40c782f912f612720c7c81f025a015c28a810b09e2146c27f853505ea154413a823101a203bc1e487990f0a200c0ff826f0b26043c2f788c9007e1daa07bc06d06961494248856d059a12b410a405780ae0bea035c15311fd015e28a810b09e2146c27f85350a8e03dc131829703d609f4033806b0e4e1cc439d872d0e461c84223857509961ac433c80570e3a065c4bf85c51079015e24980570e69) (q (ReplayFast.packedGroup 6 0x14428381f101f603dc01087af03c2078c0388799170613c4279854b06ce03844144071926607140e589490cfe181c414810b01c20b7404a84310a9501460008057002e07c407d80f70022153427880510f5e1f0c0de879880a3141c00040178022000406c881f00ae14d404c869f017202d410689b303de15341318293052e01442b08177002e041c0a284f100e21e220a2c107025a071403887710eba06541218145166a190435981ff0bde1d0c540815d004a1b120a2c7710bf613043da8ae10f7901c62c6812d044a043c2f685e70bde16c43598577028a06943ac815d0206009400d87730d7e067c1a18070828b057c26584c10ebe2b843b24107862a1f0a00bc017020e140414587c2820f1efc0af878080a3015c05c80b5041a07bc14b826313661a7c04c80110002036440f812d08d6229c028847f02ba05142c685010f7e1e043a98225020d051609687c30f0a201c3ab82250b22041e0cb8833097501463cc85010f290046000848b0021005e3b585010ecd0046008800101b2015c036801703e2014416682cf01f603dc194815481f7140428287ae81ef201c28587aa80a307c44a780f7072204143d78a030a020d9c3d5808b0b5611aa00bc0110002015c34f80b9016a08344d981ef0a9a1544149829700a226e407d87850a021e042358561140a05dc0b887588023000402b8011002e1a7c05c80b50ef608344d9855100a203ee4e78185140d005e3fa81f10f4a140c07b87f1059a038401083e30a9617cc5bc84f1002d03de4a781e5139d038616683e3064102a627084ef09e602243f987910e2207dc12381cd15a9028606380b48023122c000c0d9103e015c29a800113ae004405c89591072028405181d90de61fd44be86af14ea02a4180880c81b726f40058145140102a61df83e70a421fc2050c00100ae004405c895901b21e9408280a113362bec507838f14120b341f283008143015c06c8001002202e44ac80a1103e14d43d7897d0d5e29d43d2810501a2041c48580db0e0a03543d3854700a21eb45048425071e0e240548a0f066617f41fa40db84a6021c1188787052a09dc40e819114b502863d281050aa21e6c0288a09071e283c57d83671336034c009c0890e09004602b800103e202d410689b30aa202d40288a09091e275a000c0d900ae004c0088001027e087c1b3881f0a6a07c406d87af0f461e94082897d0d6617bc0508aeb01c20e3c1ae87a700a205044f340e1828227b2050c81f0a6a07c43d7897d0d5a295c3d287a306ce02845e689ec814300dc10f835d03861e9c30c85470bb61eb4070841d0cc50006009836701b2015c03681d30172083c349809b0146077c37980a10002041c4ee8903057e0af41a783e5053e100c19684648143036440f853500ae004c008821f03a602e434980a30fea25f435985ef03be26d4050826b025a2efc57580f70016001c4ee88bf16360afc15e82eb080e11e207bc0350b4a2c4c51d818702fa03ec0e040118026036440f80570a6a00440e9826b017203dc5df8151127a252c0b38225006e05e43dc87c30f6e0f044be86af0cb60e6400c8b130016293c4af4151814608943dc40f780ae036400881d3017203b407b87b901461a4a07bc1bd0d26026c05186f3010e1e42028c2cd07ca0c82008c5510026036402b8535081e004402882250f361f0c0e181f104e6185404c869f02ce220c4da8bb5001627bc09d89dc80a326040058a4f133900462a8840f01b2015c29a80511302262c07b801103060f24497869f0f0903de2a8840f00ae004c1b389a713160fa406c881f0a6a23a409a89a301ee18142f786b312fa1ebc0f8869f0f0a06144d640f78f861a041e44051903e089401b879b0f86070c0f8827312fa186404c869f0d66169c3b885ef00a2044a009c0d9103e015c29a801301ee15340a887af0f4a25f435786b30d6a1aa453a85ef0f36088c082808b0f0e08ec139858d025a0894575804902c607d410b8a7f0c5a05f40d2416381161e1c1f085f301121eac07683c5040626040e5851e82a303dc2a883e90a9a004c1b680d900ae14d40f880990d3e02d410683e103de17cc1318293052e05440b18167844a1f0c3b88185030615ca0b1c553136a08944c989f70ac227bc0bb81710eb9054640f812d0792043c3fa87850f86201c2f585e70b220f1453a865b072e0d84328861b037e08ec10186230a3e05ec0e589b481ef015c07b813f85ae02e207bc21f0026036440f812d00ae14d40f887af0f4a1634139897d0d661ad42f780db020a022c3c380f715d604fc0a0c035056d04fe02489b51316071c0e4822f0c5a064c0be81890edd03de009805703e203643d2810501161e1c1f080f7136a072c4fb8379070627b400089dc81ef0364083805703e21e9408287af04e6207c0968535006e122430b817902f603da07dc1c70392190207bc1f1038618e430a888301ee1d0410b8a5b02ce00940a0806111e503de0ff813f0c8223cc1228243104a018206dc81f03e21ebc4be86b30bde09cc4a583c902260344024818301f61dba009c0d9103e04b402b81d304d602e400987f50146252c423893d03aa05440b180d101b61dac0b6818f02de223431182910f32179c55180f70306044a0c7c93d02e205b4423853509c2063c404824b0c4a156206dc94b01b60a5414b82770f0a) (ReplayFast.packedGroup 6 0x259432a88650f0206144b841a78a0a1a62003c00706d61c4c1fa400781aa1b9c0ce87ab040e00441e387250892059c3ce849f093206e40a7800102fa041405c8829034e11d400387a110ca1dbc2c5833104de0a54024815d0226006c5b085ea800f081c1608337129e24dc2d981cb0bee001c33841a780da0a7c15581a682cf067400080d502fa004408280b900da14d40b381bf0a86152422a829f077e0f7417482f103861b9c3d587a30f5a1e6c1038241083a0dd20e1c4f7105207040d181c3038e1f9c25587e90a0a054c27289650c3a257a0e3c1c109060dc40f0895e8387255c0f08974837f004406a8105000205f405c81671052067403681dd05f20f7417482f105fa06fc0e081c706ba1bd40e187f8838f1f9c37881c38a0a07f44d041bf90521e9c3d1809506ba071449c896112ba06fc45141c192d607844a841bf801621820d3c7a10e4a15fc0cf876f00ce01540d2c18511b5067600080d502fa004408280b900da0674428829f08aa0dac0528828833f062c0c681ad00c50676010818f87be14b4447417d80da15ec0bdc6770a31059e1b586a107e9041608288390db90356000806d01aa00841058209041a02d40f8857b053e29b424f40df8e42027437140d580020a0403681ed03de02d42bd850f053e0f94050c0c900af19a424f4011800201b400880b9016a0a0410681ef0af6015c050829e80af000400880b9050202d410681ef0a1e015c06c80d502b9036624f8355093503560db81b101530cac02240838106036447a40838306297a02bc47f0021005e054818a80231cc4000806d00221ee406a80170af615f40f687a50a32015c04d86f307ce086c428829f0106077c0de81510f22021c0768989090e261a041c0df13a6020c0c5877b030e23d40a2c07b00c1020e4e98083015201843bd818711e9037e398809b0de6037c0c5877b0292060c0c2874d10f2242206fc08301521dec030818301b3061448440a9810606340d588fd005d015e06a8001002e15f40f687a50e6200443dc826500ae24d449f8955030a1dec0c58433035606b40d787610e9a1b3c3f7817102de07e406f405780221ee411280110f72005c06a80010afa07b428c87a5037a1e4427887f30482163c2a7873104ca04b429a805703aa02a40768711125a10940c2877b0316064c18740a9825a09640e88237011a13840c987e3083a1bda02bc40f1249005e00887b9000214d40f887a500ae1fc400b85430152036411280050215036629a801100ae1fc400080170a8602a44ac848d127d02a63dc87f3048207c43d2873101361bcc23584e101b202a43f184fd083a021c2ad87110d4a034c59540d98e6207c43d2809b0de61ee40ef81e3037a05444c58791010e03b200bc1f10f4a1ee439887ed01e6005c0b3814480af07c43d280d500221ee4398800101b2015c2a187ed01e6005c0b3c0dd17c9015e28e81f10f4a1ee43f981670f2213e40de84e500ad059e3f9873103e21e9404d86f30a3a1ee404581630fc613dc076871109c6034c5f2899881b3147406a80110f721cc400081450a86059c06c816301da214c38840d98fe6147406c879082cf07c43d287b90e6206f43c8816301da1c44069810a82c7096454c81d0828b07c43d287b90e621fb4079801701ba042e49281e1125d035639880110f7209940968295054607d401087f101aa1bcc08587910412084441c874d02c6051411e82410ec21fcc21a849a82c7065c0c5877a828b0f4c2c88b528217035437980210fe2164415182950e6200443dc82650476042c0f8820b09fe1d340c5877b032e16ba085c1c501aa1bcc01087f100221ee400087a5107214640de80170a861fcc06cc4f910e1035601087f100221ee4000820d04261e9428c8791037a005c2a187f309f213944ab805793aa079450b40178f721cc43f680f301ba266c49381e51309004600085450fe6005c00880d910721bcc06a80210426015a06ac017000215143f9801101b220e437984e10a920dac0368b830f2213a427287e30fe20f7c1c2821b08d62a542bd89168023005c398800104f615243f680d5088615143f984190a6a042c3f8802103da1e9441c826b0de605143c8824703ee00420a2c24f010e184a085c0170e62000413d85490fda035422185450fe6106429a810b0f4a20e413581fd0de605140088247049a1e4404387108023163c096855b0d361a9c2f3862d0222064c024817d002105162c7812d0426085c3c8874d048e156c34d86a70bce18b40888197033a01243bd8b690ec1042e2a287f30b1e09ec09681f116d607b410584ff0b5a062c0fa820d0e9a1e443bd86f3048e09bc0cb8a8514dd041e043808909f903660f88b6b0a1e16b402bc7f109ca1e4200bc731000209ec2a487ed01aa15143f98057002e1e9206ac0d101aa08c41298710802f09ac22184190a6a005a02bc5490fda15143f9841904f604b429a81f116d607b428785ad031607d43f8879109f21dec272824704de25242c7855b12de1a9c0c2862d0ef6064c0c54017821e11bc2f44011846e22cc3bd400180ae000400b80110fea07c428487a48023036400b87f504e6004440f80570a6a026434f80b9016a1dec10689b30a9a1ee4112815f021e1d842f784350d661fbc260857680e31e14280878080a31f0c28087be802f00440008057002e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec010848101fe146c2998bf508ee0114021825d038e05dc14b81b1035204a424e834900c903fe07d8021000209fc0f680ab01fe07d41a4802d03f32a1c24e41f58002028c13f80ff086611dc0328129038e010a0e9c4f1011d071e07380e50aa103fe07f82f6835f098404740ff800209fc23b80ff142a04a207fc00101f6008413f81ed01560d2401684b903de028c0368115179e12740ae829d0acd03ee05180010a2a03fc0b380f7033603ec0e981af070d070e02f818c81f706bc0e980fa835f031424d40fb80ca03ea0b3c27f160103ee59d8921144e27cc0c1877b0eee0b0411740f781f603dc3f840ff8336028c28a8001093603fc05b889308ee03140e1812b052a29ca07dc0fb0fea140c3d240ff84fe2fca062c28302cd028e00080a301fe031428781af10ee071c24d41d9840e26820e3c9830336070e0e98064835f028c062850f01fe000414381af022a07b4105849a835f06bc000804f04c203fc05180c50a1e0a1c52681e9046e070c0d8849a82671d4c35e86df0e8e1d3c1e98132838706bc000804f04c20a1c0518a4d03d211dc062882f01ca039c57d850f01fe120403681c309722cdc1898385111d070e0c6806d0ada138404c82e0835f06bc05180c50a1e0cac02141af8146031428780ff03370d5c24c40c5818a150c59c413382660cd2062c0a30a320084062819b035e0d4c1a682f6835f0c1c022419b8002013c43b82870866097411b81b3064a0192027c0e7009d031607f80c5029e066c43e80428337053c1a7849c831306c424e40c5818a0d5c1a78042818b0314097c3470d0903160518519004203fc27f8001018a0d4c03b8a4d016e02640a287510e9a1d1c3a487450e02164c22282b5025e0fea0a2c1b7087d031600082870312019452680b7018a05120c4c18b031a10cc57241458146146401080ff00020a1c0328877028a08dc24e81b112290516010829d054d03fe000835906960a1c05180d500ca21dc26e8a4d03d208dc07f8351008503560d7818a8147000423b8bb6809f03942a740178d1a148a008c1530519001e504838f141d00060008011000e2cec06a81c3038e008400b81f10d32041410d801b028a0bbc24e802501460a14432804e814707940fc40698ede028c390404f8356057442e8188802f071c01081c3000e2cec00880010afa143c00b81d903ea013c03481678356062a034c34d06920d1c199853503ca2ce450a85430a9212d403487350e561ce439384a312a6089449540698336059c03482390ee101a6224812d11a2012c3b987750f060f0c120806882cf1ef40b3877e8337112409686c90d8e1b5c36283c304821b4c034c4210b26128c587855c809f067c0f2804f0e5a1ddc3ed8593033601a43658239809606960d288d280d31e843bb8269025a01a40db886702ba08dc1e1801b004a08e437784e703f62aaa027c19f03ca0ccc11d804d06ae06dc0ae82370036009411c804f00aa1dbc3b986e307860b642ea84e6809f1c9439087350dba09a40cd84c3026207ec52a404d809a1c8402786ba8477236446988db05820614117c8c70ee507d600381d903e9013602a804d0d7d087e4a3893b02a622920ecc34b109505161ac8ab6802f00040e3850f0afa070c0038b3b0022041410d801b002e05140ec8029004a124c0fcc1f90e421ca435d8735043e1cb426182c1009e244210fc199066614d41a3872b1672150c2a487390e4e108425182410aba1a8c2d8867900de061c1d441f9866604b422480a30ede1ea43ce86c30b260f0c02586c10b7616c4321847103f21e841a3879f167210842a187ac83f3130c1d341d983b207d624e8349118d07661ac8355005d071e0e18007000207640fa81f9038603540038b3b090200440f8810501b2085c52d801b005200940e380a30f3a1b0c24c834b10321e820e3c1c70e4a1cdc39481fd09320ccc1a5872d041f0b0418c41f58386001c23b81f5000107fe3a080a30e3907d60f2828503e907e60e180d5000e2cec34c81c3000e00040ecc57d03b107de4a5818311b907d62c5818b16d614620f2c061069a019a0ecc51903da082c06c41c3800e070c59c41cd886a01120e3c3c507861f2a0e1c00101720a0405a820d03de143c04c80d5000e00442a18857038607640e6848108ee0ccc23c834706a20d4c0cf81c704ae07940fa872f0d761074099847283eb04b40fc81f50fca07dc3ed41f98f8e1dcc3e286c7083a09bc2a041f5825a07d43bc877703ef10741fd41f5825a09bc32787d70d9610740258a4483cb1ce43ef88010c9e1e0a0ecc31b05ed074e1a48498839b0f141e087e6838f1124222872c8387120423b806d011613e41c2830306fe0bda06ac00109fe035405c86e10169035642b80d4833b0d1c1a584b482cf012c46840d589fe001c59d81c30021001e00880d50172001c0ce82cd02ce0f9c2fe8519037212340df41c3891a06e20dfc3e70a3217f416681b90d260f8415e85fd091e288450d8003141106e641481b913ce0e3c4f64167800201b40b341b987220e544ef41a783c2079445c419d800e000403683e502cf0a7c22a81dc800f00040368007059a0b8c4284007800203540be8011020a02e400381a7000e06740b3800101aa05f40088105017206fc0dc8857105106fe00080d502fa004408280b912b2215c45c41b983c2) (ReplayFast.packedGroup 6 0xa1c03a850d0775028e000845d0a562eac2a6404f8002117402780eb014613c432680be81d7032c01680a9009d01d622e806d053e01d45db83b1025502a60b082a0809f02540c480eb038e013c13080cb0002117403685f9015215b40a68021065d053626b84988153000422e804f0bf2032c27780a9086a1262075c04f0196000422e806d029a02542fc80eb050e15440c983070ac206a402240eb80021174027818904c202542fc83d5029a032c0368127036a15b40c985950aa203ac1c241b58002117402780950bf2032c094807507aa15841bc84ef0766127c0628bdd00c9013e0c480cb000211740278095036a13e40a680bf817e15320a6c279029906d6000845d00da0f5414f804f0326152c2a782870299064e1ea81c28313032c016800108ba01b40218041031206d4258835102ee0a7c14d83d9150e127a0c4c1890325073601081f883870d941c283030575064e016817d89320084153416786960a7c1ec849e82cb00b41504163800201b42b080a7129a12dc1ea89448267077c0f08ba481d70eac5db40cb800201b4216845d07ae231c14f40bf850e2d42051c4f100420004597832f09e613c40278090811b000422e8125149a14c457c407f8e9220840994075864e0b2a000c001019603ac051806d053e08ec12284ff013205f41df8167050e21dc12585190a5e01fc0b183dd06fa02340ec80750f9502360be800102ce0a1c29a80cb01d6028c036829f0476091412585190a5e053403f816306fa0f7443b84ff01320efc0ec80490fe21f2c3df88050482023405f85cb0ba2190c2d881650386016c3c086d50686007c2d441658f961f7432a8337088a0c7a046c201040a1e543a9808d110a08a400d84990e7e07320a6c23104a6093c047407580ea0534047407584c2023411b8795032601d417386d482c70004143817d019603ac051806d053e08ec122824b0a3214bc27f8099077e223c27084f70a8605943fc87e7082a1fc421e835d02c50596103899f14dd01fe000828702fa032c07580a300da0a7c11d82450496146429784ff01320efc379807f07ba223c37884e109ee150c37a843d06ba10540b1c39706e6194c32c407f850e14bc37c85910de621dc036829f077e1bac24f8229005a01fc0ac820f02ca126411b82030dde158c372844502c61bec1fd84250db5083e375801b005a016c3778337041d092e14383e70a1e17220b3c001019603ac051806d053e08ec0b3824583e603fa11dc17d014601b4075829f000214ac0938bab0a9a09fc141851b0476215c122824b04b2283c4eb8a0912b206141c7877a84b30004051806d01d60a7c0be8bab0a561534093827f0aa208ec42b83e904b210e417a824b048a146c022816b035210d45fa8bc7000205f429580eb024e09fc28d8489136a182c4fb424b8a560992122c857047600040be852b01d62eac2a883e9024e09fc28d854d014601b414f82450496099607d80f707be13c404a42598a56049c13f851b05060a5c092806d053e20ac17b803b0c060e1c12282590497092c4d6425981f603dc1ef8090849727cc5138971145a0894340424594262554506889913a5090e3d0876f09961eba11dc00102fa03ac09a8124845f0454198417d81d600040be811501462b6c198817d014601b4075838082fb028c03680eb053e08bc1f2817c845f08ec0bec17d014601b4075829f0196023c04883df06fa08bc0e88b830526096c5b980f0847705f4051806d01d60a7c1f0867304730f9c02b422f819614542be81ed0a3105f600081c715b6028c03680eb053e05f45268b7b045d05f6051806d01d60a7c0be83e30002071c14380cb022a07b411d417d8002071c56d82cd045e04540008287019607b405180eb02f908be07580a3066105f60be858a843b0984027400783be001a0e6c0bd03b2173440287170d3a10942ae41678a52145207fc0b70b2e0f9c05040fb89fe0f9c0b380f681d70004230878a8197028c000806d01d6032c07d83e5053e118456d40fb81d6085c11740cb81d60a6c14a80a3000201b457e81cd053e032c09340c381861af443f86de81d700840758001052a0a6c57e81cd0b92082c24f80eb00020a5414d8afd039a172410480a300da092a075c0fb01460004036824501fe158405380eb07ba118c14f40ff848a2bec07d80a3000201b407f821d07ba023414f8385023a0ae418b84c4843b03fc10480210a320a540008243012103fe12282390042028c000806d043a03fc125ca6d053d091e256849a848b008411c849e847714642c542398002084411d820b0042146414a83bd000103ee15180a309be03ec14d8295000201b411c856d01d6013c57e852b0a9e07a4562423981f60a6c14a80010472082c12281c715fa07342e442458042084427d80a3000201b4231829f07ba1262121c3bd038d08e6010849a845f008424f41cd88ae118c2a840ff88c6046428a81f081f7028c53180210546137c24d40a381f60d441ac81cd01f60d641a580a301fe0002075c29b052a15342a580eb046103fe2a68279045d03ee0518477000203ec01080ff06ae08e4278849d028a06dc0ae807b0bba08ee0e3808e8473028c00080ff0a9a152c03b8298845f15342a580eb05322bf4032829d031503fe18380fe83eb127430f81b10a9a097c11b41a985262ef207fc0010146)) (q (ReplayFast.packedGroup 6 0x8c4068807f01b222bc03c804300d6131c3cc40d9912a122444840af811a009410580010a220362046c001004a22240408511002201b40468297053a2dac0f783af015e0e9414f80dd0ada062404740dd89b60cac25c408d804a0044000806d011a08dc13a81690a9a15442b680dd02e605b40bb82cb068e0d2c25c41778c4e0d5425c4173890200440008365111e2e042e1416d890225e40f583b281bb0a7c2fc80dc82cb113c089408d804a0a4c0f7800103da0ebc03683a5053e02bc288808d06a60d3c0b2408d804a07bc00081ed075e01b41d2829f015e144417b842d069a0592040c001110a082445385ad03a2144c12d854c804b0044000806d004a10b422c808d008a0d3414f83d507b6020404a888f110a08445a0408180da0004012842d08b200440468045069a0a7c1ed8b2d07b202a40128011011a0114000845900da0d34040416780ba06320afc16700da10b424e4111835620b40ae40e3885a127a046c001004a1164036842d068e0a7c1ea83db111e058404a40258022013c000806d004a06340cf806305260a5413b8285067605a42a8856d011a0a7c1fb80dd87b6223a046c35911a901f60c2890c8087020c0e5804280f301e447840438086247a012cadb009e019c000806d00fa05a4012808d009a0d64561816b053e0f541ec83db093e056c447408d809e019c008808d11de020c3ac81711612241a046c07d009e019c008815f011a03743ac87210eee1dbc226826b025a08f411288e111be20d408881d502da2b5a06ec225030a2382046c77109921ed2012c07d009e019c008808d004a05cc06e80e302bf239c47f82250ee2052c3cd40dd809e019c00888ef1212020c47181770eb21c8406e81710efa241c2a184b681c705dc071875f02be1dda071c25701c61d940af877e81c7130c3ac87210f021dbc11e81a1025a113413581fd037a0a44071876d0bde1b8c088808701a61c0a0bbc7bd0ee2130c3da4173870e145c473890911fe2d6c4904025809e019c000851d00420cbc2a683870aa6239c48488f1123e0894012408d80fa05a4027800100da01340b5808d02e600841978289093a06dc11b417380da000403e8169009e01340b58498811b01b4000807d02d2013c026816b052605cc12d808d0a9905ce14d806d000201f40b4804f009a05ac24c83d9065e0a7c2a685510326098404b416b87ae0d5c14f4169800211440b440818aaa0a7a03ec07d009e000420482f705f6100c2a48077070e0d4444f407d809e019c00082f708120bec201854900ee227c1a98305009a2474473890911e22ea448f407787b20f6c28b80b3076d00f61ea83db007300ec0484025947a072c27586108023013c000806d002206cc01e8039004a10b41eb8357053e114422d814d0aa203bc21a825f095e08c45fa829504ee29940338085004e023a012c01100ee020401c800100da01f424e8499004a0f6414f81d3029901f60088077010200e4000806d086a053414f83d50ce501de03e8077150e03ac14a80d480ef004403e818d00ee0004036849d093e10d41ec814d053d01f6008807d0022013c000806d03ca019c22c829f07aa0f6c0b540a787b6029a0b5c039012101f6561807c81d703ac5434011800200441ea83d907b60f5c01680a280f306144764043830a2402008c00100f210d40368011085a126412f849d036205dc2b0851100420cbc22c829f02e60c94027800100da063414485470c41004603c825f086a013c0368063031a01340cd838711e223fc4848043035205dc34582a303622d540f7892103c21b0c3d480110e81010e0278063031a013403c843503360e1c48488f102d61584259891f0086182c07e88e6833701b400080790a86188203cc06d029a0a7c03c83511726010c12e84d702ed01e6036814d053e000421b81a9033601e4195802116a207d20cdc14d086e06a4000804304ba05dc0d8818916a2126a0c4c54b08ce153203cc00107ae01e20bec347066205661d0829e829b0004228885480fb073424c4079800201b41a7862710aa0a7a026c04d0e5a1b2c025877680eb1c9c362804b0ee101ae0358894809f01f4027800108ba01b403a829f06a60bda03ac07500020f541ed80790197039c048407980020f5c1ec848100fa01e403a829908ba04a443b82970a9a0bdc301849880fb01e4027800108ba01b41a6829f00fa1da405fc3a3066101f6207807580f202fc027828700022af403e845d00da032c56181bb0c5e056c03a40cb817e01e4526804f050e000422e806d176e2d441d2819b053d02fe03e800108ba01b42a880bf053e013c1ac8357019608b4075c0210931032e1ac8357036e127205fc07d038e01e4000855104f22af4053c3d5012101f603c800108ba04a443b82790aa101e6000807d07ae0f6424c804f017e01e4000845d00fa0f6c036862f09020f5426f815b014e223a05fc00100fa0f5c1ed83d907aa028e054809480fb013c000845d00da0a7c1ab835900fa01ec0be408d96a2126203ac237045a0874078404f80ea000422e806d009e0f6c14f80ad0196126406c834b059603141da8065011901d6000845d00da013c1ed829f015a01d43b48325105501d6000804f015a032c1ed8075014613c410d802f004201b40e3809709de05641168551081a2d1416f838481472cbc051407588ba) (q (ReplayFast.packedGroup 6 0xa7c2fe83650145034e29f802d038d01c614b81bb0a7d014e0ec806d00160bdc21684990033114403683d9053e0064026c401010500660bc82f503260194041400b83b2002c228805305ee00641ec863480330134000823503b2002c02982f70f7e0064195889e8033014c0ec800b05ee189c165806d000211442088235009a1dc41ce839f061207c43e1879b0a06266c4eb8a0901b600dc00c8b1280a7000411a804d03b2002c036845108220d943db81370ee20bd4216810d0f661ec414f82ad0736273424789fc8017000411a804d0ee2076403680710016114c0868411002b17fc14f400b800208d402680d30f8601c43dc82f70f6a005402982c7061612443de84bf13fe265c4dd800b14a5014e00a82d105ee0bf40ec807101c2074c4c889b9164e18343198a490566037452789fc802b013400082350f6a0bdc3dc80d30f86111c2c681d900e203843b881d30f620f0c160833710da26444e789b9164e18343198a4901ba0af41b387b713fa232c50182b106de1c9c529827300a6005452240dd85fa0db41ef8a41162a280c4fe830302ed034e0ec8071000208d4026877100da1154528841105ee0d9c1ef863480e3000411a804d0ee2076403884550d5501c60008235009a1ee43b881d900da1454028807108a60434208829f0d4217f40274071901e275a026c1d903a601340a1807105ee080422b817101a6145434f81f101ee06d2069c2f703b2074c00080d3092207ac25681751582149406e41eb859e000411a81f9000203e40e6853903fa1fca0e6c7f505821f3a069c1d905ee080422b83fd059e074c000818d033e018c149827d0076233428d80dd096e07340698539100612943b540d381721fcc3d687190e7206e40d380d31335037601084f101ba025a0b8c001028601c416780f90eee0b143bd4071828601340ec81d3000201b422982f508220d9c0b887850a721e0c03883df09de0a7c0ba834b080901c60a1877b009a074c28a8071036b08ac4cd417180020764229806d08220d9c0d4810d053e17f41ef804e828707640e9800100da11442088365026e06d40a182f5085a08b4086829f0bfa0f64027c49f009e04420a1c06d03b211440f581d3000210441b28137036a0bdc3138165053e0f6417e800b0932127c266814f062207340b8814282cb0c1c17b404d83b2074c000806d08aa104410e8365026e06d411882f7009a0c240e5850d065501360e981d900da000422a8411043a0d9409b81b504620bdc31382cb01f21dcc169816500ce1de4115822111c601341a981930076066c3c087030ba61b8a118c06d00021154208836505ea2944216822d8eea1de41568772843b0764036800108aa10441b3842701f2080417b8a510ef606a4161877283530d240d442018002076403684110e2618d20eec7770ef60b043b941d9800208d40ec87bb03d60be417d81d300da08f43b1856b0ff614e43fe81dd08be08ea0ecc001046a074c1008231043a080c11681d8847b00040b8865d039908ee10082fb0002160c4358bb1052a08de1ef852707ce223a118c2fb000201b409a8329059a020c0c681550efa1dc45d8853d0b061e12100cb3903a6000411a806d0462087409a8159040108c610181d3000208d40ec8565045b0fb424789d0843b080c0e98001046a264407c8a03041f0fb43dd420390be0daa100c60f010606343c2877d0a7a1dc20fec001046a1f043e682c101f107e63da87e10a721f7a0fac06d057a0afc1eb84d083d700042db41e7891e03e20ecc48f1309075613e819e83a700044ec41cd839a089c11289aa839b2844115899483971a544554189864a06220abc18502ad04e609c891880b3016458240f981f208941158a0a81f3264411389a481af093420c80d70a76177c07c41c7852a05720acc3ad02b1070e1d1829e837b293405441b3967606cc166417787fa05da0dac22b044e263a0d9c2e3053d06c64208b4a802f0f3c00b41ab910e03e20d4c42f07ba0a7a0d0c1710b4505060f082250281066e1ed889e83270f640c5c353113d0626196829e815f077c057407d831201f447b41898306061c4ed417787e60a7a0b9c525179e14641408b6482db11842ee416b879a16fa060c131018105a60fd81e682cf0df4164410b82ce042a007c4470af10026004800e82cf02645f2404386da010a0b2c4630bc5058e1e382ec829b09cc0b240e384fe20ba06ec3df0be5036621488c0815f078c4ee40a98a36145c57a897908ba0f6414f404f82ce00b2012c5c70dba1bac37888150dfa199c376401183f6081c3d5400180020044027802508ea058c1ec83d709022ff424c408d806e089423e8a32810300b4054407f80d60a7a027c00100da013c035c4510c41013e012801100da0a7c00084090c4201ac1a888c1009d01ae17b834d0089013e1a782cb16ae0eca021c0430d06138c3ca404389d21a0a012c00100da0094288808d041602bc021814d053e0f5c24f4043815e02341518295004a0834105829b00021444008806d0ada010c027849f02d605a45908230809f062c008804f000201b4035806711ca2d04317803b0c4e184c0b4406b80da038a021c08d053601b42b68025041600042888247009e0234151829503160184012820b041a00ac057829b00022224040851100da14d424f842d07ae013414f845102d2) (ReplayFast.packedGroup 6 0x7c404c814d16ba17aa01cc033001205e45a1806700a600041ed83d508b20184036839d082200e417c407187b201b4216807103da082c24f407187b201b421683a517e6127a019c1790012000411a806d00661ba41ed805308ba01c414f405380da019c0f28459053d00ce00082350f3609a40bc800900da02ec01980b3104e04845f387c3006a014c14f40358132002c000823500da0efc1d183a5073e0f541ec83d7082207d43df87b10f76140c01a807900e6267450f83ed143901e64d18a2b07da2882039c1fb05a604ca01ac16913ba0b4c4f34033800208d43cd800b00da00cc04d81df03c61c9c295845d0f8600d4038829f073a131c4f9407182f20024029c401064a0d4c03240358a56002409a80a9077100ce134800b02962494499894702fe00cc49981fb026202ec00581c5039206c404a84ff0be20fe2019c1fb026209240b78485036100260008235001201c40198769006a1ba439380530f36026c0c68771034a061c0c1859e80a700d4000823500e202043b881f100a601b4019842d0f6211640be82f905761ecc208836500fa0ab43db4035806601c4029800b000201b40698225006a00dc0ef848f01f20c8c0ac818d012500ce038800900a601cc230818d00660274069403380a601cc0c6832910c611840388009000208d401f8771034a061c0c1803280e701c400480530016000411a85dd0b8e01cc03c835b04060d9c1f482f503520aec05186e90f721c9c3d9803f0f620f1c224833d019224a44a088d71086060c0468141017d0326038800b055e000416188d912ce18244a140bf88461992051c0090bba01c40698075010202760518035801600041128034807f00fc374407980a601cc02a833080eb20e408286f280e700242ee807100a6000411a806d06460b340c685a1053e055416d8367175e160c0f880f700e601d43748771107207da03ac18d00e2002406980dd030e028a038c00900a601c4029806d08b201d419181c280eb014c0368075085a22c4318805280eb014c22c800900f202cc0948297052a01b4216815d005a0d3403a407980a601b4216800900f20d341a58055005a0eac24e820b02ba0a5c5f9407980a611640368075817e0a7a038c16d016900fe3dc809d0e4d00d603a8036801f122406e4009807e21dc0298461024a02b4071851b11f22c14007806d00f200d406b8071053e0be41f083e501f6032417e82bd1346267400488ac81af00d4000834b16720fa406b8989131a00dc4c581870ae1035e000823503061dc43bf8785097a037201fc18d001e014c005800100da01e4070803700ea1c8401f85fd10c60a7c19181e6807f00042db805500e20be411e877d0eb2110c2b5803f0f06035c38140e1800208d43b88183030e262203cc00f0016000411a88eb11c2089c3b8818511cd01d6113818311d500de00580011795003e070800b044a014c000823500da04dc1ad85fd04060a7c17a834b0692043415d87b30f7a1ec43b8807d055a1edc1b287b9078600dc43b800f09821f0a01bc00b044a000411a805300da038409b85fd053e0d2410182f5057604343b8807d06961ef41a686c5006e01d403c849d029e0684586413781c2014c0368055053e0f6c1f285bc801f03840058225000208d443b812501c61f0c04c800e81c3002c1128053000208d422c845308c2218c3dc87bb051e1c1c0c6877101be0d7404487b681bf055c09c407188a6038202ac00100da11dc2088b3880a7014c17b82fb00e2037c17d8055001600041fe845508ae11443f0872d059e1f6407c818d0eee03740ab838f071a088a06fc2fb05ee0154029800102ca066c07082cf08ea0ff422a845701f2037c106818d01ba0e1c09b8143092214540f7829715c604ec23f82f28287073426581dc826f0bdc5b58b0915c5037e0058001046a146c05c80d301be1e9408581510e61037e0058001071e08941b1405580a60bdc17d805500e30c1c0704055800208d402987b505ee0bec0c6877101be1ee416783e900160ff422a84570f8617ec3938055122201c448c8099071a1a3a070c00100da10442fe829e81bf0c1c0cd40dd801600041128227135d003e007879a81a7002c112800b0002089c49840a381be1dea040cb6b14d5014e0058001046a01b417d805308222e4422a8457059e02d4069851b010206e43dc87a5044a042a040c0d30002014c5c882fb00da104422b80b50016020405140d38002014c5c882fb00da104422b80b508aa11d417b81f10a2a00840f68293061605cc42640a380022e4416782fb07d206340008235014606143bb877101f20c7446840a38016000411a807112e6089c0c187708067002c00089f51312278c4f58947044e00ca040c83903be0414409407380160a9448d890f00062372038c0011222248c48c88db11fe089c340405385f60bdc1fe863505ee1a8438980a706ee02541ec803b0101006636887a08017002c041801903b201b4000800b02f2244c20880530e260622029c01903b201b4000800b02f2244c20882f700ca01361a98713053d0066005817903b2006417a804d00ca00f40c5404d8106002a00cc1d900da0004228841106ca002c02681cb053e0e7c0f8839b0bfa0bdc216801902f208d410a860f00a601c424f80d300b60a2403981d9001601b400084510822006417b842d009a)))) (q (q (ReplayFast.packedGroup 6 0xf9414f803708c200742f087310d6e1dec36780610292012c48140398fda002400080f10826075c3c8825104aa1d843f9813d0a6e272a019c02f00da0054216856f0066125c07b803507ca00a45f540358fda15bc28d87a5000200d43dc853d143227ec0ef8976806b1fb4220856f0a361e94136800901a2000407280750bc21cc44a5810f0ef606143cb403386920024000806d01e2075c077801d053a11840ae82f1053d00be0368015085a15bc1a4845302aa0a7c07b83e507ba02442b7851b001203a407387b900ea1cc41118958802b00240368039068e005414f80d90065005600a8035005d00e600a802f001203f423d403587ce0334334401380261e8a017c49f002a0154004806d043600bc1a6829f08a600ce2308b1a805708340f640238a32160a00ac015004600ac0db815d165a00d4019846108a60024077802b069a0b3401d8214806700d4015834d059a0cc40118015005606dc596815c8057008c00a802d150e24540044023802a08441af8008802b00d401e801503e2000403680390311005601a803d007e016c03a85c700ba0d340248031059a0024068849f009e00ac0198015004606e434381c1034e07ec1e3884712ca256449e838b03b6054c3a2871d05aa11b452240238e9a1bcc01187c8802b01b44318014805701d4450889d00561a1a027c06d0a3614a4155402b913a0024068802b11521d043b787a50e4a0e4c10281810212058a01fc03d006200d400080c3093e127401f806100ea294428d88a5090a22a201fc34b00420024036811d008900f6018803f018600d4166849d069600f424f804f00ea2284247889c809f00840368461008b063c14f403d893a0d2c01a82cd003e00f201fc035059a00041a68085052e0a74119803d866200de004845308c203ca01ac06d08b2057c22c806d006a0f6c14f800901fa0d1c23d403588b201b401a829f06960d1c1a6802d01d6011201ac00907aa2e5a019c84f0dcd00ae0d188b7034621bc44e401f803a09d40f6401d80020a5414d8232801f0c3414f400b842e040a004c00b001e0022005c0090016089401b40098012000411a80330f7200d400e82cf003e00ac2c187c3007a01343cd80b90a161a6201ec001046a007c01585830f8600cc3dc803d00a2142c01081f30f3500f600f80010056160c019801d059e08d43da8009007a048401f80a513e500fe3e185fb097e03543de403d803e00040158583046a00743da803512e2049c14185fa8057007c00e8035000208d401987b90012002c015879b007a1f0c285803f08ae048c1b587bb021625dc1f6896a807f000411a80330f720074015879b0012007c01e87c30a160b3c01a80b90d3100f600084630b0a0a14033401f803a00cc004801f0056146c2318581033e019a015c009009a048c027401f89fe000411a801d0f6a00cc0048049003e1f0c28d8515009a09fc02780ab0dd200ac02c898301aa1b1401e87428057000411a8009003a007c3e180330f721ed4222804900da1dc403285fb04e229643588645074e1ec41ab83e3053d007e00085890d5618aa00ec03300120004036801d003e146c528845f10d60a1c0f2817a803f00241968001046a00cc3dc801d0f3600ac3e1850b003e00240368189000208d43cd80350066002c03683e707be02dc1b3810b12ee25ac208820e8057117c2c1401f800208d400e87bf003e1ba4004806d0056031c0c4402b800208d401987b9003a1e6c28280350d25007e000823500661ee43cd8505006a02ec05b8692803b00d4000823500661ee4004800b007e017c02d827f009e1dc4362886b015606643e186e90b1a09c400f81ef17e60084104874300561efc0288789003a2ab40e488b4803f000411a80330f7200fc02780ab0dd20f1c004805f0ee209fc43587c304e2111c02d86c50332118401a804900da13fc5d881550f620d0c00f806f0b76030435486570aea0e5c1ad83eb08221eea01fc00100660024036803f00a62ec401081ed016a0f9c0c44053956a07c201fc001046a00cc3dc8727089200d4004804904c60a4c14a828104fa044c3b880610bce17bc359803f03e202d40a2805300d70f9402ac3e7093d014e004806d031100fe3e1858d0f721124096800100da13fc5d88a5909821ef42498bcf0e8607442b481970f1220c42534035800208d401980090016026401a81df0f3607c4027803f009a08345d881ed043609f40c8404f83e214ac13f8515004207b2026c1d500cd00d604c8001046a00cc3dc800900da00d4027805305ee01344154053806602640278367000208d43dc800900da06242fe83df0dd22ec404f81f10f35013e0048033000208d43dc8035026a01b40dc841100aa0bec14f80399762008411b4035826a0cb417d83fd08ae115448981b90d12067a019c06d006611d40354033800208d40198771001201b401a829f00720d641ab807b0222127201cc001046a00e43da80330ee21aac3e18009009220ac03186c50242031405680d50e861ba401ec7bd003a12fc146403980da00d40c48008806b000411a80330ee20f6c1ec83d7009e000411a83db0dd200cc3b886ab0f8600e43cd826d006a0024415803d05ed00e6000823500661dc413e8b4300e2067a019c0090092000411a81790066166c5a187c30e4e014c1df83db07b21ba43df82070072) (ReplayFast.packedGroup 6 0x286c05780188007002c17b82fd0006283c50b8a0901b62cca001c00b03be000c00c8a20801f11d4000851510e622f2003c001000e00a42c4846308aa00e2003c0290076003c005800900da010c025851700a2001c22e81f5053e0f5c1ed82cb006a026408a818d002202945fb4011800200dc041807d002201240f0822713ea061c48240118016000403687a10dce1eac3d787a30f3a090c19b80110b22112c0b582ad0e0a1e7c1308ac1096612b42b4875b0f5213840ca8016806b002c22e851700120edc0658368800f006c02d804b001e03dc028836700160b3c28b8043005200ec004800100da0a7c01f809101ce1a4c01a80070f361ebc3d1803d0f4d00d601a87f480b7012c021800900da046407f829e80a3000427a806d00360a7c02883e1035e15a202cc00b059e00040dc89d713f6089c3dc405180da059c14f404f92ca279c0ef8a088097010c014800f001201b4027820b0096014428a81f102320a7c1ee849e80a311742fc404f83de07b4058851480970004036829b041213ec2b44043805200ec0078009000201b407682610ad2006c14f80430bf213ec025820903de0e940f6404b80da0004004803b01da09842b480430016102c03b40498f7e140c3e1404389c2002c00480d10002145402980b901ee00fc03a897712b2252c11387bf0dd21ee43cd87270f6a29bc22281db0d22043a01fc3e5019a08e201dc0010c7d00e6004800101de03cc1308232805301b40148030806f1e143c085030edd00a60368001052615a41be8029172e0022014c06d052a003c0048029023e0a7c1f280cd04520152014c06d00020a4c2b4800f005200ce066803180360a7a014c297052a01b40ae8029005b01ac14f4029852e0a54004847514b6008c27d808901da03bc22882750171008e004808701da03bc2d68022804b002408c8001046607bc079802388a202e200dc00b0b720022007c00f09de13c400d401f8016002408e8062801f13c4004800100da15a4130825501da03c422b8607053d002e012801f0052008c007800b001201b4016829f07b20b3401c402d804a04ba014c00f00da00a2012c0fd0011008e00783e700da008c00d84f1010e007c14f8347033a12a200fc00b003e0022011c00f07ce002c004806d011204bc14f801f8232114c077401b963a0022007c037003e008c018815b001e002c01182e508ea1204004822f0035005602180150f1d006e005801f004600c4007801b077e02640048001016a02cc1ea83a50b362fcc4d9826301e60bd404a800901a2229c2708025017a16cc2e588070e6e179c227810e8047008c019801f00162b0c02d80b3093e082c1144023801e11d4240801f0016002401d83db074600b401f8023045100fe00f849e8077003c23a8481003e002c00482cd006e00e63238330806f003c00f80a1001500ce00f84988047082c11780b2801f002c00f806d0012008c08c800e8047007c0368023003a00ca011c01f00da008c019c037001d008e00f806d00461164007402f852e0a7411940238016000405c8bb11365007e005800900da10b41a4801f05560a7c28a8119027e00da00fc00b001201b421683e5016a045c2cb8001003e08245d881ee803f0f741f28094802b010c34184e50fcd004e0008a17044e28c2005c00100da0054216800b03e2007c01b81551761002e0368015085a002c28d851908be0552005c01500da10b40008013001611d41f1858301ed002e0098023002a0d24036842d00020aac14f80f708a611844318037004217840058391020a01a4067802700c2037a005c06d002a0d24155842d002603dc248829f006e118400084530bc2218c0058023005e1ea43d7876f0982087c4b48b79071a258a017c03708c2000422985e110c6142c3c28149065206e2009c01500da004c014c02902a9004e005802300da00542168013005e11d4350803305e200e2017c06d002a0d2414f802988c200242298b1a8027008c00a834900120004036802900760a7c229846110c600dc01787a701de1784392802701ea1dbc03086c30026012c1ae891a80770bc400a402980161eac0118015069201b4216800901a2000401486e7005e0a7c1ee86a10f4600e408286290f5e00ec3cd803d0f4e0bd407381cf0e0a08fc0d5403d8a7a0d74517403b801203940484039929624f40a988a8805f01b400a842d08c201d43494029802a0d2403683e5019e0a7c00e8036801700541a4806d085a002c3a08497007203dc349802f053e118401b8075003a00a4067402f80da0054216800b0e82125c01c80f70d261ebc01187ab08ea0f9401786e7020a04ac02d805f0d861dbc0cc84950f5213041a28b2880730d24000806d08be0aac01785868017008c00a834900da10b4000800b08c218a414f80390d261a8403680338366001e00381b88017008c0368015085a0024000803308a6117c01b80ef04a608cc14b800b0d2600e607b850b092e1d5a005c075001607fa019c023002a0d24036842d0002055414f83e5020a1a4c07b85050b0e1d4c017c295052e00ca011c01500da10b4000802f0fea117c0aa802280670bc40ae402f80da005421687a5000215bc01780330e9a00e407b81550922118401b87ef0bc21dec0a484c1128e078c4e9403980da005421680330e9a00bc2b7851b0f4a0d240008039006a)) (q (ReplayFast.packedGroup 4 0x1b433a849f07ce11ac14f84fd0232008a00cc06d00060f6c03f400f8006002c004800100da003c1ed829f08ba114403385e101e5003e001800b001201b4167800f07ca0a7c08e801f00ce009c0d6801915921a7c0f485d70046001407e809704a229ec02340198012296c00e8004801f000c003800900da006400783e7053e003408e80f308aa0084083846a8043002c026851a801f0064001800b0012003c28c8515041a0a040f68115158e2b3407681010bad003e00580090042003c08d8066801f008413e8285001d008600c80030036003c10681f300a5003e07b800e8037002400086290b0e1154079400f800e0024564801b0032000c01087b90fe2003c04584f70fc6138c009400f8fe213e4007402180122b24001806d037e00c200dc00b059e1f7c3f987cd0f5a008440240198032006a010c2c10a0a013a00dc01d0006002c004806d00ce019408e814500aa0a7a00cc7f7002f00040174003800601b400d80210089004600b800b11760044004401784320022008c119023e04740f681bc801f1e4427280128007002407e806d000600c2006c1470011000e048836d011e11d40538a3907ba0df41bb837b001e229c07f8161114e0714004800103a22e0c14980f109a60fa407b8059000625dc4ac800d12d5000e00580031402) (q (ReplayFast.packedGroup 3 0x60038019001201b40f48001001a0a7c0088004801b000c1f383e500ad0006001806d002e19d401680170002006400381e90006004405c80230552025a000c019000e07a40078003000201b41f0829f0112004400680b9002e09d4042823304a20102003c01900060024036800707c20a7c0098119017208344d980890019004e1f0808914b6007400640078006007c0038a5b019e08e2003c0070006007c10d84f703e2006414a801d0426085c00d801501ee233c4e48013082e27da00fc01900060024036801f07ca0a7c08c80b9041a26cc002401f800601b400f8297053a0a8c0128239053d007e00180070012) (ReplayFast.packedGroup 1 0x8003090211dc31a400380160bda000c06d000200cc00140018032000c00380010436145428c82810055))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20913 : (runProg 6 (evenMask 217) (s20913,get4 s20913 0) p20913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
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
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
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
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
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
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h89 h101 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u82 := (R u113 (R u81 (R u65 Z866 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z872 65) 81) 113)
  have u114 := (R u113 (R u81 Z2510 81) 113)
  have u117 := (R u113 (R u81 Z2517 81) 113)
  have u121 := (R u113 (R u81 Z2519 81) 113)
  have good : Claims4 f s20913 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u81 Z4714 81),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1425 32),(R Z7695 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2334,Z3510⟩,⟨⟨(R u70 Z392 70),Z6600,(R u70 Z392 70),(R u70 Z392 70)⟩,(R u96 Z1605 96),(R u112 Z2481 112),Z3842⟩,⟨⟨(R u70 Z705 70),(R Z7104 u83 83),(R u70 Z705 70),(R u70 Z705 70)⟩,(R Z1950 u6 6),Z3005,(R u81 Z4126 81)⟩,⟨⟨(R u21 Z1159 21),(R Z7409 u82 82),(R u21 Z1159 21),(R u21 Z1159 21)⟩,(R u74 Z2181 74),Z3256,(R u81 Z4410 81)⟩⟩,⟨⟨⟨Z160,Z5416,Z160,Z160⟩,⟨(R u21 Z1475 21),Z7780,(R u21 Z1475 21),(R u21 Z1475 21)⟩,(R u48 Z2362 48),Z3613⟩,⟨⟨Z529,Z6770,Z529,Z529⟩,(R u96 Z1651 96),Z2734,Z3876⟩,⟨⟨Z767,(R Z7168 u119 119),Z767,Z767⟩,Z2002,(R Z3077 u52 52),(R u81 Z4198 81)⟩,⟨⟨(R u32 Z1216 32),Z7458,(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2223,Z3321,(R u81 Z4482 81)⟩⟩,⟨⟨⟨(R u70 (R (R Z294 u66 66) u69 69) 70),(R Z6243 u83 83),(R u70 (R (R Z294 u66 66) u69 69) 70),(R u70 (R (R Z294 u66 66) u69 69) 70)⟩,(R u32 Z1523 32),(R u48 Z2404 48),Z3675⟩,⟨⟨Z590,(R Z6817 u83 83),Z590,Z590⟩,Z1770,Z2796,(R u81 Z3998 81)⟩,⟨⟨Z900,(R Z7322 u83 83),Z900,Z900⟩,(R u48 Z2047 48),(R (R Z3131 u53 53) u57 57),(R u81 Z4266 81)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7535 u82 82) u119 119),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 Z2243 48),Z3397,(R u81 Z4546 81)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z6415 u83 83),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u96 Z1561 96),(R u112 Z2436 112),Z3737⟩,⟨⟨(R Z643 u9 9),(R Z7069 u83 83),(R Z643 u9 9),(R Z643 u9 9)⟩,Z1851,Z2946,(R u81 Z4062 81)⟩,⟨⟨(R u21 Z1050 21),Z7363,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3189,(R u81 Z4346 81)⟩,⟨⟨Z1375,(R Z7600 u83 83),Z1375,Z1375⟩,(R u112 Z2281 112),Z3452,(R u81 Z4646 81)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u81 Z4730 81),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1440 96),(R Z7703 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u101 Z2338 101),Z3521⟩,⟨⟨(R u74 Z498 74),(R Z6700 u119 119),(R u74 Z498 74),(R u74 Z498 74)⟩,Z1624,(R u51 (R u49 Z2588 49) 51),Z3860⟩,⟨⟨Z736,(R (R Z7124 u89 89) u119 119),Z736,Z736⟩,(R u101 Z1956 101),(R u51 Z3017 51),(R u81 Z4150 81)⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z7419 u83 83) u119 119),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,Z2198,(R Z3261 u119 119),(R u81 Z4426 81)⟩⟩,⟨⟨⟨Z187,Z5748,Z187,Z187⟩,⟨Z1485,Z7795,Z1485,Z1485⟩,(R u112 Z2376 112),Z3617⟩,⟨⟨(R Z538 u9 9),Z6777,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u96 Z1656 96),(R (R Z2757 u50 50) u53 53),Z3880⟩,⟨⟨Z774,Z7297,Z774,Z774⟩,(R u101 Z2014 101),(R u116 Z3086 116),(R u81 Z4214 81)⟩,⟨⟨(R u96 Z1229 96),Z7473,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2229,Z3326,(R u81 Z4498 81)⟩⟩,⟨⟨⟨Z300,(R Z6293 u82 82),Z300,Z300⟩,(R u32 Z1533 32),(R u48 Z2408 48),Z3699⟩,⟨⟨Z600,Z6854,Z600,Z600⟩,Z1796,(R u51 Z2806 51),(R u81 Z4014 81)⟩,⟨⟨Z941,(R Z7329 u83 83),Z941,Z941⟩,(R u112 Z2061 112),Z3147,(R u81 Z4282 81)⟩,⟨⟨Z1312,(R Z7564 u82 82),Z1312,Z1312⟩,(R u48 Z2253 48),Z3430,(R u81 Z4566 81)⟩⟩,⟨⟨⟨Z353,(R Z6441 u83 83),Z353,Z353⟩,(R u32 Z1577 32),(R u48 Z2458 48),Z3760⟩,⟨⟨Z654,Z7080,Z654,Z654⟩,(R u116 Z1858 116),Z2965,(R u81 Z4078 81)⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R Z7379 u119 119),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3207,(R u81 Z4362 81)⟩,⟨⟨Z1396,(R Z7604 u83 83),Z1396,Z1396⟩,Z2295,Z3462,(R u81 Z4666 81)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4985,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1450 96),(R Z7726 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2344,Z3553⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z6735 u83 83),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,(R u32 Z1642 32),(R u116 Z2671 116),Z3864⟩,⟨⟨Z748,(R Z7141 u119 119),Z748,Z748⟩,(R u101 (R u70 Z1960 70) 101),Z3035,(R u81 Z4166 81)⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R Z7435 u89 89),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,Z2205,(R u48 (R u32 Z3283 32) 48),(R u81 Z4446 81)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z5978 u83 83),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),Z7852,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u112 Z2386 112),Z3632⟩,⟨⟨Z557,(R Z6797 u82 82),Z557,Z557⟩,Z1727,Z2776,Z3884⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7306,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R Z2028 u119 119),(R u116 Z3098 116),(R u81 Z4230 81)⟩,⟨⟨(R u96 Z1238 96),(R (R Z7492 u82 82) u83 83),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2235,Z3335,(R u81 Z4514 81)⟩⟩,⟨⟨⟨Z317,(R (R Z6357 u82 82) u89 89),Z317,Z317⟩,(R u96 Z1547 96),(R u112 Z2428 112),Z3706⟩,⟨⟨Z618,Z7053,Z618,Z618⟩,Z1818,Z2864,(R u81 Z4030 81)⟩,⟨⟨Z990,(R Z7346 u89 89),Z990,Z990⟩,(R u112 Z2070 112),(R (R Z3157 u117 117) u121 121),(R u81 Z4298 81)⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R (R Z7581 u83 83) u89 89),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u48 Z2260 48),Z3436,(R u81 Z4606 81)⟩⟩,⟨⟨⟨(R Z379 u6 6),(R Z6516 u89 89),(R Z379 u6 6),(R Z379 u6 6)⟩,(R u32 Z1581 32),(R u48 Z2471 48),Z3813⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z7091 u82 82) u119 119),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R u116 Z1864 116),Z2985,(R u81 Z4094 81)⟩,⟨⟨(R u21 Z1102 21),(R Z7393 u119 119),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2144,Z3222,(R u81 Z4378 81)⟩,⟨⟨(R (R Z1410 u83 83) u89 89),(R (R Z7627 u83 83) u119 119),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,(R Z2319 u37 37),Z3467,(R u81 Z4682 81)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z5163,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1457 96),(R Z7732 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2351 48),Z3560⟩,⟨⟨Z512,Z6764,Z512,Z512⟩,(R u96 Z1647 96),(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3872⟩,⟨⟨Z763,(R Z7154 u119 119),Z763,Z763⟩,(R u70 Z1970 70),(R (R Z3049 u115 115) u121 121),(R u81 Z4182 81)⟩,⟨⟨(R u32 Z1209 32),(R Z7441 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2214,(R u112 (R u96 Z3309 96) 112),(R u81 Z4466 81)⟩⟩,⟨⟨⟨(R u70 Z287 70),(R Z6118 u83 83),(R u70 Z287 70),(R u70 Z287 70)⟩,Z1519,Z2399,Z3656⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z6809 u83 83),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z1749,(R (R Z2783 u114 114) u117 117),(R u81 Z3978 81)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7313 u82 82),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u48 Z2038 48),Z3109,(R u81 Z4246 81)⟩,⟨⟨(R u96 Z1245 96),(R (R Z7513 u82 82) u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2239,Z3385,(R u81 Z4530 81)⟩⟩,⟨⟨⟨Z334,(R Z6393 u82 82),Z334,Z334⟩,(R u96 Z1557 96),(R u112 Z2432 112),Z3718⟩,⟨⟨Z632,Z7059,Z632,Z632⟩,(R Z1843 u52 52),(R u116 Z2879 116),(R u81 Z4046 81)⟩,⟨⟨(R u116 Z1034 116),(R Z7351 u89 89),(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u112 Z2076 112),Z3180,(R u81 Z4314 81)⟩,⟨⟨Z1368,(R (R Z7587 u83 83) u89 89),Z1368,Z1368⟩,(R u112 Z2274 112),Z3446,(R u81 Z4626 81)⟩⟩,⟨⟨⟨Z385,(R Z6532 u89 89),Z385,Z385⟩,(R u96 Z1601 96),(R u112 Z2475 112),Z3829⟩,⟨⟨(R Z694 u10 10),(R Z7098 u83 83),(R Z694 u10 10),(R Z694 u10 10)⟩,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R Z2994 u114 114) u121 121),(R u81 Z4110 81)⟩,⟨⟨Z1148,(R (R Z7398 u82 82) u83 83),Z1148,Z1148⟩,(R u74 Z2172 74),Z3236,(R u81 Z4394 81)⟩,⟨⟨(R u32 Z1418 32),(R Z7631 u83 83),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u101 Z2330 101),Z3495,(R u81 Z4698 81)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u81 Z4718 81),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u32 Z1426 32),(R Z7698 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u101 Z2335 101),Z3512⟩,⟨⟨Z398,(R Z6640 u119 119),Z398,Z398⟩,(R u96 Z1606 96),(R u112 Z2487 112),Z3848⟩,⟨⟨(R u74 (R u70 Z715 70) 74),(R Z7105 u83 83),(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,(R u101 Z1951 101),Z3006,(R u81 Z4134 81)⟩,⟨⟨(R u21 Z1160 21),(R Z7410 u82 82),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u74 Z2182 74),(R Z3258 u119 119),(R u81 Z4414 81)⟩⟩,⟨⟨⟨Z161,Z5537,Z161,Z161⟩,⟨(R u21 Z1477 21),(R Z7787 u119 119),(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R u48 Z2363 48),Z3614⟩,⟨⟨Z531,Z6772,Z531,Z531⟩,(R u96 Z1652 96),Z2748,Z3877⟩,⟨⟨Z768,(R Z7169 u119 119),Z768,Z768⟩,(R u101 Z2004 101),(R Z3078 u52 52),(R u81 Z4202 81)⟩,⟨⟨(R u32 Z1218 32),Z7459,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2224,Z3322,(R u81 Z4486 81)⟩⟩,⟨⟨⟨(R u70 (R (R Z295 u66 66) u69 69) 70),Z6255,(R u70 (R (R Z295 u66 66) u69 69) 70),(R u70 (R (R Z295 u66 66) u69 69) 70)⟩,(R u32 Z1530 32),(R u48 Z2405 48),Z3680⟩,⟨⟨(R Z591 u10 10),(R (R Z6835 u89 89) u119 119),(R Z591 u10 10),(R Z591 u10 10)⟩,(R u51 Z1773 51),Z2797,(R u81 Z4002 81)⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z7323 u83 83),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,(R u48 Z2048 48),Z3134,(R u81 Z4270 81)⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7538 u82 82),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 Z2247 48),Z3424,(R u81 Z4550 81)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z6424 u83 83),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1572,(R u112 Z2437 112),Z3756⟩,⟨⟨(R Z644 u9 9),(R Z7071 u89 89),(R Z644 u9 9),(R Z644 u9 9)⟩,(R u116 Z1852 116),Z2958,(R u81 Z4066 81)⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R Z7366 u119 119),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3193,(R u81 Z4350 81)⟩,⟨⟨Z1376,(R (R Z7601 u83 83) u119 119),Z1376,Z1376⟩,(R u112 Z2285 112),Z3455,(R u81 Z4650 81)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4768,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1444 96),(R Z7704 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u101 Z2339 101),Z3522⟩,⟨⟨(R u74 Z501 74),Z6732,(R u74 Z501 74),(R u74 Z501 74)⟩,(R u32 Z1630 32),(R u51 (R u49 Z2589 49) 51),Z3861⟩,⟨⟨Z737,(R Z7126 u89 89),Z737,Z737⟩,(R u101 (R u70 Z1957 70) 101),Z3018,(R u81 Z4154 81)⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R Z7421 u83 83),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,Z2200,(R Z3262 u119 119),(R u81 Z4430 81)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5800,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u21 Z1486 21),Z7796,(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u112 Z2377 112),Z3618⟩,⟨⟨Z544,(R Z6780 u83 83),Z544,Z544⟩,(R u96 Z1658 96),(R (R Z2759 u50 50) u53 53),Z3881⟩,⟨⟨Z775,Z7302,Z775,Z775⟩,(R u101 Z2016 101),(R u116 Z3087 116),(R u81 Z4218 81)⟩,⟨⟨(R u96 Z1232 96),Z7482,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2231,Z3327,(R u81 Z4502 81)⟩⟩,⟨⟨⟨Z308,(R Z6308 u89 89),Z308,Z308⟩,(R u32 Z1534 32),(R u48 Z2409 48),Z3701⟩,⟨⟨Z601,(R Z6878 u119 119),Z601,Z601⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z2807,(R u81 Z4018 81)⟩,⟨⟨(R u51 Z954 51),(R Z7330 u83 83),(R u51 Z954 51),(R u51 Z954 51)⟩,(R u112 Z2064 112),(R (R Z3152 u117 117) u121 121),(R u81 Z4286 81)⟩,⟨⟨Z1316,(R Z7566 u82 82),Z1316,Z1316⟩,(R u48 Z2254 48),Z3432,(R u81 Z4578 81)⟩⟩,⟨⟨⟨(R Z374 u6 6),(R Z6444 u83 83),(R Z374 u6 6),(R Z374 u6 6)⟩,(R u32 Z1578 32),(R u48 Z2460 48),Z3761⟩,⟨⟨Z660,Z7081,Z660,Z660⟩,Z1859,(R (R Z2968 u50 50) u57 57),(R u81 Z4082 81)⟩,⟨⟨Z1095,Z7381,Z1095,Z1095⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3208,(R u81 Z4366 81)⟩,⟨⟨Z1405,(R (R Z7614 u83 83) u119 119),Z1405,Z1405⟩,Z2301,Z3463,(R u81 Z4670 81)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4996,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1451 96),(R (R Z7728 u89 89) u119 119),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2348,Z3555⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R Z6737 u89 89),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R u96 Z1643 96),(R u116 Z2672 116),Z3866⟩,⟨⟨Z749,Z7142,Z749,Z749⟩,Z1962,Z3044,(R u81 Z4170 81)⟩,⟨⟨Z1201,(R Z7437 u89 89),Z1201,Z1201⟩,Z2206,(R u48 (R u32 Z3284 32) 48),(R u81 Z4454 81)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6014 u119 119),(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1514 u85 85) u89 89),(R u112 Z2388 112),Z3639⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z6802 u82 82) u119 119),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R (R Z1735 u33 33) u50 50),Z2780,Z3885⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7307 u82 82) u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2030,Z3101,(R u81 Z4234 81)⟩,⟨⟨(R u96 Z1241 96),(R (R (R Z7497 u82 82) u83 83) u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2236,Z3337,(R u81 Z4518 81)⟩⟩,⟨⟨⟨Z318,(R Z6366 u82 82),Z318,Z318⟩,(R u96 Z1548 96),(R u112 Z2429 112),Z3708⟩,⟨⟨Z621,(R Z7055 u83 83),Z621,Z621⟩,Z1822,(R Z2865 u52 52),(R u81 Z4034 81)⟩,⟨⟨Z992,(R Z7348 u89 89),Z992,Z992⟩,(R u112 Z2071 112),Z3158,(R u81 Z4302 81)⟩,⟨⟨Z1360,(R (R (R Z7584 u83 83) u89 89) u119 119),Z1360,Z1360⟩,(R u48 Z2261 48),Z3437,(R u81 Z4614 81)⟩⟩,⟨⟨⟨(R u70 Z380 70),(R Z6524 u89 89),(R u70 Z380 70),(R u70 Z380 70)⟩,(R u32 Z1582 32),(R u112 Z2472 112),Z3823⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z7093 u82 82),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1866,Z2988,(R u81 Z4098 81)⟩,⟨⟨(R u70 Z1137 70),(R Z7394 u119 119),(R u70 Z1137 70),(R u70 Z1137 70)⟩,(R Z2159 u10 10),Z3233,(R u81 Z4382 81)⟩,⟨⟨(R (R Z1412 u83 83) u89 89),(R (R Z7628 u83 83) u119 119),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R u101 Z2326 101),Z3488,(R u81 Z4686 81)⟩⟩⟩,⟨⟨⟨⟨Z141,Z5176,Z141,Z141⟩,⟨(R u96 Z1458 96),Z7739,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2359 48),Z3561⟩,⟨⟨Z518,(R Z6765 u82 82),Z518,Z518⟩,(R u96 Z1648 96),(R u116 (R (R Z2676 u114 114) u115 115) 116),Z3873⟩,⟨⟨Z764,Z7156,Z764,Z764⟩,Z1977,(R (R Z3051 u115 115) u121 121),(R u81 Z4186 81)⟩,⟨⟨(R u32 Z1210 32),(R Z7442 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2217,(R u112 (R u96 Z3310 96) 112),(R u81 Z4470 81)⟩⟩,⟨⟨⟨(R u70 Z288 70),(R Z6119 u83 83),(R u70 Z288 70),(R u70 Z288 70)⟩,(R u32 Z1520 32),Z2401,Z3660⟩,⟨⟨Z565,(R (R Z6814 u83 83) u119 119),Z565,Z565⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z2785 u114 114) u117 117),(R u81 Z3982 81)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7316 u82 82) u119 119),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u48 Z2039 48),Z3115,(R u81 Z4250 81)⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z7518 u82 82) u89 89) u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2240,Z3392,(R u81 Z4534 81)⟩⟩,⟨⟨⟨Z335,(R (R Z6408 u83 83) u89 89),Z335,Z335⟩,(R u96 Z1558 96),(R u112 Z2433 112),Z3719⟩,⟨⟨Z633,(R Z7064 u119 119),Z633,Z633⟩,Z1846,Z2882,(R u81 Z4050 81)⟩,⟨⟨(R u116 Z1035 116),Z7353,(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z2083,Z3181,(R u81 Z4322 81)⟩,⟨⟨Z1371,(R (R Z7593 u83 83) u119 119),Z1371,Z1371⟩,(R u112 Z2275 112),Z3447,(R u81 Z4634 81)⟩⟩,⟨⟨⟨Z386,Z6561,Z386,Z386⟩,(R u96 Z1602 96),(R u112 Z2477 112),Z3830⟩,⟨⟨(R (R Z697 u6 6) u10 10),(R Z7100 u83 83),(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R Z2996 u114 114) u121 121),(R u81 Z4114 81)⟩,⟨⟨(R u21 Z1149 21),(R (R Z7400 u82 82) u89 89),(R u21 Z1149 21),(R u21 Z1149 21)⟩,(R u74 Z2177 74),Z3249,(R u81 Z4398 81)⟩,⟨⟨(R u32 Z1419 32),(R Z7632 u83 83),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2331,Z3496,(R u81 Z4702 81)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u81 Z4722 81),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1430 32),(R Z7700 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u101 Z2336 101),Z3515⟩,⟨⟨Z404,Z6644,Z404,Z404⟩,(R u96 Z1607 96),(R u51 (R u49 Z2586 49) 51),Z3854⟩,⟨⟨Z724,(R Z7106 u83 83),Z724,Z724⟩,(R u101 Z1953 101),Z3009,(R u81 Z4142 81)⟩,⟨⟨(R u21 Z1161 21),(R (R Z7412 u83 83) u89 89),(R u21 Z1161 21),(R u21 Z1161 21)⟩,Z2183,(R Z3259 u119 119),(R u81 Z4418 81)⟩⟩,⟨⟨⟨Z184,Z5592,Z184,Z184⟩,⟨(R u21 Z1483 21),(R Z7791 u119 119),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u48 Z2364 48),Z3615⟩,⟨⟨Z532,(R Z6775 u119 119),Z532,Z532⟩,(R u96 Z1654 96),Z2749,Z3878⟩,⟨⟨Z772,(R Z7294 u83 83),Z772,Z772⟩,(R u101 Z2007 101),(R u116 Z3080 116),(R u81 Z4206 81)⟩,⟨⟨(R u32 Z1219 32),Z7460,(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2225,Z3323,(R u81 Z4490 81)⟩⟩,⟨⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),Z6285,(R u70 (R (R Z296 u66 66) u69 69) 70),(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,(R u32 Z1531 32),(R u48 Z2406 48),Z3684⟩,⟨⟨(R u74 Z593 74),(R Z6837 u89 89),(R u74 Z593 74),(R u74 Z593 74)⟩,(R u51 Z1782 51),(R u51 Z2804 51),(R u81 Z4006 81)⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z7325 u83 83),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,(R u48 Z2050 48),Z3135,(R u81 Z4274 81)⟩,⟨⟨Z1307,(R (R Z7562 u82 82) u119 119),Z1307,Z1307⟩,(R u48 Z2248 48),Z3427,(R u81 Z4558 81)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z6432 u83 83),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u32 Z1575 32),Z2453,Z3758⟩,⟨⟨Z647,Z7073,Z647,Z647⟩,Z1853,Z2959,(R u81 Z4070 81)⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z7368,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,Z2110,Z3201,(R u81 Z4354 81)⟩,⟨⟨Z1380,(R Z7602 u83 83),Z1380,Z1380⟩,(R u112 Z2286 112),Z3456,(R u81 Z4658 81)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4924,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1445 96),(R (R Z7714 u89 89) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2340,Z3524⟩,⟨⟨(R u74 Z504 74),Z6733,(R u74 Z504 74),(R u74 Z504 74)⟩,(R u32 Z1638 32),(R u51 (R u49 Z2590 49) 51),Z3862⟩,⟨⟨Z746,(R Z7133 u119 119),Z746,Z746⟩,(R u101 Z1958 101),Z3031,(R u81 Z4158 81)⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R Z7422 u83 83),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,Z2203,(R u48 (R u32 Z3274 32) 48),(R u81 Z4438 81)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5833,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1502,(R Z7828 u119 119),Z1502,Z1502⟩,(R u112 Z2378 112),Z3619⟩,⟨⟨Z545,Z6791,Z545,Z545⟩,Z1723,Z2774,Z3882⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7303 u119 119),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u101 Z2018 101),(R u116 Z3092 116),(R u81 Z4222 81)⟩,⟨⟨(R u96 Z1235 96),(R Z7484 u119 119),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2232,Z3328,(R u81 Z4506 81)⟩⟩,⟨⟨⟨Z309,Z6348,Z309,Z309⟩,(R u32 Z1535 32),(R u48 Z2410 48),Z3703⟩,⟨⟨(R u74 Z606 74),(R Z6880 u119 119),(R u74 Z606 74),(R u74 Z606 74)⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z2840,(R u81 Z4022 81)⟩,⟨⟨(R Z957 u17 17),(R Z7343 u89 89),(R Z957 u17 17),(R Z957 u17 17)⟩,(R u112 Z2065 112),(R (R Z3153 u117 117) u121 121),(R u81 Z4290 81)⟩,⟨⟨(R Z1330 u10 10),(R (R Z7578 u83 83) u89 89),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u48 Z2255 48),Z3433,(R u81 Z4582 81)⟩⟩,⟨⟨⟨(R Z377 u6 6),(R Z6497 u89 89),(R Z377 u6 6),(R Z377 u6 6)⟩,(R u32 Z1579 32),(R u48 Z2464 48),Z3762⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z7082 u82 82) u83 83),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R u116 Z1860 116),(R (R Z2971 u50 50) u57 57),(R u81 Z4086 81)⟩,⟨⟨(R u21 Z1096 21),Z7390,(R u21 Z1096 21),(R u21 Z1096 21)⟩,Z2136,Z3210,(R u81 Z4370 81)⟩,⟨⟨(R (R Z1407 u83 83) u89 89),(R Z7616 u83 83),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,Z2314,Z3464,(R u81 Z4674 81)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z5055,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1452 96),(R (R Z7729 u89 89) u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2349 48),Z3557⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z6744 u119 119),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,(R u96 Z1644 96),(R u116 Z2673 116),Z3868⟩,⟨⟨Z761,Z7143,Z761,Z761⟩,(R u70 Z1966 70),(R (R Z3046 u115 115) u121 121),(R u81 Z4174 81)⟩,⟨⟨(R u32 Z1203 32),(R Z7439 u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2209,(R u112 (R u96 Z3300 96) 112),(R u81 Z4458 81)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z6111,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,(R (R Z1517 u85 85) u89 89),(R u112 Z2389 112),Z3641⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z6804 u82 82),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R (R Z1736 u33 33) u50 50),(R (R Z2781 u114 114) u117 117),Z3886⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7309 u82 82) u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2032 48),Z3105,(R u81 Z4238 81)⟩,⟨⟨(R u96 Z1242 96),(R (R Z7499 u82 82) u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2237,Z3339,(R u81 Z4522 81)⟩⟩,⟨⟨⟨Z320,(R (R Z6386 u82 82) u119 119),Z320,Z320⟩,(R u96 Z1549 96),(R u112 Z2430 112),Z3710⟩,⟨⟨Z622,(R Z7057 u89 89),Z622,Z622⟩,Z1825,(R Z2866 u52 52),(R u81 Z4038 81)⟩,⟨⟨(R Z1014 u52 52),(R (R Z7349 u89 89) u119 119),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u112 Z2073 112),Z3163,(R u81 Z4306 81)⟩,⟨⟨Z1362,(R (R Z7585 u83 83) u89 89),Z1362,Z1362⟩,(R u112 Z2269 112),Z3439,(R u81 Z4618 81)⟩⟩,⟨⟨⟨(R u70 Z382 70),(R Z6525 u89 89),(R u70 Z382 70),(R u70 Z382 70)⟩,(R u96 Z1599 96),(R u112 Z2473 112),Z3826⟩,⟨⟨Z671,(R (R Z7096 u83 83) u89 89),Z671,Z671⟩,(R u101 Z1899 101),Z2991,(R u81 Z4102 81)⟩,⟨⟨(R u70 Z1141 70),Z7395,(R u70 Z1141 70),(R u70 Z1141 70)⟩,(R Z2162 u10 10),Z3234,(R u81 Z4386 81)⟩,⟨⟨Z1413,(R (R Z7629 u83 83) u119 119),Z1413,Z1413⟩,Z2327,Z3491,(R u81 Z4690 81)⟩⟩⟩,⟨⟨⟨⟨Z158,Z5235,Z158,Z158⟩,⟨Z1463,Z7752,Z1463,Z1463⟩,(R u48 Z2360 48),Z3566⟩,⟨⟨Z519,(R Z6766 u83 83),Z519,Z519⟩,(R u96 Z1649 96),(R u116 (R (R Z2677 u114 114) u115 115) 116),Z3874⟩,⟨⟨Z765,(R Z7163 u119 119),Z765,Z765⟩,Z1996,Z3052,(R u81 Z4190 81)⟩,⟨⟨(R u32 Z1212 32),Z7451,(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2218,Z3317,(R u81 Z4474 81)⟩⟩,⟨⟨⟨(R u70 Z289 70),(R Z6153 u119 119),(R u70 Z289 70),(R u70 Z289 70)⟩,(R u32 Z1521 32),(R u48 Z2402 48),Z3672⟩,⟨⟨(R Z587 u10 10),(R Z6815 u83 83),(R Z587 u10 10),(R Z587 u10 10)⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),(R u51 Z2792 51),(R u81 Z3986 81)⟩,⟨⟨Z894,(R Z7318 u82 82),Z894,Z894⟩,(R u48 Z2041 48),Z3121,(R u81 Z4258 81)⟩,⟨⟨Z1255,(R (R Z7520 u82 82) u89 89),Z1255,Z1255⟩,Z2241,Z3394,(R u81 Z4538 81)⟩⟩,⟨⟨⟨Z336,(R Z6413 u83 83),Z336,Z336⟩,(R u96 Z1559 96),(R u112 Z2434 112),Z3733⟩,⟨⟨Z634,Z7066,Z634,Z634⟩,(R u116 Z1847 116),(R u116 Z2885 116),(R u81 Z4054 81)⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z7355,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,Z2084,Z3182,(R u81 Z4326 81)⟩,⟨⟨Z1372,(R Z7595 u83 83),Z1372,Z1372⟩,(R u112 Z2279 112),Z3449,(R u81 Z4638 81)⟩⟩,⟨⟨⟨Z389,Z6592,Z389,Z389⟩,(R u96 Z1603 96),(R u112 Z2478 112),Z3831⟩,⟨⟨(R u74 (R u70 Z702 70) 74),(R Z7102 u83 83),(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,Z1924,(R (R Z2997 u114 114) u121 121),(R u81 Z4118 81)⟩,⟨⟨(R u21 Z1151 21),(R Z7402 u82 82),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u74 Z2178 74),Z3250,(R u81 Z4402 81)⟩,⟨⟨(R u32 Z1420 32),(R Z7688 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u101 Z2332 101),Z3500,(R u81 Z4706 81)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R u81 Z4726 81),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1432 32),(R (R Z7701 u89 89) u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2337,Z3517⟩,⟨⟨(R u74 Z497 74),(R Z6676 u119 119),(R u74 Z497 74),(R u74 Z497 74)⟩,(R u96 Z1608 96),(R u51 (R u49 Z2587 49) 51),Z3859⟩,⟨⟨Z735,(R Z7123 u89 89),Z735,Z735⟩,(R u101 (R u70 Z1954 70) 101),(R u51 Z3016 51),(R u81 Z4146 81)⟩,⟨⟨(R u21 Z1164 21),(R Z7414 u83 83),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2189,Z3260,(R u81 Z4422 81)⟩⟩,⟨⟨⟨Z185,Z5728,Z185,Z185⟩,⟨(R u21 Z1484 21),(R Z7792 u119 119),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u112 Z2375 112),Z3616⟩,⟨⟨(R Z536 u9 9),Z6776,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u96 Z1655 96),Z2754,Z3879⟩,⟨⟨Z773,(R Z7296 u89 89),Z773,Z773⟩,Z2010,Z3081,(R u81 Z4210 81)⟩,⟨⟨(R u32 Z1221 32),Z7472,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2227,Z3325,(R u81 Z4494 81)⟩⟩,⟨⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z6287,(R u70 (R (R Z298 u66 66) u69 69) 70),(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,(R u32 Z1532 32),(R u48 Z2407 48),Z3697⟩,⟨⟨(R u74 Z595 74),Z6853,(R u74 Z595 74),(R u74 Z595 74)⟩,Z1783,(R u51 Z2805 51),(R u81 Z4010 81)⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R (R Z7328 u83 83) u119 119),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,(R u112 Z2058 112),Z3141,(R u81 Z4278 81)⟩,⟨⟨Z1309,(R (R Z7563 u82 82) u119 119),Z1309,Z1309⟩,(R u48 Z2249 48),Z3428,(R u81 Z4562 81)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z6433 u83 83) u119 119),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u32 Z1576 32),(R u48 Z2456 48),Z3759⟩,⟨⟨Z648,(R Z7078 u119 119),Z648,Z648⟩,(R u116 Z1854 116),Z2962,(R u81 Z4074 81)⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z7369,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3205,(R u81 Z4358 81)⟩,⟨⟨Z1385,(R Z7603 u83 83),Z1385,Z1385⟩,(R u112 Z2287 112),Z3460,(R u81 Z4662 81)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4979,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1446 96),(R Z7716 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u101 Z2341 101),Z3525⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R Z6734 u82 82),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,(R u32 Z1639 32),(R u51 (R u49 Z2591 49) 51),Z3863⟩,⟨⟨Z747,Z7135,Z747,Z747⟩,(R u101 (R u70 Z1959 70) 101),Z3032,(R u81 Z4162 81)⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z7434 u89 89),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,Z2204,(R u48 (R u32 Z3280 32) 48),(R u81 Z4442 81)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5958,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1508,Z7832,Z1508,Z1508⟩,(R u112 Z2385 112),Z3620⟩,⟨⟨Z548,(R (R Z6793 u82 82) u83 83),Z548,Z548⟩,Z1725,Z2775,Z3883⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7305,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2021,(R u116 Z3093 116),(R u81 Z4226 81)⟩,⟨⟨(R u96 Z1236 96),(R Z7485 u119 119),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2234,Z3333,(R u81 Z4510 81)⟩⟩,⟨⟨⟨Z310,(R (R Z6350 u82 82) u83 83),Z310,Z310⟩,(R u96 Z1546 96),(R u48 Z2411 48),Z3704⟩,⟨⟨Z616,Z6881,Z616,Z616⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z2862 u52 52),(R u81 Z4026 81)⟩,⟨⟨Z989,(R Z7344 u89 89),Z989,Z989⟩,(R u112 Z2067 112),(R (R Z3156 u117 117) u121 121),(R u81 Z4294 81)⟩,⟨⟨(R Z1333 u10 10),(R (R Z7579 u83 83) u89 89),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u48 Z2259 48),Z3434,(R u81 Z4586 81)⟩⟩,⟨⟨⟨Z378,(R Z6500 u89 89),Z378,Z378⟩,(R u32 Z1580 32),(R u48 Z2469 48),Z3763⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z7084 u82 82) u89 89),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R u116 Z1863 116),Z2984,(R u81 Z4090 81)⟩,⟨⟨(R u21 Z1100 21),(R Z7392 u119 119),(R u21 Z1100 21),(R u21 Z1100 21)⟩,Z2141,Z3211,(R u81 Z4374 81)⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R Z7625 u83 83),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,Z2318,Z3465,(R u81 Z4678 81)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z5158,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1456 96),(R Z7730 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2350 48),Z3559⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z6745,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,(R u96 Z1645 96),(R u116 Z2674 116),Z3869⟩,⟨⟨Z762,Z7144,Z762,Z762⟩,(R u70 Z1969 70),(R (R Z3047 u115 115) u121 121),(R u81 Z4178 81)⟩,⟨⟨(R u32 Z1206 32),(R (R Z7440 u89 89) u119 119),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2212,(R u112 (R u96 Z3306 96) 112),(R u81 Z4462 81)⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R Z6114 u82 82),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,(R (R Z1518 u85 85) u89 89),(R u112 Z2390 112),Z3654⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z6807 u83 83) u89 89),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R (R Z1737 u33 33) u50 50),(R (R Z2782 u114 114) u117 117),(R u81 Z3974 81)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7311 u82 82),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u48 Z2035 48),Z3108,(R u81 Z4242 81)⟩,⟨⟨(R u96 Z1244 96),(R (R Z7500 u82 82) u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2238,Z3384,(R u81 Z4526 81)⟩⟩,⟨⟨⟨Z326,(R (R Z6388 u82 82) u119 119),Z326,Z326⟩,(R u96 Z1556 96),(R u112 Z2431 112),Z3716⟩,⟨⟨Z628,Z7058,Z628,Z628⟩,Z1840,(R u116 Z2878 116),(R u81 Z4042 81)⟩,⟨⟨(R Z1015 u52 52),(R Z7350 u89 89),(R Z1015 u52 52),(R Z1015 u52 52)⟩,(R u112 Z2074 112),Z3179,(R u81 Z4310 81)⟩,⟨⟨Z1363,(R (R Z7586 u83 83) u89 89),Z1363,Z1363⟩,(R u112 Z2273 112),Z3445,(R u81 Z4622 81)⟩⟩,⟨⟨⟨(R u70 Z383 70),(R Z6528 u89 89),(R u70 Z383 70),(R u70 Z383 70)⟩,(R u96 Z1600 96),(R u112 Z2474 112),Z3828⟩,⟨⟨(R (R Z692 u6 6) u10 10),(R Z7097 u83 83),(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R Z2993 u114 114) u121 121),(R u81 Z4106 81)⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z7397,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R u74 Z2166 74),Z3235,(R u81 Z4390 81)⟩,⟨⟨(R u32 Z1414 32),(R Z7630 u83 83),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u101 Z2329 101),Z3493,(R u81 Z4694 81)⟩⟩⟩,⟨⟨⟨⟨Z159,Z5241,Z159,Z159⟩,⟨Z1466,Z7768,Z1466,Z1466⟩,(R u48 Z2361 48),Z3572⟩,⟨⟨Z522,(R Z6768 u89 89),Z522,Z522⟩,(R u96 Z1650 96),(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3875⟩,⟨⟨Z766,(R Z7167 u119 119),Z766,Z766⟩,(R Z1999 u37 37),Z3075,(R u81 Z4194 81)⟩,⟨⟨(R u32 Z1215 32),(R Z7457 u119 119),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2219,Z3319,(R u81 Z4478 81)⟩⟩,⟨⟨⟨(R u70 Z293 70),(R Z6155 u119 119),(R u70 Z293 70),(R u70 Z293 70)⟩,(R u32 Z1522 32),(R u48 Z2403 48),Z3674⟩,⟨⟨(R Z588 u10 10),(R Z6816 u83 83),(R Z588 u10 10),(R Z588 u10 10)⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2795,(R u81 Z3994 81)⟩,⟨⟨Z897,(R (R Z7321 u83 83) u89 89),Z897,Z897⟩,(R u48 Z2044 48),(R (R Z3130 u53 53) u57 57),(R u81 Z4262 81)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7521 u82 82) u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2242,Z3395,(R u81 Z4542 81)⟩⟩,⟨⟨⟨Z346,(R Z6414 u83 83),Z346,Z346⟩,(R u96 Z1560 96),(R u112 Z2435 112),Z3735⟩,⟨⟨Z638,(R Z7068 u82 82),Z638,Z638⟩,Z1848,(R Z2890 u119 119),(R u81 Z4058 81)⟩,⟨⟨(R u21 Z1044 21),Z7360,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3184,(R u81 Z4338 81)⟩,⟨⟨Z1374,(R Z7598 u83 83),Z1374,Z1374⟩,(R u112 Z2280 112),Z3451,(R u81 Z4642 81)⟩⟩,⟨⟨⟨(R u70 Z391 70),Z6594,(R u70 Z391 70),(R u70 Z391 70)⟩,(R u96 Z1604 96),(R u112 Z2479 112),Z3832⟩,⟨⟨(R u74 Z703 74),(R (R Z7103 u83 83) u119 119),(R u74 Z703 74),(R u74 Z703 74)⟩,(R (R Z1948 u6 6) u37 37),Z2999,(R u81 Z4122 81)⟩,⟨⟨(R u21 Z1152 21),(R (R Z7407 u82 82) u119 119),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u74 Z2180 74),Z3253,(R u81 Z4406 81)⟩,⟨⟨(R u32 Z1424 32),(R (R Z7693 u89 89) u119 119),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2333,Z3505,(R u81 Z4710 81)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20913 ok20913)
