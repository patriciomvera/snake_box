import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s18972 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107761266884616) (lf 57349) (lf 57349)) (node (lf 8120639543) (lf 9076861041537218084932) (lf 8120639543) (lf 8120639543)) (lf 135804116164807) (lf 3391773)) (node (node (lf 25839664226311) (lf 9224263826554996965388) (lf 25839664226311) (lf 25839664226311)) (lf 1728707) (lf 6376087631) (lf 3490145)) (node (node (lf 972878684850667668) (lf 7748515297854340235284) (lf 972878684850667668) (lf 972878684850667668)) (lf 59928551710789) (lf 1974385) (lf 9150512881256066826256)) (node (node (lf 15906218125) (lf 137450094542886) (lf 15906218125) (lf 15906218125)) (lf 16174948553) (lf 9372081034555501134042) (lf 9298276015816687157320))) (node (node (node (lf 4764803079) (lf 9002956938666584981512) (lf 4764803079) (lf 4764803079)) (node (lf 516155) (lf 137452242026566) (lf 516155) (lf 516155)) (lf 8120901717) (lf 3359023)) (node (node (lf 9346855575561) (lf 7305586271203111387150) (lf 9346855575561) (lf 9346855575561)) (lf 4899528711) (lf 17114587295) (lf 3252619)) (node (node (lf 1302559) (lf 129752305074196) (lf 1302559) (lf 1302559)) (lf 114912724033677) (lf 66528305913909) (lf 7822230222052832739358)) (node (node (lf 1450033) (lf 129755928952906) (lf 1450033) (lf 1450033)) (lf 8929206032956583854226) (lf 1139548161054703804) (lf 7453115184498247565320))) (node (node (node (lf 92369178460297) (lf 5534689831825006821388) (lf 92369178460297) (lf 92369178460297)) (node (lf 16980091061) (lf 134154512400466) (lf 16980091061) (lf 16980091061)) (lf 67626072694859) (lf 3227973)) (node (node (lf 99516339626131) (lf 107761669537806) (lf 99516339626131) (lf 99516339626131)) (lf 114912455614661) (lf 1941739) (lf 3441021)) (node (node (lf 3154452519) (lf 8707610882799672016918) (lf 3154452519) (lf 3154452519)) (lf 12322848423588720623686) (lf 13798732086666477617206) (lf 7600977391653600460852)) (node (node (lf 3959873589) (lf 137455329034356) (lf 3959873589) (lf 3959873589)) (lf 134704470319301) (lf 3162371) (lf 9076437670186895654920))) (node (node (node (lf 42333143965709) (lf 1146892) (lf 42333143965709) (lf 42333143965709)) (lf 12819226783) (lf 8389369941) (lf 3162451)) (node (node (lf 100615985504407) (lf 82473304375316) (lf 100615985504407) (lf 100615985504407)) (lf 1486237360156401674) (lf 1135039063399416012) (lf 954870335063883822)) (node (node (lf 11879653513) (lf 9076707893861119770646) (lf 11879653513) (lf 11879653513)) (lf 13893165199) (lf 136905708437688) (lf 9150512902146787754038)) (node (node (lf 7986421815) (lf 9002902928456405270596) (lf 7986421815) (lf 7986421815)) (lf 65426915254355) (lf 3195149) (lf 9224047651573859532808)))) (node (node (node (node (lf 1597579) (lf 7453376393276635529224) (lf 1597579) (lf 1597579)) (node (lf 12416639157) (lf 7748542346939895201862) (lf 12416639157) (lf 12416639157)) (lf 122609976533143) (lf 3359007)) (node (node (lf 81604190059559036492267526) (lf 115458116829196) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1459212463857270853) (lf 6375989279) (lf 3244397)) (node (node (lf 1279072875734867988) (lf 9224254823753788719124) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 59928551661581) (lf 16174948529) (lf 9150512885654113337368)) (node (node (lf 3288719375) (lf 129755526299716) (lf 3288719375) (lf 3288719375)) (lf 50033618231379) (lf 9372076526007534436538) (lf 9150539936938691559502))) (node (node (node (lf 2617434119) (lf 134149546344456) (lf 2617434119) (lf 2617434119)) (node (lf 16778772667) (lf 9224471024023693590598) (lf 16778772667) (lf 16778772667)) (lf 16711885015) (lf 3277107)) (node (node (lf 97316510998665) (lf 107761669537806) (lf 97316510998665) (lf 97316510998665)) (lf 12027664488512367419398) (lf 1827025) (lf 3408249)) (node (node (lf 104464276177038) (lf 9003074038853966594068) (lf 104464276177038) (lf 104464276177038)) (lf 130306960629901) (lf 1675407238955171892) (lf 9150666011339979096094)) (node (node (lf 7583703087) (lf 1720402) (lf 7583703087) (lf 7583703087)) (lf 64327672045651) (lf 1720444884832141374) (lf 9002641686692668473352))) (node (node (node (lf 1138699) (lf 7748299120674179547148) (lf 1138699) (lf 1138699)) (node (lf 9298010295745849426076) (lf 9076861049233799479378) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 122610245066955) (lf 3211591)) (node (node (lf 117110136348821) (lf 7748542316153569624078) (lf 117110136348821) (lf 117110136348821)) (lf 119310502125705) (lf 1925323) (lf 3473791)) (node (node (lf 3691307015) (lf 7748515298953851863062) (lf 3691307015) (lf 3691307015)) (lf 114912858300559) (lf 140204310421687) (lf 8855364995867386429492)) (node (node (lf 1482805) (lf 108862791794726) (lf 1482805) (lf 1482805)) (lf 119311307415701) (lf 3260675) (lf 7748299118475156291592))) (node (node (node (lf 81000834017453136196747268) (lf 137448349712396) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 499769) (lf 8389369885) (lf 3293523)) (node (node (lf 118209782210711) (lf 91269397528596) (lf 118209782210711) (lf 118209782210711)) (lf 129207314784459) (lf 1135039063399170220) (lf 954875284275494988)) (node (node (lf 163831125213194) (lf 134150485868566) (lf 163831125213194) (lf 163831125213194)) (lf 5436465225) (lf 2056315) (lf 9298276005921082507318)) (node (node (lf 7986405415) (lf 9076707919149887209540) (lf 7986405415) (lf 7986405415)) (lf 47834326425623) (lf 3162383) (lf 115457848393736)))) (node (node (node (node (lf 1409359877) (lf 9002902895471056437256) (lf 1409359877) (lf 1409359877)) (node (lf 12416622761) (lf 9076707920249398837318) (lf 12416622761) (lf 12416622761)) (lf 9076798002144061571222) (lf 3162411)) (node (node (lf 96217938911371) (lf 135249326424076) (lf 96217938911371) (lf 96217938911371)) (lf 117111747322053) (lf 14967070927) (lf 3375473)) (node (node (lf 121506572181645) (lf 8707754996888236507156) (lf 121506572181645) (lf 121506572181645)) (lf 114912724082829) (lf 16443662547) (lf 6715389547731715719196)) (node (node (lf 97318524477583) (lf 111063962566726) (lf 97318524477583) (lf 97318524477583)) (lf 185823505596499) (lf 14020088513050675347548) (lf 9298276019115222040654))) (node (node (node (lf 40133315338247) (lf 9076861008551869251592) (lf 40133315338247) (lf 40133315338247)) (node (lf 8389107765) (lf 9076743951245441122378) (lf 8389107765) (lf 8389107765)) (lf 14564368537) (lf 3350935)) (node (node (lf 10134659219) (lf 1163278) (lf 10134659219) (lf 10134659219)) (lf 117661167575234) (lf 122060556402896) (lf 3539321)) (node (node (lf 12148121769) (lf 108861718052886) (lf 12148121769) (lf 12148121769)) (lf 8707854109071898132620) (lf 1117027414004367540) (lf 7822239241346715402292)) (node (node (lf 11879702673) (lf 137453047332946) (lf 11879702673) (lf 11879702673)) (lf 64327672045637) (lf 140204578889919) (lf 5534662808028219293704))) (node (node (node (lf 122891) (lf 9224038646573628030988) (lf 122891) (lf 122891)) (node (lf 4228341791) (lf 135255768875116) (lf 4228341791) (lf 4228341791)) (lf 1126021967399051474) (lf 3195211)) (node (node (lf 954862087519248530) (lf 9002956941965119864846) (lf 954862087519248530) (lf 954862087519248530)) (lf 936859236700815496) (lf 62129722466349) (lf 963877533110681628)) (node (node (lf 11678318759) (lf 7453376400973216923670) (lf 11678318759) (lf 11678318759)) (lf 122609439695047) (lf 1144050661371592886) (lf 9150539922645040398388)) (node (node (lf 7852171285) (lf 115459861659686) (lf 7852171285) (lf 7852171285)) (lf 134704470204565) (lf 3350935) (lf 9076464691784659927048))) (node (node (node (lf 112711552868493) (lf 107761535320076) (lf 112711552868493) (lf 112711552868493)) (lf 1564849) (lf 14832853149) (lf 3359063)) (node (node (lf 963870386419859607) (lf 115458653700116) (lf 963870386419859607) (lf 963870386419859607)) (lf 8043708269824413548682) (lf 17114685615) (lf 1144030866671910996)) (node (node (lf 7315365933) (lf 107763280150566) (lf 7315365933) (lf 7315365933)) (lf 5436416017) (lf 1702428837122097210) (lf 8043735281518988918842)) (node (node (lf 135802102669479) (lf 9002956971651933814852) (lf 135802102669479) (lf 135802102669479)) (lf 119311441748167) (lf 3490065) (lf 135249057988616)))) (node (node (node (node (lf 4630683653) (lf 9002920909869565952008) (lf 4630683653) (lf 4630683653)) (node (lf 16711622825) (lf 9224317901636362715206) (lf 16711622825) (lf 16711622825)) (lf 1777753) (lf 3309867)) (node (node (lf 927828394321764490) (lf 9076897039547911536652) (lf 927828394321764490) (lf 927828394321764490)) (lf 116561924366530) (lf 17114587351) (lf 3178869)) (node (node (lf 120956816359564) (lf 111060607123476) (lf 120956816359564) (lf 120956816359564)) (lf 130306960629963) (lf 1126035163149394130) (lf 9298077833243826683932)) (node (node (lf 12819226791) (lf 135253218738246) (lf 12819226791) (lf 12819226791)) (lf 133605092909203) (lf 139105067245789) (lf 5534653800828964536328))) (node (node (node (lf 79791760605869319544422404) (lf 7231763265011608305676) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12685107373) (lf 135253487173706) (lf 12685107373) (lf 12685107373)) (lf 1794139) (lf 3473729)) (node (node (lf 1220629) (lf 137448483930126) (lf 1220629) (lf 1220629)) (lf 48933166964805) (lf 16242262210) (lf 3277179)) (node (node (lf 1474728) (lf 134150485868566) (lf 1474728) (lf 1474728)) (lf 44535523139655) (lf 8121147479) (lf 9150422829054728552500)) (node (node (lf 16174686381) (lf 2048122) (lf 16174686381) (lf 16174686381)) (lf 134704738771155) (lf 17114783967) (lf 7453124191697502322696))) (node (node (node (lf 13624254603) (lf 7748308127873434304524) (lf 13624254603) (lf 13624254603)) (node (lf 17114325179) (lf 137455463252086) (lf 17114325179) (lf 17114325179)) (lf 6241869909) (lf 3342667)) (node (node (lf 10256777044238889312262) (lf 135249460641806) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 1663051) (lf 1639378441399271468) (lf 963877533244899358)) (node (node (lf 11879653543) (lf 9224263832052555104278) (lf 11879653543) (lf 11879653543)) (lf 122609439694991) (lf 1693419988264353848) (lf 9298140896832749518900)) (node (node (lf 16443220149) (lf 135251071254566) (lf 16443220149) (lf 16443220149)) (lf 9002984002601856041108) (lf 3547567) (lf 7748308125674411048968))) (node (node (node (lf 918828891648401546) (lf 7748524300655548481548) (lf 918828891648401546) (lf 918828891648401546)) (lf 104466222612656) (lf 16980353229) (lf 3342687)) (node (node (lf 10330573028832560988168) (lf 135249863294996) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1679437) (lf 139654084772014) (lf 6715389541134645952528)) (node (node (lf 15906250925) (lf 1359910) (lf 15906250925) (lf 15906250925)) (lf 16174948559) (lf 140204578857179) (lf 9150566947541339553850)) (node (node (lf 855785096552431766) (lf 134153572876356) (lf 855785096552431766) (lf 855785096552431766)) (lf 119311441649815) (lf 3211543) (lf 91268592222216))))) (node (node (node (node (node (lf 90117) (lf 9002893888271801679880) (lf 90117) (lf 90117)) (node (lf 3825639449) (lf 9076897070334237114436) (lf 3825639449) (lf 3825639449)) (lf 118211661586583) (lf 3473693)) (node (node (lf 25840603766799) (lf 7748542315054057996300) (lf 25840603766799) (lf 25840603766799)) (lf 1613893) (lf 6376087583) (lf 3514795)) (node (node (lf 972878684850667656) (lf 107762072190996) (lf 972878684850667656) (lf 972878684850667656)) (lf 42336231399437) (lf 202317723467824) (lf 9372062961325334003728)) (node (node (lf 1062952877965025420) (lf 111063828348996) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14027399313) (lf 9372081034555501134010) (lf 9150512914241415659596))) (node (node (node (lf 1543626759) (lf 9076743914961557405704) (lf 1543626759) (lf 1543626759)) (node (lf 1007675) (lf 9076861042636729712710) (lf 1007675) (lf 1007675)) (lf 8120901657) (lf 3522863)) (node (node (lf 26939175837705) (lf 82472901722126) (lf 26939175837705) (lf 26939175837705)) (lf 5839118407) (lf 1585318752055656528) (lf 3277175)) (node (node (lf 1288081174635470870) (lf 134150351650836) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 130306960629957) (lf 68727329169461) (lf 9150395795362336374814)) (node (node (lf 3288719405) (lf 134153975529546) (lf 3288719405) (lf 3288719405)) (lf 8929206034056095482002) (lf 1139548161054572732) (lf 7748263089678137262088))) (node (node (node (lf 109961364504713) (lf 81373255860236) (lf 109961364504713) (lf 109961364504713)) (node (lf 12684992669) (lf 135254024044626) (lf 12684992669) (lf 12684992669)) (lf 12765696389844770185290) (lf 3260741)) (node (node (lf 117108525670547) (lf 9002893891570336563214) (lf 117108525670547) (lf 117108525670547)) (lf 119310502125765) (lf 16846266603) (lf 3473789)) (node (node (lf 30239724199943) (lf 9076545764274534137878) (lf 30239724199943) (lf 30239724199943)) (lf 12322848423588720590862) (lf 140204444672215) (lf 9150503893848021368884)) (node (node (lf 20535754804) (lf 7453367402570055188518) (lf 20535754804) (lf 20535754804)) (lf 117112149942421) (lf 3187075) (lf 5534689829625983565832))) (node (node (node (lf 42334217674757) (lf 129751768203276) (lf 42334217674757) (lf 42334217674757)) (lf 17114325167) (lf 6241820701) (lf 3195219)) (node (node (lf 118209782161559) (lf 7231799298206673846292) (lf 118209782161559) (lf 118209782161559)) (lf 1486237360290619402) (lf 1135039063399415980) (lf 954870335600754742)) (node (node (lf 12416524425) (lf 115458787917846) (lf 12416524425) (lf 12416524425)) (lf 14966972559) (lf 1121531563521802424) (lf 9298086854736732602422)) (node (node (lf 4228309031) (lf 7748542345840383574084) (lf 4228309031) (lf 4228309031)) (lf 48934106587159) (lf 3244301) (lf 107761266884616)))) (node (node (node (node (lf 1597587) (lf 7748524298456525225992) (lf 1597587) (lf 1597587)) (node (lf 12416639145) (lf 111063962566726) (lf 12416639145) (lf 12416639145)) (lf 135804116066455) (lf 3490079)) (node (node (lf 81605370723237347941498886) (lf 9002956940865608237068) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1459208065542299652) (lf 8523603999) (lf 3309933)) (node (node (lf 1279072875734867980) (lf 7453376399873705295892) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 100344827939109294114897932) (lf 132506990543024) (lf 6346391615862070296604)) (node (node (lf 4228243495) (lf 134153572876356) (lf 4228243495) (lf 4228243495)) (lf 1522266157846528083) (lf 2072701) (lf 9298113889528636407886))) (node (node (node (lf 4764917767) (lf 135249057988616) (lf 4764917767) (lf 4764917767)) (node (lf 1548349) (lf 9224480031222948347974) (lf 1548349) (lf 1548349)) (lf 14564384921) (lf 3309875)) (node (node (lf 936845489248256140) (lf 108861181181966) (lf 936845489248256140) (lf 936845489248256140)) (lf 118211393167559) (lf 1810649) (lf 3424633)) (node (node (lf 122056462221454) (lf 9224470996535902896148) (lf 122056462221454) (lf 122056462221454)) (lf 8707854109071898132676) (lf 139104664330421) (lf 7527109346167288709164)) (node (node (lf 7583703057) (lf 129756465823826) (lf 7583703057) (lf 7583703057)) (lf 64327135158341) (lf 14093884496544902398014) (lf 9076428662987640897544))) (node (node (node (lf 1006739467) (lf 81373255860236) (lf 1006739467) (lf 1006739467)) (node (lf 1564735) (lf 9076897078030818508882) (lf 1564735) (lf 1564735)) (lf 138003676356811) (lf 3342663)) (node (node (lf 810733705035423890) (lf 111060204470286) (lf 810733705035423890) (lf 810733705035423890)) (lf 114912455598217) (lf 16846250187) (lf 3506559)) (node (node (lf 10846928735012546469894) (lf 107762206408726) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 14027448519) (lf 140204310192311) (lf 9150512901047276126260)) (node (node (lf 3825639445) (lf 111061815083046) (lf 3825639445) (lf 3825639445)) (lf 134704738771093) (lf 3293443) (lf 81372987424776))) (node (node (node (lf 95118293049483) (lf 7748380185467472363532) (lf 95118293049483) (lf 95118293049483)) (lf 1441185969646010416) (lf 14832853205) (lf 3342675)) (node (node (lf 819742003801809042) (lf 107762072190996) (lf 819742003801809042) (lf 819742003801809042)) (lf 120410282221707) (lf 17114734767) (lf 963882483530252364)) (node (node (lf 163831125229578) (lf 135249997512726) (lf 163831125229578) (lf 163831125229578)) (lf 7583965263) (lf 69827377979451) (lf 9298059835337991585850)) (node (node (lf 7986405399) (lf 9224281871739832057924) (lf 7986405399) (lf 7986405399)) (lf 65426781003799) (lf 3211535) (lf 1114120)))) (node (node (node (node (lf 4630585349) (lf 9224263824355973709832) (lf 4630585349) (lf 4630585349)) (node (lf 12416622745) (lf 9224281872839343685702) (lf 12416622745) (lf 12416622745)) (lf 9076770979996205891734) (lf 3195179)) (node (node (lf 113811198697611) (lf 137448349712396) (lf 113811198697611) (lf 113811198697611)) (lf 954875284611965122) (lf 17114587355) (lf 3457393)) (node (node (lf 121508719730837) (lf 9002902902068126203924) (lf 121508719730837) (lf 121508719730837)) (lf 121509793849541) (lf 16846348531) (lf 6862963500321660567580)) (node (node (lf 11879702695) (lf 115462009143366) (lf 11879702695) (lf 11879702695)) (lf 120410953392339) (lf 14020088513050675216444) (lf 9372063014101892137072))) (node (node (node (lf 79790579942186610048679940) (lf 9076897037348888281096) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8389107757) (lf 9224317903835385970762) (lf 8389107757) (lf 8389107757)) (lf 16711885001) (lf 3375425)) (node (node (lf 14161191059) (lf 129751902421006) (lf 14161191059) (lf 14161191059)) (lf 117661570228418) (lf 1990891) (lf 3187075)) (node (node (lf 12081004712) (lf 115458787917846) (lf 12081004712) (lf 12081004712)) (lf 8707854107422429315212) (lf 1135041812513849524) (lf 9150404814656219037748)) (node (node (lf 16174686383) (lf 1933420) (lf 16174686383) (lf 16174686383)) (lf 64327135043605) (lf 17114816735) (lf 78074452492296))) (node (node (node (lf 5033287691) (lf 82472767504396) (lf 5033287691) (lf 5033287691)) (node (lf 12819325111) (lf 137454792163436) (lf 12819325111) (lf 12819325111)) (lf 1126021967399051466) (lf 3244363)) (node (node (lf 954862087519273109) (lf 9076743918260092289038) (lf 954862087519273109) (lf 954862087519273109)) (lf 972888033719779464) (lf 68726792233005) (lf 900827138461597726)) (node (node (lf 12215189671) (lf 108861718052886) (lf 12215189671) (lf 12215189671)) (lf 13893198023) (lf 1144050111280234678) (lf 9298113875234985246772)) (node (node (lf 12416622741) (lf 8707809049979369701414) (lf 12416622741) (lf 12416622741)) (lf 9003002018649834406084) (lf 3449251) (lf 82472499068936))) (node (node (node (lf 112711552966797) (lf 9076680866765797359628) (lf 112711552966797) (lf 112711552966797)) (lf 1548473) (lf 14832804045) (lf 3490135)) (node (node (lf 963870386419851410) (lf 1212436) (lf 963870386419851410) (lf 963870386419851410)) (lf 8634004080183119200394) (lf 15772278959) (lf 1144031966183538774)) (node (node (lf 7315234829) (lf 108862791794726) (lf 7315234829) (lf 7315234829)) (lf 7583965201) (lf 1702429936633724986) (lf 9150539925943575281722)) (node (node (lf 105015642742935) (lf 9076743947946906239044) (lf 105015642742935) (lf 105015642742935)) (lf 135804250415315) (lf 3178773) (lf 137448081276936)))) (node (node (node (node (lf 1006706695) (lf 9076707886164538376200) (lf 1006706695) (lf 1006706695)) (node (lf 16711622809) (lf 129755660517446) (lf 16711622809) (lf 16711622809)) (lf 5973401685) (lf 3326251)) (node (node (lf 927837190414786698) (lf 9224470992137856385036) (lf 927837190414786698) (lf 927837190414786698)) (lf 1630279) (lf 14967038111) (lf 3309941)) (node (node (lf 120958896808084) (lf 9076707892761608142868) (lf 120958896808084) (lf 120958896808084)) (lf 121509793849485) (lf 2007157) (lf 9150512887853136592924)) (node (node (lf 11745419407) (lf 137452242026566) (lf 11745419407) (lf 11745419407)) (lf 8929206034056162730178) (lf 139105067245757) (lf 76974940848136))) (node (node (node (lf 92919001391241) (lf 7453124193896525578252) (lf 92919001391241) (lf 92919001391241)) (node (lf 12685107357) (lf 137452510462026) (lf 12685107357) (lf 12685107357)) (lf 51133398278219) (lf 3522881)) (node (node (lf 29139004497941) (lf 7231871352502177021966) (lf 29139004497941) (lf 29139004497941)) (lf 40136939708425) (lf 974919) (lf 3342715)) (node (node (lf 1474732) (lf 135249997512726) (lf 1474732) (lf 1474732)) (lf 44535523139599) (lf 8121147447) (lf 9297996781644673400884)) (node (node (lf 11879653521) (lf 134156257230956) (lf 11879653521) (lf 11879653521)) (lf 119311307530389) (lf 17114783935) (lf 7748272096877392019464))) (node (node (node (lf 13624270987) (lf 82472767504396) (lf 13624270987) (lf 13624270987)) (node (lf 12819292335) (lf 9076897092324469669996) (lf 12819292335) (lf 12819292335)) (lf 6241869901) (lf 3490125)) (node (node (lf 10256777044239291965446) (lf 137448483930126) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 50033081294923) (lf 139104396091597) (lf 1135014319085289502)) (node (node (lf 12416524455) (lf 7748542320551616135190) (lf 12416524455) (lf 12416524455)) (lf 13893197967) (lf 1693419988130136120) (lf 9150666023434607001652)) (node (node (lf 16443154581) (lf 137450094542886) (lf 16443154581) (lf 16443154581)) (lf 9003002017000365523092) (lf 3178761) (lf 82472499068936))) (node (node (node (lf 918828892453707914) (lf 108861046964236) (lf 918828892453707914) (lf 918828892453707914)) (lf 1614019) (lf 14832738461) (lf 3375457)) (node (node (lf 84122774184073) (lf 137448886583316) (lf 84122774184073) (lf 84122774184073)) (lf 44535388921925) (lf 131957100495022) (lf 6862963493724590800912)) (node (node (lf 130304007577741) (lf 129753513033766) (lf 130304007577741) (lf 130304007577741)) (lf 14027432137) (lf 140204578857147) (lf 9298140900131284402234)) (node (node (lf 1107989974287311014) (lf 135253084520516) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 122609976631495) (lf 3277079) (lf 7305793433487435923464))))) (node (node (node (node (node (lf 141837671120900) (lf 9076680864566774104072) (lf 141837671120900) (lf 141837671120900)) (node (lf 8120639541) (lf 9224471022924181962820) (lf 8120639541) (lf 8120639541)) (lf 135804116164759) (lf 3490077)) (node (node (lf 43433863553039) (lf 111060070252556) (lf 43433863553039) (lf 43433863553039)) (lf 46734412161093) (lf 6376054863) (lf 3539297)) (node (node (lf 972878684850651272) (lf 8707745989688981749780) (lf 972878684850651272) (lf 972878684850651272)) (lf 59929625469003) (lf 16175177937) (lf 7600869289869380583448)) (node (node (lf 1433647) (lf 115461874925636) (lf 1433647) (lf 1433647)) (lf 16174948497) (lf 9372081034554964132026) (lf 9150539935839179931724))) (node (node (node (lf 2617368583) (lf 9224317867551502254088) (lf 2617368583) (lf 2617368583)) (node (lf 12752224443) (lf 9224434995226674561094) (lf 12752224443) (lf 12752224443)) (lf 14564384981) (lf 3162419)) (node (node (lf 10035389090457605750792) (lf 9224047654872394416142) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 5302181895) (lf 1827037) (lf 3309943)) (node (node (lf 10551960982613777367054) (lf 135249863294996) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 121509793800333) (lf 1675407239156768852) (lf 9297969747952281223198)) (node (node (lf 3288719401) (lf 135253487173706) (lf 3288719401) (lf 3288719401)) (lf 1744981) (lf 1139548160517701820) (lf 76974940848136))) (node (node (node (lf 109962438246537) (lf 7231790286609372577804) (lf 109962438246537) (lf 109962438246537)) (node (lf 16980091053) (lf 137453047332946) (lf 16980091053) (lf 16980091053)) (lf 121510733439179) (lf 3293509)) (node (node (lf 99516339658901) (lf 108861181181966) (lf 99516339658901) (lf 99516339658901)) (lf 110514274869385) (lf 15906726091) (lf 3506557)) (node (node (lf 3691372583) (lf 9224119716864478986262) (lf 3691372583) (lf 3691372583)) (lf 114912858300615) (lf 140204444672183) (lf 7822347327737772490804)) (node (node (lf 20535787572) (lf 7748515307749944885286) (lf 20535787572) (lf 20535787572)) (lf 134704470319253) (lf 3195139) (lf 7231790284410349322248))) (node (node (node (lf 81000833945388945089052676) (lf 134149814779916) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 17114325151) (lf 8389369933) (lf 3227987)) (node (node (lf 100615985488019) (lf 7748308132271480815636) (lf 100615985488019) (lf 100615985488019)) (lf 120410416455883) (lf 1080994218401956012) (lf 963880284506996808)) (node (node (lf 828759099802173576) (lf 9002956946363166375958) (lf 828759099802173576) (lf 828759099802173576)) (lf 8191291231262545068174) (lf 136905708208312) (lf 9150539923744552026166)) (node (node (lf 7986470967) (lf 111063828348996) (lf 7986470967) (lf 7986470967)) (lf 65427317907539) (lf 3293453) (lf 108860778528776)))) (node (node (node (node (lf 13020315786) (lf 108860778528776) (lf 13020315786) (lf 13020315786)) (node (lf 12416639129) (lf 8707773038774536716358) (lf 12416639129) (lf 12416639129)) (lf 9076798002144061571270) (lf 3522847)) (node (node (lf 81605370723245044522893318) (lf 9224317869750525509644) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 1459212463588810756) (lf 105785658223678075989245982) (lf 3342701)) (node (node (lf 10478164998020038557708) (lf 7748524305053594992660) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 114912724082885) (lf 16577896691) (lf 9150296715071022415900)) (node (node (lf 3154436111) (lf 135253084520516) (lf 3154436111) (lf 3154436111)) (lf 185823237144659) (lf 68727732084845) (lf 9150666037728258162766))) (node (node (node (lf 4765048839) (lf 137448081276936) (lf 4765048839) (lf 4765048839)) (node (lf 4094124061) (lf 115462277578826) (lf 4094124061) (lf 4094124061)) (lf 14564368585) (lf 3326259)) (node (node (lf 936845489248256136) (lf 111060204470286) (lf 936845489248256136) (lf 936845489248256136)) (lf 963883583378350274) (lf 1810641) (lf 3449251)) (node (node (lf 122058542669974) (lf 91269531746326) (lf 122058542669974) (lf 122058542669974)) (lf 8117504253868195217548) (lf 1135043461982863572) (lf 9298077842039919706156)) (node (node (lf 11879702701) (lf 134154512400466) (lf 11879702701) (lf 11879702701)) (lf 46734814781461) (lf 1720444884563509310) (lf 9224002615577585745928))) (node (node (node (lf 106507) (lf 9002677717688710758412) (lf 106507) (lf 106507)) (node (lf 4228341815) (lf 9224471030620763357266) (lf 4228341815) (lf 4228341815)) (lf 138003407855819) (lf 3375433)) (node (node (lf 954848893111279762) (lf 9002920913168100835342) (lf 954848893111279762) (lf 954848893111279762)) (lf 119310502109321) (lf 1941613) (lf 3539327)) (node (node (lf 100617059377319) (lf 9002893895968383074326) (lf 100617059377319) (lf 100617059377319)) (lf 114912858267791) (lf 1144050661371822294) (lf 9298086853637220974644)) (node (node (lf 7852204085) (lf 8707773021182350671910) (lf 7852204085) (lf 7852204085)) (lf 134705007206597) (lf 3318163) (lf 8707529810309797806088))) (node (node (node (lf 112710479093899) (lf 91268860657676) (lf 112710479093899) (lf 112710479093899)) (lf 1564861) (lf 14832853197) (lf 3391829)) (node (node (lf 963857191877664914) (lf 108861583835156) (lf 963857191877664914) (lf 963857191877664914)) (lf 129207314800843) (lf 16174932143) (lf 1144026468625399884)) (node (node (lf 1417261) (lf 137449020801046) (lf 1417261) (lf 1417261)) (lf 5436448841) (lf 68727731871803) (lf 9150512904345811009594)) (node (node (lf 93696104730989123407757334) (lf 115461874925636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 103367511432038939215151174) (lf 3244303) (lf 129751499767816)))) (node (node (node (node (lf 1409392645) (lf 7748542312855034740744) (lf 1409392645) (lf 1409392645)) (node (lf 16711622837) (lf 115462009143366) (lf 16711622837) (lf 16711622837)) (lf 9076798002144061472918) (lf 3244331)) (node (node (lf 113811198828687) (lf 9003074034455920082956) (lf 113811198828687) (lf 113811198828687)) (lf 112163609419970) (lf 14967070879) (lf 3482023)) (node (node (lf 121508719730829) (lf 9076689878363098628116) (lf 121508719730829) (lf 121508719730829)) (lf 130305886871749) (lf 16577880275) (lf 9297933718055750565916)) (node (node (lf 11879702671) (lf 1622086) (lf 11879702671) (lf 11879702671)) (lf 133605361361107) (lf 14020088513050138345532) (lf 5239505895649074839560))) (node (node (node (lf 79791760533807327459983364) (lf 9224479997138087886856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8389107741) (lf 129755928952906) (lf 8389107741) (lf 8389107741)) (lf 14564270233) (lf 3408193)) (node (node (lf 14161207443) (lf 134149948997646) (lf 14161207443) (lf 14161207443)) (lf 1646665) (lf 1925315) (lf 3219847)) (node (node (lf 12081004712) (lf 1228822) (lf 12081004712) (lf 12081004712)) (lf 8707854109071898083468) (lf 1135043461982617780) (lf 9297978767246163886132)) (node (node (lf 11879686313) (lf 1998964) (lf 11879686313) (lf 11879686313)) (lf 102762974726248130400518164) (lf 17114816703) (lf 7231763262812585050120))) (node (node (node (lf 614411) (lf 6124994649384040972300) (lf 614411) (lf 614411)) (node (lf 12819325103) (lf 135256305746036) (lf 12819325103) (lf 12819325103)) (lf 1126020867820241098) (lf 3260747)) (node (node (lf 1237015) (lf 129751902421006) (lf 1237015) (lf 1237015)) (lf 972891882211819656) (lf 1639378441600868396) (lf 918841536971112478)) (node (node (lf 12215238823) (lf 8707754997987748134934) (lf 12215238823) (lf 12215238823)) (lf 113813078204559) (lf 66528440393817) (lf 9150548929844295155764)) (node (node (lf 16443187381) (lf 129753513033766) (lf 16443187381) (lf 16443187381)) (lf 8117540287063797563540) (lf 3482023) (lf 7305586267904576503816))) (node (node (node (lf 774704907479523466) (lf 9224254819355742208012) (lf 774704907479523466) (lf 774704907479523466)) (lf 1548465) (lf 16980353237) (lf 3359067)) (node (node (lf 1253401) (lf 129752305074196) (lf 1253401) (lf 1253401)) (lf 8634058123378647646346) (lf 17114456239) (lf 1144052856904466556)) (node (node (lf 11068532865974057410572) (lf 111061815083046) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 14027448525) (lf 140204713140467) (lf 9298113878533520130106)) (node (node (lf 135802505322663) (lf 9224317900536851087428) (lf 135802505322663) (lf 135802505322663)) (lf 119311441748119) (lf 3277077) (lf 7231871349203642138632)))) (node (node (node (node (lf 1543577607) (lf 115457848393736) (lf 1543577607) (lf 1543577607)) (node (lf 1531963) (lf 134153707094086) (lf 1531963) (lf 1531963)) (lf 5973401673) (lf 3391789)) (node (node (lf 927837191354318991) (lf 81373390077966) (lf 927837191354318991) (lf 927837191354318991)) (lf 43435608825863) (lf 17114587343) (lf 3342709)) (node (node (lf 120958896808076) (lf 115458653700116) (lf 120958896808076) (lf 120958896808076)) (lf 130305886871693) (lf 68727597867093) (lf 9298113862040845713436)) (node (node (lf 12819226767) (lf 115462277578826) (lf 12819226767) (lf 12819226767)) (lf 8043744303020015894674) (lf 139105067049149) (lf 7231754255613330292744))) (node (node (node (lf 110512261177481) (lf 7748272099076415275020) (lf 110512261177481) (lf 110512261177481)) (node (lf 12685058221) (lf 9224480033421971603530) (lf 12685058221) (lf 12685058221)) (lf 52232909905995) (lf 3547567)) (node (node (lf 46731190542357) (lf 7748380186566983991310) (lf 46731190542357) (lf 46731190542357)) (lf 48933166948361) (lf 974887) (lf 3391869)) (node (node (lf 1368103) (lf 137449020801046) (lf 1368103) (lf 1368103)) (lf 43435743043599) (lf 8523800631) (lf 7822320306140008218676)) (node (node (lf 16174686377) (lf 137454792163436) (lf 16174686377) (lf 16174686377)) (lf 121510330785989) (lf 140204310257855) (lf 78074452492296))) (node (node (node (lf 111060205011083) (lf 91268860657676) (lf 111060205011083) (lf 111060205011083)) (lf 12819292319) (lf 8389369947) (lf 3359055)) (node (node (lf 100615582834835) (lf 9003074035555431710734) (lf 100615582834835) (lf 100615582834835)) (lf 1486237360290627659) (lf 132507057627309) (lf 954870334661230632)) (node (node (lf 11342766217) (lf 111060741341206) (lf 11342766217) (lf 11342766217)) (lf 14966972615) (lf 136905775554745) (lf 9298239976024551850036)) (node (node (lf 1098981675520925844) (lf 108864805060676) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 9003002018649834291348) (lf 3211529) (lf 8707538817509052563464))) (node (node (node (lf 918828892453732493) (lf 8707754992490189996044) (lf 918828892453732493) (lf 918828892453732493)) (lf 1630403) (lf 16980353181) (lf 3408225)) (node (node (lf 828746454143238280) (lf 91269397528596) (lf 828746454143238280) (lf 828746454143238280)) (lf 59928820162635) (lf 139654084542638) (lf 9150359758868735950864)) (node (node (lf 12684992653) (lf 134151559610406) (lf 12684992653) (lf 12684992653)) (lf 16174948557) (lf 140204578791643) (lf 9298276008120105762874)) (node (node (lf 1107989974287310998) (lf 137452107808836) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 135804653068499) (lf 3424537) (lf 7453367386077380771848))))) (node (node (node (node (node (lf 1204363) (lf 9224254817156718952456) (lf 1204363) (lf 1204363)) (node (lf 8120639513) (lf 9224480030123436720196) (lf 8120639513) (lf 8120639513)) (lf 135804653068487) (lf 3522845)) (node (node (lf 43433863667727) (lf 9002920912068589207564) (lf 43433863667727) (lf 43433863667727)) (lf 46734412128261) (lf 6376054815) (lf 3178861)) (node (node (lf 1286173) (lf 9076680871163843870740) (lf 1286173) (lf 1286173)) (lf 59928551710733) (lf 16175177905) (lf 7822338305145354944536)) (node (node (lf 3288719399) (lf 1605700) (lf 3288719399) (lf 3288719399)) (lf 1728595) (lf 9298289549712696230074) (lf 9298113888429124780108))) (node (node (node (lf 4764852231) (lf 129751499767816) (lf 4764852231) (lf 4764852231)) (node (lf 16778756283) (lf 9076897071433748742214) (lf 16778756283) (lf 16778756283)) (lf 14564384969) (lf 3227955)) (node (node (lf 79724190736521) (lf 91268994875406) (lf 79724190736521) (lf 79724190736521)) (lf 5839052807) (lf 1827033) (lf 3342711)) (node (node (lf 122606218043535) (lf 137448886583316) (lf 122606218043535) (lf 122606218043535)) (lf 130305886822541) (lf 1675405039931916340) (lf 9297996769550045495326)) (node (node (lf 3288719377) (lf 137452510462026) (lf 3288719377) (lf 3288719377)) (lf 64327403610195) (lf 2089087) (lf 8707493781512778776584))) (node (node (node (lf 109962438312073) (lf 7305577262904345001996) (lf 109962438312073) (lf 109962438312073)) (node (lf 16980091037) (lf 9003074072938827055186) (lf 16980091037) (lf 16980091037)) (lf 138003542139083) (lf 3342661)) (node (node (lf 117110136316053) (lf 9224263827654508593166) (lf 117110136316053) (lf 117110136316053)) (lf 114912455614601) (lf 2056427) (lf 3383707)) (node (node (lf 3154436103) (lf 7453367393773962166294) (lf 3154436103) (lf 3154436103)) (lf 14027448523) (lf 140204310421719) (lf 8043708256622689763380)) (node (node (lf 20535787574) (lf 107763280150566) (lf 20535787574) (lf 20535787574)) (lf 134704738771141) (lf 3227907) (lf 7305577260705321746440))) (node (node (node (lf 81000834017446539126980612) (lf 135249326424076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 9371806279240076607646) (lf 6241755165) (lf 3277139)) (node (node (lf 118209782145171) (lf 9002686729286012026900) (lf 118209782145171) (lf 118209782145171)) (lf 113813212455051) (lf 1135037413930401964) (lf 1144024269602144328)) (node (node (lf 163830319906826) (lf 129752439291926) (lf 163830319906826) (lf 163830319906826)) (lf 5436465229) (lf 136905573990584) (lf 9298113876334496874550)) (node (node (lf 3691307031) (lf 9002920942854914785348) (lf 3691307031) (lf 3691307031)) (lf 52232641470487) (lf 3326221) (lf 111059801817096)))) (node (node (node (node (lf 872488965) (lf 8707754990291166740488) (lf 872488965) (lf 872488965)) (node (lf 16711622839) (lf 9002920943954426413126) (lf 16711622839) (lf 16711622839)) (lf 8191327264458147414166) (lf 3309863)) (node (node (lf 96216999387275) (lf 134149814779916) (lf 96216999387275) (lf 96216999387275)) (lf 1459212463857246212) (lf 14967070935) (lf 3285391)) (node (node (lf 103914386137229) (lf 108861583835156) (lf 103914386137229) (lf 103914386137229)) (lf 130306155323595) (lf 16846332147) (lf 6346436651858344083484)) (node (node (lf 11142112670088899641358) (lf 137452107808836) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 185823505580115) (lf 68727329366077) (lf 9298239990318203011150))) (node (node (node (lf 1122313) (lf 9003074032256896827400) (lf 1122313) (lf 1122313)) (node (lf 8389107771) (lf 9002956974950468698186) (lf 8389107771) (lf 8389107771)) (lf 16711885013) (lf 3522871)) (node (node (lf 936845489248239752) (lf 115458251046926) (lf 936845489248239752) (lf 936845489248239752)) (lf 113263121064130) (lf 1777873) (lf 3506553)) (node (node (lf 122058542669966) (lf 107762206408726) (lf 122058542669966) (lf 122058542669966)) (lf 8707800064226900869260) (lf 1135043461982863540) (lf 8043618181331607306286)) (node (node (lf 11879702697) (lf 135254024044626) (lf 11879702697) (lf 11879702697)) (lf 64327135158293) (lf 17114816759) (lf 5460875831733246869512))) (node (node (node (lf 5033271307) (lf 9076464693983683182604) (lf 5033271307) (lf 5033271307)) (node (lf 4228341807) (lf 134156257230956) (lf 4228341807) (lf 4228341807)) (lf 999920078253867210) (lf 3162443)) (node (node (lf 954862087250813074) (lf 115458251046926) (lf 954862087250813074) (lf 954862087250813074)) (lf 972891882211819716) (lf 68727060930637) (lf 963877532842246168)) (node (node (lf 100067236446375) (lf 9224254824853300346902) (lf 100067236446375) (lf 100067236446375)) (lf 14027448463) (lf 1144050661371822262) (lf 8043735278220454035508)) (node (node (lf 4094074901) (lf 9076707902657212792870) (lf 4094074901) (lf 4094074901)) (lf 121510330671253) (lf 3326211) (lf 9002677715489687502856))) (node (node (node (lf 112711552835723) (lf 9002758782482003574796) (lf 112711552835723) (lf 112711552835723)) (lf 1564857) (lf 16980353243) (lf 3424597)) (node (node (lf 963870386017198226) (lf 111060607123476) (lf 963870386017198226) (lf 963870386017198226)) (lf 8634058124478226456770) (lf 17114685647) (lf 963886881576763476)) (node (node (lf 7315267629) (lf 9224434968838395494422) (lf 7315267629) (lf 7315267629)) (lf 7583965261) (lf 1702429936701104186) (lf 9298086856935755857978)) (node (node (lf 101717107859607) (lf 8707809066472044118084) (lf 101717107859607) (lf 101717107859607)) (lf 103367511432038939215052822) (lf 3457297) (lf 134149546344456)))) (node (node (node (node (lf 4630618117) (lf 111059801817096) (lf 4630618117) (lf 4630618117)) (node (lf 12416524441) (lf 9002956972751445442630) (lf 12416524441) (lf 12416524441)) (lf 9076798001593970114710) (lf 3260715)) (node (node (lf 783713206245908618) (lf 9076861010750892507148) (lf 783713206245908618) (lf 783713206245908618)) (lf 116561655931074) (lf 14967038159) (lf 3506545)) (node (node (lf 103364630315148) (lf 9224263830953043476500) (lf 103364630315148) (lf 103364630315148)) (lf 112713566560397) (lf 16846315731) (lf 7822338307344378200092)) (node (node (lf 105015105872015) (lf 134153707094086) (lf 105015105872015) (lf 105015105872015)) (lf 133605361377491) (lf 139105067245805) (lf 5460866824533992112136))) (node (node (node (lf 79791760605864921497911300) (lf 78074720927756) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12685107381) (lf 134153975529546) (lf 12685107381) (lf 12685107381)) (lf 16711884953) (lf 3440961)) (node (node (lf 115458788458643) (lf 135249460641806) (lf 115458788458643) (lf 115458788458643)) (lf 44535120453701) (lf 1990851) (lf 3244411)) (node (node (lf 1409192) (lf 129752439291926) (lf 1409192) (lf 1409192)) (lf 1695823) (lf 2023543) (lf 7822257255745224917044)) (node (node (lf 11879686289) (lf 2015350) (lf 11879686289) (lf 11879686289)) (lf 119311307530437) (lf 140204578693311) (lf 7305550239107557474312))) (node (node (node (lf 9597722763) (lf 7305586270103599759372) (lf 9597722763) (lf 9597722763)) (node (lf 12819325087) (lf 137455329034356) (lf 12819325087) (lf 12819325087)) (lf 1126021967331868874) (lf 3293515)) (node (node (lf 10256632915856673923078) (lf 134149948997646) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 972891882211803272) (lf 1639371844329504812) (lf 954870333990141982)) (node (node (lf 1384489) (lf 9076689879462610255894) (lf 1384489) (lf 1384489)) (lf 14966972619) (lf 66528440393785) (lf 9150566944242804670516)) (node (node (lf 12685058197) (lf 134151559610406) (lf 12685058197) (lf 12685058197)) (lf 9003002018649834406036) (lf 3514795) (lf 7453160220494521352200))) (node (node (node (lf 918820095555379338) (lf 7453376395475658784780) (lf 918820095555379338) (lf 918820095555379338)) (lf 1515697) (lf 14832803997) (lf 3318163)) (node (node (lf 13745439023113) (lf 134150351650836) (lf 13745439023113) (lf 13745439023113)) (lf 8634058124478159274122) (lf 139654084772046) (lf 6346391609265000529936)) (node (node (lf 11879686285) (lf 115459861659686) (lf 11879686285) (lf 11879686285)) (lf 14027448521) (lf 140204713140443) (lf 8043744288718243676218)) (node (node (lf 135801968320663) (lf 129755526299716) (lf 135801968320663) (lf 135801968320663)) (lf 135804250415303) (lf 3326229) (lf 7748380183268449107976)))) (node (node (node (node (lf 2617319431) (lf 8707809033486695284744) (lf 2617319431) (lf 2617319431)) (node (lf 499771) (lf 135253218738246) (lf 499771) (lf 499771)) (lf 5973385289) (lf 3506477)) (node (node (lf 927837191354310794) (lf 82472901722126) (lf 927837191354310794) (lf 927837191354310794)) (lf 5839069255) (lf 14966972575) (lf 3211639)) (node (node (lf 990895282651824268) (lf 8707809040083765051412) (lf 990895282651824268) (lf 990895282651824268)) (lf 130306155323589) (lf 68727597867061) (lf 7600869293167915466782)) (node (node (lf 855780697969049742) (lf 1654858) (lf 855780697969049742) (lf 855780697969049742)) (lf 8929188018558074372242) (lf 1139548161054703836) (lf 7305541231908302716936))) (node (node (node (lf 110512261243017) (lf 78074720927756) (lf 110512261243017) (lf 110512261243017)) (node (lf 12685058205) (lf 129756465823826) (lf 12685058205) (lf 12685058205)) (lf 67626341195859) (lf 3178821)) (node (node (lf 10182981059645284720644) (lf 91268994875406) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 12101460473106039095364) (lf 581671) (lf 3416479)) (node (node (lf 30239724216359) (lf 91269531746326) (lf 30239724216359) (lf 30239724216359)) (lf 52232104534031) (lf 7986667575) (lf 9150485879449511854132)) (node (node (lf 16174686353) (lf 135256305746036) (lf 16174686353) (lf 16174686353)) (lf 121510330785941) (lf 1148555360443547838) (lf 8707502788712033533960))) (node (node (node (lf 1155085) (lf 107761535320076) (lf 1155085) (lf 1155085)) (lf 17114325175) (lf 6241820749) (lf 3457359)) (node (node (lf 118207768879251) (lf 9076897040647423164430) (lf 118207768879251) (lf 118207768879251)) (lf 1486230763086635018) (lf 139104127393965) (lf 918841537910636588)) (node (node (lf 97318121824393) (lf 9002920917566147346454) (lf 97318121824393) (lf 97318121824393)) (lf 122609439662223) (lf 136905708437720) (lf 9298276004821570879540)) (node (node (lf 1499191) (lf 8707755023276515573828) (lf 1499191) (lf 1499191)) (lf 1761367) (lf 3178765) (lf 9002686722688942260232))) (node (node (node (lf 1171471) (lf 9002902897670079692812) (lf 1171471) (lf 1171471)) (lf 1663171) (lf 6376087639) (lf 3440993)) (node (node (lf 972861642219094152) (lf 7453367392674450538516) (lf 972861642219094152) (lf 972861642219094152)) (lf 51132458688581) (lf 139653681889454) (lf 9297933711458680799248)) (node (node (lf 15906349229) (lf 135251071254566) (lf 15906349229) (lf 15906349229)) (lf 14027432081) (lf 140204578660539) (lf 9150539933640156676168)) (node (node (lf 3825655849) (lf 9003074065242245660740) (lf 3825655849) (lf 3825655849)) (lf 122609976631447) (lf 3375389) (lf 7748515291257270468616))))))
set_option maxRecDepth 524288 in
private def p18972 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8741b0835d00aa0884085865515d229bc3f581c302ba0724099455f8c56189432b867d05c60b7c1c484d30a490bf61ef8a8905620bf402a865a85fb08741b0835d00aa087c110810b0cb22ba42e887eb02ce0574589410b86c20d7419b86b5098e0b6417182df087210ec17c830706020bf44c384a305861a0457886070bb2157c23a84770216048c2c2870d0b6a04ba574c8b100360ad416c864f0cb229842e78ae90022003c4c388f310c21a041e78b2f864a2bc2596c0110b952ba61808ae8965702840334b2983920712593c379037a142a34cc301075a1a62592c1df02a92c8e1718b2187be0cdc5444b1f951a29a258ec19b00b92c6e00e85ca9633179430c4b178336054231dc0550c2a194c33f816705be135c0c2863a95df0ebc0e88aee962b0ad419b82ae960b143c2cc85868d1f0eb434746a389f613dc0c285a702ce150435186168d3f006c050800f0b8e178c03346518ca2193c32a86590d3e1a1c53c85d10a820e440b385a7087206145824b13830a0542588c27b15952c3e0e28169157b0724363c16d02751ad6263827d15951ace1d5838c8d4303ec066469980320a3a34ac173060e1362347c019071a1a2653e828e8d0b148c0e24683860e0b7a33bc4fb0a02135a0c4c167031218d435e859309b119ce23684508c7b0a0455e429984f60a62311c63d0c45181e31e86068c631a0c339460b8d06182a2e7c6310b9d18b6318862c8bef18c42fb45e78c62179a2f2c6770bc9197e34a865e8ceb1b1c33a45f58d1e17d233fc6a10d11178e35085e28bbb1ad42ee467d8d661a62251c685094519ee33f84a28cf319f425145c18cf6128a246c679091900162e080048b9f173c00245c58b8a0012586c27b14b918be13f862e8d830a043604ac584f62b1214ac27b05290bce13f82f2873f0a041cf439d85020e721cdc28107350a4e13d8292856309f415842af84fa0aba1d0c28107410e8e14083a285df09fc17742f784fe0bda178c27f05e10bd613f82f4961711c45684073848601ca32dc1c70c5205a231dc501066e13ea135c26b0946196c31d46338c6609aa54bc1c702d618a654b862896130d845444b0780ae029c03c4b05898e16142c584d50a0213e2581c6910c431b1c3104b0183be071a395c1d1075e1d122e4c5c90009022e050808a8d471a3c35146b98d1e1ae237dc72b0e26018437d4aff836e02aa169c49908190b4616884af05a52bf61bd846d09612bee1c180aa8a5714ac57cc4750b452bde0db81828663129425483308d8b109c24b86b186ee12c2356c4c109fd17be25185ef02490a6626f82988c6f144414080b3078a0e82317c05905e117c634b86830be1183613e82c50529181608486c50d0618122fec50d097117662ec860c81f309ac07c86370d5a17f20f6c6b103da17643174af580b60032579c0e302051b06059839e8bdf182433d45d58baa17ba304c6c70c1119be360866e95e309ec14c469f8d6a1a7a577c38d14e6070a576c0fb016203ba575c27b15d52b862208ae095d70f4414c46938baa1a4a574c01305151afe02c800c8d7b1afc35e46458cee1912573c51109711b0635686c095cb131c2c24ae380a60b7a570c22314e92b7e1c88667800a199c34785c88ee3088c3b84add81ee001401c85c10bb71acc2ed4adb88062a2256cc441071d2b5e11181c495ab12742584ad388e20472563c427158d175e25185d707692b4611f80c102352b3e0d7814d02c92b1e1bb8ac6959b2af42274acb8a1e12e2564c1ad03052b1e15582d485cb09ec1bb8491158a1a0425882e5085a0a62562c46b08da0a62561c51315152b0625382d48c6b18d41354abf82fa04ea340c3770d0212c255ec39d073e145c22946ab84f60a5a340c2c306c919b611181c68cb7176434245d38ba61aaa30ec6bf0c39030e061800c80e711ec039811c8baf19f435f866c8617175c34084a2846708cc185461f894e0d92185c46509a605d4185861f0d06196a2fcc6b50bf12aee129825502a92ae625582d6956f0e1c05b4ab58972143c1e94ab38702142a558c4c309cd2abe26184e4955b144c25c4aab885a0dec14882d69553130c25c4aa784ba09840aa4aa5833216d427f4aa3892a113a550c5b509f12a7e0ad8152953b09f40064a9b83a62a660ad81389527032c54980d0952f1a3c30b4a9582da059a549c431020529965328168952310d40814a8f84f60032546c6530cc9043611a810c8bdb1a842f64a8b898e12e2156c27d055918062d784c709ed0436234826b021a18d435f86008c73140c13586930d2a18e235bc6a10d6d0ace00482b28ce31b1c338465d8d221b1c32e4a8984fa0aca543c6110d0f1acc34345c38c22170c34384d8950b076c09d45fb8d1e17ea535ca6b05c5171e2e38004950701541718a6502d5186e028818d02d517462e8861a8b9b18642e5c0050b9a172a2f5c6b50bd52a0620180f28ca71a84329463f8c7e1acc3124a7f84fe0c5c14c4a7d94c219822f9c6b30be529ee0e28a73071d19a633b866894f31a3c3334a778162003253ac391038e29ce33486770c5529c60598a708bbf1acc2ef4a7187860342537c68f0c5129b61708a6b800a194c35085c694d301541704a6794c60a2a532c6190caf19dc32b4a638c9e2986359863e94bf015c053809a94bb015c00646498d6a192230ac6a10c29) (ReplayFast.packedGroup 6 0x2f9624d812a97c7125c2584be18b5e1532593c4f909fe2c9c0a845e180ce00dc2ee85e097bf0c045c74bdd80ae029c583807717b7090c08d420f841e159a5ecc4290ac92f5e05a84050a2a0e7a5eac2190acd152e24c854a97a70274074c49b01d20974096454b84be152c2df4b81862a2e0226fc24509be16925e8c437043604125e7c1bf015d2f36213843501dd2f2e21b81009793043c0654bc788162a2258cc17316622c645c34bc5864e0a525e1c07b00ee06dc0564bc1895604441df822981a203341098102844f089c136822889a7134c1464bbf84fe2ef626484b8974b191434d45fb82e62e1a06bc6330bf6035a580c18516012b76008801d15b92c861718337174a2a221c5cb2107152ea62898ba89777088c54b4bb988060e8a5dbc3ab05192ed653781c297670154532ca6514d119fe33f84d69763016c04f4baf80b20c5c1794bad83362e2a5d5c517175309f45454ba782ba011a251c1230bb2128a5d2c3df07212e8e0ae813697430a2c5308610973f0a0428a84b88aab01542aa82de973b130425c4b9b8b9a05aa5ccc6b90c2d2e5e1d5838a81cb03940964b958d7a19e25c9c6930c052e462208390971f015416f4b2b80962caa34fc04b0d3d2e3619b82dc8c77110431d4b8b82ba05425c4c4c315952e1e0268166970b01345c1c2230cb52e0626282f296ff083c2b241198232047411f80ce96fb12ac253843108562b325bdc46b08a52de6121818296ef09840974b75807e085c0824b73885a10941564b71813e02645b7c1b1015d2db60c28b2496d7096c0fe4b69826e04e40b681c90f1d2d9e2158104845f08bc2c986bd0c692d96180828f05c20e9421c83a096c717340b44b6182a606140ef8a9696532ca409d4b2d803a2cb25afc6c702d12d760da818280df2d640374b5b898e0a045654b59898e145c14084b896af04b404f4b55847a06b413c4b5390920ecc4454b5180361aa2550c4c703322a825a7c53f026e04e40a88153047a2d360cc820904f12d2e2e6816683d307a40e14b49967206f414a868186fa142a144c2890c82194c16f83370d022a225a3c00514c22c0a5a2c42b08191ece45482bb0f652d0e19e88ce96830de415741e5803e079259fc65305c12cf60b6813702762cee108816496732acc0de81b9026d1a9625e86a4966f00642698698966b075409c4b3380320ecc581428985120ad4158868187be1a02598c17300cd2c7e1c682b507be0ac2037c4cd163e01bc4d44b1f897a25e2588c2f915e115562aa865896032c040aa4b0386020a3a577c01d0d53171c31c86530d5118fe31f81c495d3071c54cca6f0b91223e1a585408f2707ac0e3478f82d218a631481c48e530b14158470d88720e841d2870389a60a3a354cb1505bd1a9e1c0842d059d1a9625d89c88d470f045784681871a1994330865314c20b7c58a82888ca319941c6463b963e0e4231cc4d3051518ce00e80110b9118260e481c28c0f0b8c546838e8bcf07f40a74585898e2c422b0c3af0719157e54682e28ab7179c323455795120ac419b82b514ce0b7a2aac5d102cd150616082ae8a7b2c0c0c7453b94c60b7a269ca61000913460c6816688770be41d28af087c3057409943a98c32059a1d3c0f70022007406c85fb0b910c162e5862b038509ae2e7865905bd079600885ce83c3082c0fe41cd83aa2a620c4c1d1038501be03784bb1329042e21b80ce80df01bc0b8816f02161ad413e853f098e01541c385370312077c29d853d03d607940f0815502a606140cc819b02b605742b081cd15120abc2ad8409156613dc09788b10fd609e4319801b0c1209ac1f0833b067e18e4091872884d7015432a865914f217442e7839102d6004421e81c111e6048c0eb8722843f075c09d41cd869613d427680ad0f261c0c1b98638831305c40b7816d0d6a09f429f84c700aa26d457788f3060a087c1578ab309f613dc0c2819b0b4e2a5c458822107c20cec19f81cd0a8215542ab8188839b1a9435386690c5a0e340e183a70752073413543e185be1344269878f0aea12e210fc33706ba0d8410f82de860b195453781c3039204ea0c4c26b08760c14534406f821614fc02a818903be05540a981850332066c0ad815d02ce186430a86690d6a09f40f5838d074a1fac49a89b51162006c13c83ab075e171c4c388f3001e2bc405881d7001a2184037813a831314dc1c3853f0312156c1b0810b0d6a131c1f089b48ab7131c54482af084e2acc20884218b6613da0c4c10b0d6a09f429f84c700aa06244da8aef11e602c4006805707c20abc55984fb0d4606140b386190c2e19a4537838d0a42070a1f0caef11e6015419b835d043e0b7c31d864f0c4e199434381c3071a148c26c421f85b20be4180898707c22bc20c4c0550cb6087c35a84c70ad206241578ab309f61a8c0c281670c32184430b86690d0e29bc1c6839103861484210843b040a223c2ad86950d521af42c9418986c2062229fc19307cb05640a8418980aa196c10f8221043a1ad42638569066e0d741f282df0c76193c32c86510c4e199434385d103860e341c882050a4210ec0c488d687cb0b6417c83070602223c4388aef15e2212c1f0c295079e1a02085c5370a7e0f841f583e50a72042a17ec67d0c49042e17e817102da0f7c54483370d6a042c02a81c70abe26d2085ca890562)) (q (ReplayFast.packedGroup 6 0x2c240cd8c0106c203a404f4d1980462faa646c3f705610b261fb82c885570aac1aa8c8c9a2f12ac257832b17b934565f9812c9a270ebc1c74d1180320ecc3814d0f83a232ea686c92d016223a24d6c9ad016a24e2685c985016a24ba280c5010c013426111816a9a0f26a4478c0b51269238647080b311e1341602a899e9a0726ac05a893691c323c405a88e09a0323cc05989a899430eac153493382e605a22adc55b00d123c647880b1126530c61d682a70b9e3282312c0130f4917ce2f98624854f0a9c1508c3092530eb41d5892899ff0eb41d5892299fb06e4285484d875a0eac4264cfb81aa02da67cc3af184932761d58c9c99ef012c31c46af875a3282318c6310d5d33d625d8a4299e718642684cf1897e271a677c5bf164d29ce539839099db029c03a413382c6074c0994ceb804e2faa674c0b9016d03660ef80f501b123de05888f699cb339449a4ce791ea02c449b4ce5816223ca671c1f702a533860e880be99470aec1d58ca299bf0aec1d68ca399460a32523c3b3148d2fbe5f780be990b321402241018202010233fc67f0c8133760d8827899b709840964cd98056199c6124b3f967e1902080c0fd020210d40224cd7884a0f5266ac4a50956103a669c07500f211ec08d4cd189222dea667c6450cd22c7e58f828c999b100c1584ccb80b20c44258834505e5332618086a8998f0bdc179848f0ce533161a88310998708542b34cc1842610ac0814c59847e08f462c8275047e08f40568074997f00ac2e54cbd8b1a15c264acc9511892c2e585807a82230ca4088807a99772a640e24cb9857618e265bc19902a932d6131854e98b301ec1bf80748637094c13c431186220c6a61ac351186907860aa81e102a12f6e5ed807885930b241584be385ee31645f14bfd83de2ff40a943dd894a129c1ee4cb3895a12bc1ee4cb18b5e1602656c39f195a0e8a657c34b0a0a30ba656c46b07b932ae15085ca995311bc2cf4ca7918a12ec46c4ca582220f4a17ec2fd0a51328e3218a791849327632286691939328600c8c9f8cd6191c64ec38d053e0a3264dc46b08e60bd264cc8d9097a22fa64bc059068e0c4417943db8c5a173c0a481c287b30f6c25583d8992b12fc45f431b863612c2649c42b055932461a98c8f85e6323660782f69917199c1c74ba782ba2e9a2f0c00f0bc12fde0298bf69633013458c4c6b80b231aa608c27b18212fd61608bf48d631ac41794b31809a2cc261dc20b18752e5e18a8b969657003c595459388d2164a62fc4c518bd32261e886aa977302d45dc4c4b80b2312a5f0c51317c1313e1328c4e97ab10cc5ea4c1984f630625e7c385179d2f2e10d8bca89bf11e426f4b75886a2dd2643c2f905e5321610b810088eb091423a85a4990709f425c445787821aaa22ac457094a1152640c19302a931fe0fb815498fb06b40cf4503830204da0d4c1a90a0531ee20582b081f3108c10380f898f313042fe45898b5e162263bc51508020e8a63ac35b188531ce1ad82f698e3131402c831d05e92a3654682e097272e4c0844c6f8a8e12e2636c5af0ac931ae18b8baf05ea0aac1728294960b11b45824c69855e2a2415a83df1861319e2388bda983f316c60f44d180a21342632c48f081d318e10980c718c310c408241b7836e02ba1e3c3c7079a12c262fc31505e931760fb8c0098b70ac41bb8a8898b30bd41ba82f6968f01545a34c578986143c2cb858694cb01340b9830714c92f9e0c08c3d064e13945f384e695cf0a045734c5587862bc2629c3a501a13146146864314f2311a627c4a10b7d304623686ab06f63042626c4b30a5a08542994c4b862e0bc2624c2c30d55311e1d6838e988b10045444c4389920bda5cbcb8109220bd253ec3ab14fa2e5a5f4c00317d1164e11a8592988308441048152987f12cc11e824109cd30f60c0813a95ff0104023838315fd2fde013833d17ee171a61dc2090271105e0d583730a05104e20b84a7082530e6213840c8cf70bec17f867a959f082c5674c37885a10941584c3587f62a22619c17f02f209e20bbc17702fa09e2618c38d14fb29f414646c5869a0d7c14b84b105860ac2295c2410a550aae02d835505e50a5e13e82ab0d8a0a542398296985f2a2427d84fd098e152a5a0cab31682142a616c2af151230ae21382d6955b132c5564299853214d2614c4c906b60bca613c1f302a930961f4838c984705745d18b8b0a7e04e40cc8b55174e30861068152974f010457d8ba6983f0b5c1584c1d84ca12840974c1b88de169255cc37b15720cd25f4c3ab17d13066219842f052d305e24e8c1584be16fa609c4f709fe06cc2854c11891e12c42138425052d1b163628497052e109425846b195e20bd414a842d092211ac3584c0f855e2a2457ec48f15f93036181828a9817126c5bb411f88ee047a604c13b042204da603c163027130160508036980705741994c01833605525ffc47309612f260eb8bc8866704dc11e8138865f0ccc256832e807700ec08245e98a9e154c21485668bb7176c2f44bfd842e03aa5fdc0f700712fe62208bf895fb109c57e4bf985c62a36546839097ef194c5714bf586260b0c2584bf3893e128427f4bf1836a08e413c4bef8bee19aa5f6c38105a92fa65f4828e97d701442e74be994fa0e3a5f3c24109b614ac57845a389c6139412084790b45) (q (ReplayFast.packedGroup 6 0x32bc3348cbf0722014402a8439116a31cc4d14caf8c3218ac0e381df02aa30040c288b500a205aa63dc4bb12fd31c6591899498d311041808bb298a313242fe4c4786b61a22603ca6f0d7207146aa857097df13c40aa4b5f8982139a48ac4bd097e2452591c38701812c7e0c08a84961712b45ee431d98e20c740c08b0b18792c6e0dd80ac95df0d845848c01033634941578427195e0b5a574c0231533014c2e54a7b8a5e301c53d40c1953202e467d80c11a0d2a660608d00952b002c6b347938446008c0288a990f251a261d6801905e60bdc17c84390d112a0e2cb85328183358c0604a7b885e1592344c689188d050e25e8a388183050c06089d192f226b625e89b68c13007c0098770828703040a182071366267c0d689b703d61fac577805506060b24430862b0c1230f20a1cce5003206b46ae8d4906c222c46b587ea8183050c06a8ce9018120ee02a87e7844604423c2c3ad0882088c6238a7b0cca072430a8b5e8c63013441d460797de311a2a3c04d11090fbe2e78d488593004c58d40c181823402088c0291a8503061f78013002e000c6b4814301aa001c05b8c91001612e428687850c0e03044308d3505921e1400584b9000e151c1a584b1030204422a3cd350592001c1578a89058e0f7c2a3838d09fe19940c28615152a04442584607875626d2060c0070fce1e6c1448181187a0be4060807a87df35a40a1800719220fbc00584b90a1a18c21f7c00b0972143428989ad0046274445c88ad07de181a4e8c00b0972144c28689ad0052347c00584b90a1a34aa4d6c9ad0b9e26844e046078c0e31a24d6c8e10b9e268c4d0c3ab1a3923be181828891c311043b8c5cf0ee118c602a8051134618c4665477195be1964591468f87562c7a31fc05504462ba20a1c143003233921edc44104462a0a0a1c00b028631ec15a83db0d1e12e4289850d11c226c44d681d107660a34111863e8d1f081c1ed84c11a050f6e0a18c7b056a2f1c686800b134212e4289850d06a602c414183d908aa02c41ed868f18a227444d1468f816223bc34784410756089c3b843db91f6269c4e081d11a9201541ed49a18992050c6ab8c7b098226822afc44100aa157c6234ce780aa0b8a4d0c2b5040e26f467389a118a30eb42208c508287050c4b14d4d8a262aa20a1cd571a1a002c6b484b90a1a358c0a1495f804a088c0288d4c828725b46728d490c5a050c691895e828717440a14d69801612cc5ce8784828718b402a82230b9e071c0a1816a9a1b25e404a8d071aae343400585fd19ca35244b68ce50c5a25a4691c1d115ad343610389b3098a355c672896d044634343358c470882267a686c5d10c5a33ce0e381df02aa0614682816a93a335240e8862d15ad23de5ce897a8c0f110419b86068f0b081c4d9409581620252383c35515111a3e47b89388c630d84456443d80a233ca1f7c3ab11690e66239832b88ee2f0a103cd63040d0bc626582f685bb12b4254837b08a20bc2103c9d1073235a44cf8d0d19ca06b418084cd05060eb434c86410c86194c53c82dd087a1a3c1ef8c5b05620a6c60f84ab083230dc219843506561e143838539040e0fbc31885589a1b0e644e8899f060235a46918d0c9ad7006c5f54d699ad2267c6b581ad06022bbe57787ea9ad70c04474805505120eac4be86b5150a26040b6844104462eca6b4c99f0602348e1d68d229acf131c5654d659a323522577c05500262bba4e8cd6313a1049609285d98bb21b326aec019075a31a25c2c1731709332e1d58c6893a327441cc8ce5075a332c1d680191a9231a41b088ad171b00945f54a758a1a14ca4e8c399133e0c040f384bd00aa0a241d58a751372110411189d094eb002c56186b5137d27460e38a750c560f7c32b8b8d15110e6668083991a0d23265e3836111910e661cc8d631aca00644e8801d1ab9359600c80291abb35045164d5986121a7a5a6c53108eb11d429745998a6214bc2cc83d493a3274440e81ad98062e2c0ae8ba302a604e40d68b4c87330e646804557897a24921ccc3991a0e00646ac84cd133e26dc18081eb097a25e46ae855701d205741ef88b10fd6014c1d34d59880235644cf4c2d86f630b22abc0190aad2d566208b549ac7001c6484bfb803a2fea6b0c361033630bc6004d5f83b204ea6aec139026e0ccc0a98151188206b40c1825b02ed356e299852d1a9708545ec4cc58996331204acd4b18fe02545e3849f16ed32462648c908733132400584b9073234ea6acc3010aaf01542ab4d5780162b0a6aac58b039214ca6a9c40b080202da698c0251a61354649880b5132502565e38d4b012a31fa6a7c40b161133ce0128cf29a9b173430d4d4b83ee102c63d815316ea03c26a4c019075a34726a3c1e7060935162f5808c9a87079c5744d4180aa332269fca8709ad2f7e5ef8a63160534f62008b089a770d4c5444d39880e0d7c5444b3f967e0a3a69bc5cf1a3934d62038d2986ba2a2268fc3ab1a510e2e1d58d1e85bb0e2c16e4d3380a62cda679c5cb19e534c6184804b0e0534be33f828e956f035455b4d2d86020a22665c3011a453316662844b088e332a695c0e912f934a61b08c689a4f0f7c5844d2596120d840cd8c01162e2f4c01e82ae9a4701541444cc585ee331417a4d21803a1ef268fcbeb1a3b19ac3238b1e9a37035467440e9800e) (ReplayFast.packedGroup 6 0xe0427b4de383ee31fc6f0cb7701e5358627d8ddb09ed2cfe21c8b3e95ab12ec4924a1195aa25842018a1095ab1004202895082330464066465d9512316c56a420b889a0e82096c265025906f60de820b04f109462d784c709f108be128822e837f16b40df818e86870dac6b0865d0685377e02b812e9bbb0b141574ddb84c616fa6ecc2710b7d375e1de8af0986b0d4c2a083bd076e30d42584009801232422f8c4170be23642360c511078a1b026eac41f050a175a6e9c0b114b9374624a812e8bdf12242f7412d894204b26e7c47306f612c2038c37f00e136ee02b8b07048601da10dc4370436158a5ecc54317b136461b98dba94eb0e946c8463597aa29d42b2417582ea18d230ec51507fa0e8a0bac61d02e937362b38165036a2a126e5c23704aa09e26e4ca6f14f21ae40e2838f0a4615c25e9c36117a62c226e3cc2f02a9371612d8b549b8712c41fd8d289b832e0462f82e51b3136fe1db84b09b7b29fc6ae8c4a8b4f13242b9c3170d6104362b9816b0b4e061435640bb817604322ecc49909ed16ae24b849909fd0886110848b0446048c2ec85aa86970d2c2584929897e255a23bc477025d247e0dc84fa920b2414494891e937b088c4de4dbb835602926dcc27504ee077207ec21301f9337605983c308b52a2e00380fb019601ac1218cdc801300245454da981da03cc2188da8990f02c407d80ec88fb11f464345898a26131c2c44db7892e0a541ba844299a30e7c66883a29b6b10942064db3897a263222dc45b073d36c6003809a9b5f0ddc1c0860097d32fa41d58b3e9947004c6514c75862a2bc2546c441151906de02d8c7480e301c40db417982f206f409b4dad80b62e5a6d5c0ed1b5308340824da7858a3332571c33d15c536960598c7095530a045544c2980b630a2045c08b0b8d368e5b6866c977b14441408bbc9b43009c2e54d91856a1aaa341c04f0d0500de6c880369b3f007c56f4d9d801e173a6cdc1c90609366618a82949b2f006c56f4d95804a34ca6c9c2db15bd36462ee85c49553145c5544cb18a2632c265cc021197109ae02a826a964319a432b8b209b1f36345978c49096136361e483cf096107b60f685589b1708646c4c1b502c9361e60c8bd5198604e26c2c47307ad360e60c8564821710bc0854d819902055413082789aff10c40784bf182722fc409d4d7d8aca2f64217839e885710ac218839e9af710ac07941bb837602ba6bcc1310a6535de138826f070215942b38c790a1535d602c845288ef0974077812a818711dc121806b0186046a4c8c991132611044cd4cdd9ada045a1c2c25b19b907e60a881f881570e140554b79836a2de26b9c47707ad35c602c8a7695e70834579431b84120c6a1f2c19107c935be0cc8c269a7f34fc0b34aff81f62bfa6b6c0cb019e11dc08e4af388562bca6b5c98f130a11044c14d6992ee2604220897497c7326c5f146cd842603aa311c4130822109c15741bf8c461b32055c1bf01552be628883a08367096c0d9827888430d7421040bf81ee004405f44e587f20414075424589ca13841228af897c710945f14cb1898e32c26aec46b084a327624784b088b7116c3554c87848e046a57ec10b0a6119d6027830305c117b61c084e08b8310dc10d856488b72bc457e83a088871aac14a842517fd0f9e18b8294811717b404542ab854a0aac00b827f0d7e21821f1c1db02710aae25f84c900520b6415583ab190e173c08887030cd6191c111838f071a0a3422d83e707c60db422186750b810aae1558c870222088c13f84bd097232742878996993b28a42fe8a2a8297063421e814b02da055c09a4c87854a09fc330c04900190aae01483530cc20aac13f84bd193a32bc0e48c87027605b421e4c9d855604f413f80511aba3262643c8b50bfa22da330c3ab193a19843358a610b9e0a3c0248c8685bb0ddc16e4cdf8032337a5fdc01117f530466088af0978302cc5e04d6186d606a25cbc4c5172d325e2648c96992710d46494d5d8bfa235a6aacaef00b9351e13e8a5c955b09fc5564d43831a2a5a577cd61162e2bbc0de8b409a57358429f8b409a3f143c68f4d258a26347e13e8aa89a2b129c2274239847208922c0c5970b0134361528c71118933ce1a982ae99d3016c0cd835b1a2a027a672c05b1921336602c8c9090df226425e886e9997040c255811c995f00a46a34c9d86a60e3c1c6843907be31ce1598c4298e309fc57a42ab80b60aaa152c2a50f0a31c2558c59715610c76003831c964712ec4484785897626da152c00b15860a92357c4bd14210a9615289b88c7718545378b0e854b0a940098b23132a157e25f82a792f206b43f542a584461e1431d86af054a174431681c5038e07240ef855f09920a9a3c2c2a70c762c8c2648784854f0a9c63882230c761abc15285d10c5a07140e381c903be157e09d816d02d2014445684bf180225d2152c6af00aa157c15285ce854f31c4153863a8d1312ec4a142a7875a001c3578689054e2fac1ad88b08f0b1e144c8497d827204ec0ad817692f707d40cb81548f0b01543c2463b99ca25f463884bf044631c41f484c1099218ec4bd86190c5633ca4bdcd05197d18ee4bd8975060218ea4bec22318e2002c25d84b912fa12fc1d58c9d19b218ac02881c703be25e460088b092fb25f428689b692fb12fc1f4800712fa)))) (q (q (ReplayFast.packedGroup 6 0x96445442619c4621740288259106d06ce04f809904ca06cc5b7412d8976008433581a30b9e04b40ef81e700aa25d40288155033622b2096c0550cd618b400589a50cda04a656189a681b712ec01083e90cc617e409080db03be03540d184bf025a05541308c01025104b61f486630bf2048406d81df0cd6173c06a897f025a0a6c1c3832d0966144c17b805512e90bde00382f306360bda196c5530a9e33546c5849b085212c218dc4950ce50996003868516e10966003819b013d068e00888f30346003c29f88611c2612ec1368199136e07c40aa41a3897e0a944b884bf001e000c1f486650d6e185415283870016001c42e84bb0b4e25fc4ba8ac3130235a41118bf90ae22a340b581690672068c1194257860e013c2208a6c823709d408d4255857617c2125c309163108e61bc84fe846f109c1c184b0844b079c0924215892e176205ec09906c602f20fcc3f7096106fe2d78622837b164c2348604837311942678b950b2906ce1bf8294834b24a44a1417b8b6612c2092c0511a85045e12a8df9044902f61a784b08103143c26184b9150606cc11e850f0b2e14b410a84c304fe09f413d8281017a045c04083df024a06e40bd84e104ca04fc6588564827f12ac257832c824b08542878279063609642c085530aca12ac68a41178986161c2c18493089e12ac63640bd98ae0dec2f640818366020412b82388103143c2cb8a830a5a08540d9823d0986133428d8569046e0604098837d022e13840dc82790636372c125825901022f442e08bcb008a14dc06a80ab00fe04fc05e81f9024a1bd437381bd0dd9049624581250b5104fe37886e30dae1b8436e848b027e06940df40bd850209ec4c383ad13510206005850f0b2e14b428d80eb0cde020437786d1017a1b3a1bec21503020a0413d827f04ca160412c8c3284cb11b422784a9065908de0ed8a8283f31b5c36d86d50da606f620f82850769020636c86eb0dde1b94379848b010106ce287859709862ac45c4827f050206cc0de84a103f2161c582844e83f306cc5588b8904fe0a040de82650986165c271850f0a5a2a0c10a8dac837b16042368aa28367143c2cb852d1562130c271837d171209f41408c6500162a0c10a84370b2206cc2c1825f0a8a07f20d9c23704a606cc0de81f8886f130c2cb850f01e603b421b8b7f0b06141c18d4b7f8a8a2dfa632c42918ca16042a182d298cb11b464e45918a1e165c2968b890b2219be140827d082610a463285430b0116462c8866e98af10cc167466f97120a0413f8ab10cde11b4227466f8986165c271850f0a5a2a0c10a8c568b23165c287852d1506085425385b30aa615921dac461076a19bc2c84c578b02315c12c8dad846e36b2707c17316550ab620082ac85fb0bf40e24cdb859a1aac2188042882b123c20a84ab08a50e262e7864b0cb20e2464f41f183ea07c413c444d899611341774b97862a36642168af097030c545c08b9714c1314e6fe82b08d1f1914334868e97d314541d14a6195e20a541bb8d8c863b016418e800c92cb0c0c5f4494983b603421b6c4a909920db2473c27d01820032038c07103760e0c14a48e597ea2bc2471c0fb0085026e04c8cdb01351e1e140851517391c762ef8a6100d20a3c0838c528e331c64473894d075a259238cc71911ca0ecc4a44719875e0eac471471788a20bba233c4670e2e118423187188e2f119c38b84690f0d119e22f846508ce1c726eac4bf13b936b6283827886db0d5c60940a59c1e2002040c36d08be3752018c031034e02040524d8b895212bc207430d861a12c2541c50f1505160628784c30b0135761778d5d15110d161a28540869336b402d83c706922e02674c1db150a0f8c6c5853098cf0ef42584079899233a203bc07718ce01e2714c4b30a611a161bb83830131162e2c58a7914de131c28985af1962160c21c821d0d0a0e3a1ccc4ad0731389e1a482f29c4b0f0c355428d8576004c01082a905c60f7c21c828d074a0e72711c4c9175d388602c85a686970d741a54e1f8b9e268270ec40b1a75386e0cc8e129bc3102c69a8de09c3316ec0fa85e89903320413c4e1780261faa613c197184d384e54d8e12896b12d470ac199164e097c0aa4e1392fa38460eb82789c1f0a9440e4e0d8006088c3c74625802e1892422c4bb10551f1629f827888fb01f423e84e68d7f09fc35f479d802600643e547978f3a006400b80130f2d1e763ce87c5001e21123cec01500221e72705c1fd04da0772704ce090ffe00444804e098032004c3e4499d935e26ac037899c8c3f12bc30f4dbd951215046de4e07892a2dda1c4c2a907120b8a702c4010746380e1cf8a8918b612442358c370961380621a8431095e12ac355832c998b0164662431b846e0c6a6ffc49106ea12c26fec49708852f761488bdc9bf70c5c61445f3838617cc05f4df984da09d40cf4df7861205cc26c4d71840e351a5fdc27f1ae129d609d81370392055c05f8a7517f537d628a83a1073e11141f984b0985f06bc0cf826f02c92f4e1b08bd3179e30ba300c1f103ea05da284c5af098e180460985090d0137ce1578a89058610242584df1842e05926f7c0a1060e2c626f6c2950d560dd46c64297855e0ac41ba82969bcf01cc23d827b001a04ec0368de69bd711ec0664de9987e04ea6f3c23f0239379622385790962) (ReplayFast.packedGroup 6 0x8ba0ffc7130e221c2c38a870f03fe08ba10dc19317fa3842105cb5518f9047635f811c82f705ec4d7420393e612f44e2417b897a25da08ec17b023a00ec1a98d3b040633046f5811882f704741a982af151210241fc837b17ea0b5a08ec03b06a6132466c82af1a76303c213837b058a080c105811d09620c6423d8509019a03ec208411d894a09842d5849902320cd428384db15ca084c6e5403b86a60474136827504e6086c06780d1192608ec123811300760abc607837b02f62b9201dc3531926132467282ef08960abc69d84b107020b1c6d784fb09ee040c579819f0af200ec0a9421b86a6132413f8b73198a0abc69d8203089a0bbc6ae846b05822ad2101c2af0522080a08ec11d06a61324157821b068a0a446ae421b823a0d4c5b98cc51a76132413f8203089a0bbc2358ab4842b003c6cb4203855e2dcc1bd8c0f036611cc1fd8499066a16041e9411d86a6132406780d11926331408e8ad308f60bba0e0c353099208542498c7283732b2448f8182835f001c13c8c5912f9019e30c86110bca1a1c03385f109ad068e0ac815b04f104fe0ac815b12fa076413c40df814e36ea05dc05b062a2e5c62f8af1158a0d241eb40999942173c64f403b833615f4249803b029a12e464182811c0e03ac5a280f28077002c2d3803b0afa15e425c403b8942169c2b4800b000e06bc131827909ea0534178803b09e213ac54a84b90af615d405d8099000e0bc44df89a300de04ec0bf89ba8133026420c80d504f208ac1328203086a037c64986ab12fa04fc0d181c10eaa14943af875b0e8612141b481b88407026420c80d501e2109c1fc81a303821d4429287570e721c8c3af873308c20da4240824d094507060e0851d0e7a1cc439b87210e9e0da4126845d0bde265419e899e83831d4c3ae873b0e4a1cd43ac845906d6093424484a28347068c290851f0ece07043ba41a383461df40e087688347148c3b281c10ee502ee5ec821b01e102662128d7e807712842d38569016202d40d7826304f208ac27a814d0076026428d8563034617045ba80f10932103444782c5033613ac25880ad0b3a04ec5f8824304ca0a4424185650f221db43c187090e021e343b0871b049a018410181ab0175159628f876f03821d8a241c7050e961d1c38f87490e9a1d04211848306de06e2132c2650e8a1d2c28e874c84cb159413287888acb14842918790834700ec04c84a1016202d40a68599000e13d424c840d11ce068a132c51f0f15068e28d83d9130a1cac47540998942169c05880b5035e098c13c84f5029a061404c856515120abc1ef8bd90346066c132456585a603c45ba8565034617044f084bb1405068e287859b0a5d026605880b5000e0a0c15285d9151215940d18a4b0976285a01dc4a10b4e02c405a800709ea05342d48283054a174c2ec8a8901e200ec04c8565034628bc50b833d11a1176624c88e7081916a62d485d38942169c05880b509ea098c0a681af030a174c16985988ba702c405a8a8907be267c13c8055027605fc0b681670c3219a44ce856111ea01bc47c45a98942169c05880b504c605340d781850b522dd407883df093210340cd8a9504cb262c15a827902ae0b144be813b02fe05b42e98265074a2bc417c85d9110e206402680a1003617822ecc5d9105e1a7c44a45d980de26fa2e9c8df119a01bc46e42659376268c2e986510c2a09922e9c06f14951286250819b16ed16a605a84f5055e0b4c0588007029a03c401d8099152a16a42e0c6ab1b0a0a522d4c9e113ce0cf446145a78162098c0a685bf189e129c24c859981e205740824595826e04e40b681c91c19156664d842d096114963bf873f0a461e0208fc0c9023d0bee6fc84fa836319742a640d984de04ba023c15102a60364023408f89560462023c0470082023c0d88afa84d3152c60b8a88846321b425e889083db149c126820103d9081617d867b0cf2174c35e82310ab209a410285950a5108c62938525046216522c8c389050a327a207c5c70b9e194c1f9c64716c90cae213840e85db001c18b8a7f07ce0bb4317860d186e0b041aa8351065612c2176cc6b05da36f21acc00714fe0f9c5d78c9b085a0d6425843b987720fcc1cd458782e61a7a2c1c2c307e20ac21abc357096115161618c8c82572f94095849f151114ae69088a289cb085c61044e1864a0a4a267c02311690fb633883ec892f012c00a85c8891718040a94469964a19b205fc6330bea02fa232c0551a11034e03980d281fb318c07e81d315221aaa21bc2a51a0510a622284b088430c2467b441f89ca03ca1fbc00701dd039612e80e4876b07dc079437f8446163417e437d8e520b144478dfd055d0de61e58afc86730824705432d802632e211ac2191b99036e06d813a837b08d40de431d84fe314218dc4331aed0bde5d68c22855309fc18e403186e200c2105c5170415099602a816684c3131c210425988da37fa0d9c42d1b9d068e2878598807b0e0c01e8b1a81b72bc42958b5e80f3198c324866b00420a941f481a30b9e2adc06d8337055212ec15a84bf00f2014402a88ad13060d8c6f640798042173c06a802f054a013402882b500f20f9c6f68363106d01e64b8898d0f6625ec03c40db81b6008433581a3009a173a096c0070365036e010866b0346173c15280db025a12fc130897100a2)) (q (ReplayFast.packedGroup 6 0xf0c059839c85670f04288839a85230e8c1ce851107b909d60f385f284cb0fb4326424786f60b3a11dc42518cd08de17686be846314446ad84790d4508be51d8a350b1a28da112c4b105aa0892115c321052908961de84e084370ef45974215911e110a105c4ad095e0f5c0fcc2c105260dd42a041e9880e07e2057c2cb0961026e04d80af16de09c45ab41c186260c320dec05b1c4d06ce2888b9c823b2f5c20283a5167e2fa2043c65907e5018628a8cdc8013034c09d400189920d4c0048001055e38745448409010e0e040308b411bb2304a030c35300022a241fc8409055e387404383810962132418c8d5d18ea261c0008e1d1ac60d4c54483f908120abc04383810962132418c82ef08e2357463a82d70d42336403080170032210a030cd6306a6000454483f908120abc70e8087070212c4264831905de11c46ae8c7505ae1a84237843919ca33640558061001209fc1ef8507070e2e740d684e7023a0c6c0d981c90262010407a81bd14e62b5c47d41bd875a181a0d9c5350a31000666c80010366261c1a98d3b055e1324177831503d106ce21c800100c20e1c00483530992339469d83df198e123c0de804908a20abc25681b31bba00fc0e0898f0722199430a86b7040204320e0cc130a96054c497898f115206844b841b3836634ea0dec439000201841c380091ac60d4c67283df091e1144238846b019a06cc6ee839114f222a442f88eb092e24bc01188a8836701841c38009091e114425684ab06a60abc16b800900c20e1c247845108d6304208bc5491829011e00b80130f290006000800909920d4c03083871a76331c02482af056a0f7c672827f022e29f456f804705de123c31185fd099e24e208bc353099210e4177804780c234ec17c8001001213241a98387198e012415782b519ca045c0238639113e00940d6892c822f0d4c1418d3b055e0dec61540478c72008c01481ad114d0006264835300c234ec1ef8d630002005c00c80131086214c3cd80470d660e441c6886508720e9454281db05de01cc068404786a6018400484c9070e34ec66383df0cc617e4155885d02ba011a030c353099207041778c43055e0dec69d8059022e0a0c004827f00c20cd460984a518de06f2030c3530992070417782af022e34ec213820b00c206cc203817a84170d4c0e082af1a76109c26482ef06f6045c141821a8383045c030828300120d4c1578d3b091e109c22884ad05ae06b40bd80091922045c0308d3b091e1144256828306a60abc21382d7035a01646728e1d0382005c4d88203915e257c4bb41b9826e0ccc0dc41c1911a20f442c81a110d504ae184812a833f01445dd412b8cfe0a2a043c00906a6132427d84f70382376a030c061010e324208ec5bf033e13fa043c35305660abc1f8820303fd0186030811d06a62b6c26480091ac633941ce8c4305de31dc57c83fb07e22f94024805905f206cc15782b5040612c423c812b010e218c10588b2810f089c0438867041622da043c1eb010e21a445c820b802e008c31c40878b1a088c3b78727152e196c0438173106d04ae4e089bf137621940f581731705018608e835315b613240048d6319ca324402c82b3055e04ac1fd83f1056a080c0ff84b105de2be418c847905f2089c49e8937113e214c49c801704461634030876f010e1c9a101c4a900120d4c264837b07020bcc27d84f7056610046ed41ff889210a208bc3531512045c0ff820b062a0d4c18782150366101c1578203043706b416b4215884e33ca105c11703fe00241a984c905de34ec247871708d631d44c241ff80120d4c26482af1a76109c20083fb03660bbc222820b096106ce18c830f096104761a984c9055e34ec1fd839303660bba08bc11d022e30d41a982af1a7607a4578411780120d4c26481ff05e60bbc02c8449088a0abc69d84270802045c105c3811ac107fe0ff8d3a837b06f460941ff86a60abc1fd83f106221004264835305f200241bd8c91009207fc100c223131d07fe4c4885f02e605a430886871826376c33b411d86a604741578d3b130a07a65fa849906d906f66ed85bf09f609c434041a18446089208ec98506a6132417780091a76123c38b846b15e10026264827f1596002208bc4b1066a123c17740c7802e156c145403b920a00ec4f783af13fd00ee1d68a4680130d4c1578d3b084e13246728009018e0bbc1bd803b06320c5425882d704c216ac24c84db15ca06b408b403b86a60abc2648009018e0bbc1bd803b182616cc5fa40c786a60abc69d84270992112c6f2403b86a60abc66c84c919ca0dec55c803b19fa06e40d682fa807700ec09d4061974217ea01dc00906a60abc6b1803b099233946dc8ab309f613dc2da85790416067c177813702ba30b201dc353023a339426482f3055e0bbc223844b1a76109c258838109ee16d427d803b058211346d78411181615fc13f8577041613a410d819f04ee068402c8df915a60b1c6178d4b07be08dc15a84390092072405c856903f603ac06384671596018411881bd03d227144e987f7117a005c00d842083d307fc45d82150fe906f60de81ff0402003c0f48804840308040f4ca7303d108066cf880483ff005c53e41bd93da12f452488d3104605cc6ac406190de01840b989ba80c307fc37d820100c206f439642018dfa1bdc37c86ff0402) (q (ReplayFast.packedGroup 6 0x13d20b0c161026d09a60018361180234ac5ac819b04d21ab2099c30314ce19d208fc11f061903662728102800700042008133055a0364001895c8267000c1568b5902660b5c1be881b147a03641e98051139e14841538b2d12350b5e0018437055a2d641be80d900060a9c24b881700222462156c00305ae0ab428a840b12b90ab623382ac85af2d641568003034228ea156c00304fa100c15689c3139e14545ce8428855b2d641568003080628f44f4829b085a284416b8960885b06b440d8e170046014411182c9173618ac6d1442988522732201c00316b2272c277800312ba100c16bc0b50562316c69481ad05ae12ac216863c89df06b400189e51c2e125e3c98a3a88cf000c0a14437897a272a200c00311950e6e233843684570b0411542cd91d200644b8400396b2000a0a5c4bd1055000e001814b0266261c1668019016623ca118c79d0fc6004447541338a2a100413e8231092d000e0a5800305b203641cd84ef1b6606b413e80b5001a100c09980190aad13be0d689c7035a09f405a800d0806006409988fc87370e6c0014047808e20e400787b488cf004400a8798886f1f0c0078840800726b400143bd897a29621cec39d100e005c3d6439d801e004c43a4319897a081e1038805002e1eaa103c00f002621ca001c00306fa000c103821b052e160c1608dc2840f052c10382a705250c4618887ab002a1f42188c00f0022213a153c0b306210a4e14987cb002a1e92149c00f0022212a103c14b10da003c3fc40038006081c0d689da840f052c70b89fc8007081c0a5897900060ef2103c2070fc6385c0a542078296004c4c3414b873a145420582070296228a06cc4031a520362103cb59054e079c014814b063107e609c8d890275052e5ac839d0a2a102c0a582a7052607e4103895f129d0a4e1ce814b040e014c153802505260e1c68582cc840f145413e8b9d059a0a0c103843687730c34068439d935a0a9a1c6c4bd14a10c3609c8b790275052e15381e700a632bc0e482a7004a2a643078025029503fe1808303112d036605a84031b4e160c1c6830d01fe036408243198c7e236a05fc1c9017d0c461be858315360f0c62a81031bce0332153cbab054d0b9634183070bf6021459842ad8802316c15881ad055a07e41dc82d6855b145413e84b908020ac462284ef09e615345ea8150821b0cdc08642a7854e25e415681ad0f790ab616c802f055a100c05a8ccd05ca0c62156c02f11b614ac23342a7855a006c15342e5835a2b6c66680b50806160c5a782e502b60c341ce810506220e321decb8b02ba088c5b0439b880602d46668319983e129c21a838c855b25e423389b885271454200829308720e6c61b83bd0cba0832149c5cf0cb2100453582e1066e0be41568af10526361c18c45218c56186429044979512151424b452184462c3a1ebc51307ad04ae00b812a848b0c54122431188060c4223cc0171a61034e0698a8487bf0fb41ef42f388f20bca21bc4371311128e25f84a282bf11ac0af43ed87da0f8a189c3131bad047e11f811e8a3f005c38e451d843218d2137c26f1c31141e4a58801074e240a234c18514de11a20dfc4c7161213fc2d581be869b0d342a04247848e2c2c16744f58b9e1964181870d0ce913c60ca827889d7007c01487d689d312fc50544e1809621da17fc01f0f75081617f8204899f28544f6837d103910be217854c8473131c2d7823904a111de2e78476895f12fc50a435985ca0f9a08dc04d106d02b65e1811b015906f618b81bd06b1129600f87b6894712f450f40bb80b62e0405d44a187a2020224ec24700f912661938b06892f083427784b8891309f45ce4485804e120e2208a6a890300ac3e944778cb219d2237c21d0b11025613e81f70129119e11180550c7e2db45cd41fb880a07ea0d9c281036511860b4845d973232f222ccba50a5111461938af08773145425584a708a60ee2226c4930419112e2568452888f29e4319444580aa199c56c4429840e0b3204cc3ab0131109625f8994861b315413d8403061a2b6a210c27b173907e60fc823088330c04571440d89ae0d0e24083428817100c5dc80b51c050fee02a840e87f303ac60580ee86af13045f3409582aa02545e3840b06ae0034049849f1bc50a5e14b829487e7076c5428c891522034a14cc1db150a0f4414c43f183e209e465a815487db076c5428c89007e034a1efc50d07a233a2162c2c50562223c203844281a70f440698af083f7145414080b517ae07dc5f485530972124c2be8b7a82672bb4643825d03f6074c545813284b31254643423185661a8c2c18259151107e620083fb07e20f0411881f909610b3628a8e04815f0b3405743d78b5e2f84217820c80873214021437586ea2ffa0afc39319ad02a6054815f00810e7620180b507390f4e0d08a3c87231254229438d88ee03b219ac51507422f8c5f4420f893a045a106c54d041e154a07fc10501fe083419a4319877a0c621b5c23f00f90da659c829486af102c07943538a2a37d422483a0868f0d1c1ab4245898a09121a4c29515e206b421682d4866b02d4540431b896613ea18cc51503610c4605a8da9093e2b6a149c3b705860a4a187cdab01e50c3616383c3016611b42488acc85f711cc6df42f389be1694120813a85e3088c4cd42ef9b720b2e11e8182858f) (ReplayFast.packedGroup 6 0x16c4c345a9884a1666000899e8b2b012454e457382ee04da2b7c0010849159e25e800113d111e650e8a1b141621ec1d58c7108f223122aac0170a3e001229bc9530556282a297c4bf09bd147600f8d9c86a302c407d813b187a05fc6b642358a1e0f8c0ed8597010214bc1e58a7b0469094602a83510aa908e60c28251047233f226fc05b13b91366009843c89ab0f2462444cb804a007c3df405b80b626b2252c5b3182511f6012801f0f81117e19381810a063024557817982f2059202dc27b1586016a22ec4cb0ae510fe2288327030230f4064807a88772bfc09b4407819200f403e407398aa04ec0398a7080b7016c03084068867109c16a441b878602cc0018e2518aa18f41908ac0834304f425f819f192a06844a944078006128a200c51509450f7e2d58550877b0004257434d804a007c3dc412d8a8a34d444784b081370094096405b80b6133404d8424868712fc35742f5869a34e423e405b80b60bd219dc34314d1023609e8c95033e023450e429987a22a1464483e315d6076c14c84df06750bd604d84bf1435095e25e84bf1445026e000809b13660d5c4dc813d024a095c1de85bf05e90ef60258125077a088c0d08111107e003c3de43bd8fb6216c451800f12bd0dbe00788e085eb2c24244888f03d214620dbc44114d1026e4d985bf111e0bd461b8c48811b088c2208dc90c2e16a202dc08d01360dbc02d84cd094606dc614836d0ce50dbe09e809b06d3000464a4355844613d21a2c3ed04ad026e04d84248683195c3348a69046f10ec56c412d805a129205cc01f0171026e09e809b024a2914467817b069a207469c8223003e363c2918888813726e468285210802267a02dc35518e20df411b805b025a126c383405b84f6016c53b809a850f05143364257950a0f8c06981b51be1083660c856683c71a041b4419f897e28820a1c001147502e60078256811b02e4046812382860004251408d817204f41ef8123084a14dc14d82c5011a0004516408d80a20634111816b0c2e29bc0d084cd027a07144af819f039216540f1813b03f205b40da8273011a060c7108a36824712fc51d800114410236028818d02d6185c35c86110d0e184c2f580250b1a11742b784d909aa10fc2d6836f0d921b2c32f860b0682048c04640b9831a014409e80b9041a0ef44af82230a42195c334817b08821174143420d897e04f41ef820d143a288450a833f8882088c22e420d9352083409e83df031a11041ed822303420cdc22e8bc712d10836162818d041a20b419f8892841b04f41ef84cd0456363c253835d080e16e410684b318250cfe0078dee81370d1404d420b8006082a112c003044900de0078036837f000c0df404b80a2012a0dec02b0b31041e0de810681a7076c06942b185b20492060c0030181047605a811c842b0854158433b88661472143c44107b629a456c8b91067e0cec22f841b050e175a2e6c1e50cd6344a22ec45d0c35170654386948b7f0c8c1e78af08b530634232436d8b720db22c8cac3094509165788295172e2fb412243b5816a0ed2029c33d00a616422d3c4bb13f5164601385cf0b222fda2cec33d0d051216561882a87130cf402984848547008415d8389065a0a8c6c943358a3e193a0ffc1ff066902b60568bdb1785166e02c82d68ab312cc66e450180421ec2270c82d057627f223ec545096111de01e847c86b3006c2e5847709c1012e02a8630806f006c025803685cb014400782e486a30cdc2808d3e85eb0d2c6f942858606277a01bc0a1006d041e0038baf062e0d6417a40f5800e132c1a28c8f06a2314c2ac88e480cb00040924035874a0344067810701ea019414280348b33008c00e87b689f7130421084f989f2083c27d4583897629422bfc0030af914c61e285308afb15dc50540e581ca31c21adcaf1079a2f72072c19b18020d6c2648bb117e603922bdc2230a4515e6184804d0c7111a62e3861508d1035e00e80f701ad15de25d8a388aeb12ec4b54101814e0402299c1d90a65026e1aa805b06fa08dc04d4549816a15222b2c3af19c1022e00d808a8ac70a0405a8af48ab70fd42584553894e0412045c04b01150a3632586590c8e0a321dac40518fe152470383b48a9b00646184549880a2fa2223c44719f1022e007808a8a830c1c00a826a8a4b088c0108523809a13d400785cc88d3088c0b584690b9113d602689328777013400a85cd0bf50d4e00380bb1b8107fe0ff83bb06a513ce3d780230f8513be1d588ee892f014c5a8447780362a6221bcd1f1489102e4458d1f11190496092899e86530eb4667412586fa261c21b812506520c0c4dc8223088219d41dccbb30caa05b45378b288653017c02a8003018223bc1d283ab075a26d419488f28513076c1dc41258816261c21b8289000603044308455044e26e46a38223088222c4092818d097a06840ef872f136e378449a428980aa09f425e89b71a9a26cc180828907561ad44da4467875a23ba21bc003135110b600b847688530094688440b835a25e2201c1f1196d10062208b2085cb008c68c8ae9000a196430c85df05c905260a48147152d06fe1b081be8653076c04083b880eb001c0538181187a2c1c03a832915a10f4e00b8c0c84d3005c4b24003800634f41344133802e04ca16bc0b3151d0ab6111893c84d309a44e842a7802e))))) (q (q (q (ReplayFast.packedGroup 6 0xaae22c8b0284d30ecc29442599216005443b424584f62b0c4cc42199a1a285210aca530f0e2962101ccbb157a2d8a0ffc6b50fbd073e59d81368317057c16a4111973e04420c3c0470006007c2e5862b030e062c3b880470006007c2e5862b030e173c335818b088224245028d270ac1072e18a8244821b172c30c85cf0d76088c220810d0905062e4f389eb11fe088c687418793ea27c4691890082cb09f42fe850d05ea34e41e68175042a2bc459c82f306c22c242968533189a150c0b2417586460f34578416589fa0674278415f894e109c22982b2822332c42d7846b02be10bc1ea40ff898a0c543584087973632ec5b181870316072c0e78174808f011c001805b097e277407f80470166000c140811114ba059404381a082cb011c05986be822312fc02380b300060a0407f81ff001a31c402482f1010e254c43d80170221021e04380ff008e000c0b284a283ff03fc02380030342021c023800301fe128c0b281e789922e7a020c13706662bdc02041658a922f5c202825916f5052e64b80b303fd021e023800300b612fc04389dc813717041aa4087897e12f410c804700060a0407f8087099a026c08e81651ba630f40a581c903ce070c3158055059220320b2c4bd097e080c08e800302ca0522101c0030405047600187870685026e02380030502131420084b8810f011c1408219016603fc134809b14ba12fc0018165010e1f54409883b1011021e25f8003003e047402a808712aa1f9c512408780aa12fc25e8003010e088c5158515081d021e02a84bf097a000c088885712ae13d428a8086823b284c43b857b1419026e25f80030502374c0b28d0505e2026c3f28d05097e12f4001801f05560b3c180811d1455026e25f800304ae21f404d8a0c859f007c25f800302920aae291887684d308646d28046848715245eb806316f50866023800301fe016c09e84bf033e3254406836713b908161e28a8507c618dc36082ff0a2235e4121848f15a611c460d82a908a5080e3c38a2a8297000c4ab878712a9026e181811c811f0e3c6b64063894e123c2264047808e0ef4031404780c6011c000852e808f12fc03182d9008e00040478a8503b6052c29b408f897e0b640478bfb0a6d023e25f82a518e20aac07f808f10ae005c04d408f854a0b6407f805b08f213140474047854a018c07f805b0d7e011a04dc4bf000222844af8958808f0a9425f8c71008e000404d404780020a94638827f05e2011c0e4813b02da05943308b6282cb005c009879e808f071431586270c2a186c02386610b95052e13f8a8b14ed02ae2e485c7044618ea047c2a9016231c407d8351087604c42d180ab11c60e0400082cf0d4e023a031c9a900c6052c25f80ff150a06040b6899f02ca080c111814918d2004c50d8125104d080e0cf8a53024a35c441684d911b5059625f80ff07c62a140ed805b027a36cc26f81250a1a07e4674821908e9052e03183e3150a052c25f813d02f628542868125091205920a5c99f00c62a140b681db00b6015425f814b08820814152820310f604943128148840b12fc6d9887113ba14341118a65091227da0a5c0ff0296224a101c67506060cd20a5c47d054a015418185550a3e051c3088b86805b00b400f880880c7018c0a58269040a12fc09e8993024a03046a387e90026080a102c26900c6052c4cf83b9054a12fc0a480130fde08144cb43b987560a1a1b3c01312bd09a607f89b882d3075c55f414b88fa016c0a5806300be27b41198abd088212fc25e80550446196c0b4814503ce185c1ed8269066e280c4f08bc7129908ce2208055044607143c7862b0c4e195c30a86b7036e339c232857106ce061c1194269844637220a5c05b13c9018e03180ff097e052c1348a4d145e222c00b814884d303fc4cf805504d2226c43f8441024a18243d44269860609a41118441077206da134c0ff1381052e03184bf01fe09a42bc85a910f22234092814b029116a603184bf04d215e407f8595802e01542ca814980aa088c0a4822300aa18fc0a28b9a8b2b0c0c00b8a19024a1aa400f88248af303fc5198a091106088c0608595002e04444ad84bd12be2324518426981fe0eac4cf805504d221a4143c22308822b646e4866b0c2e18b4143846488ff2204092839d1a6d09a61d580ff04d21104477819e80c7016c4c5805b10be016c4c2804d08fa088c4cf84411b92195430b81b708ca05a403181470b9111f602d80ff13f90e3e6658a92836b005c2bc4165836a060c1398164854f013c1534319800613a207fcb5901fd021e2e8808685ff02cc1e28948857b00044f24235804a0bfa07fc0ff084a04f45d4817a840b1afc092414b802e004c3d140ff884a16a4158813d0b5a03fc5d48319040a08d40a58055003e12f470f8a54840b2ea418c80c11a8e0ac410282bd097a11f46a0420597520c642b4801f097a08146a086b514b50c6600982b102950af625e8830840b01542e7869d0c8e19ac1d58bb70d662d1c381838f057a11fc10240ff884a16b406085a9056215a402d813d0b2a16cc07f84cd046a0c642e9801f0295174e35484bd0606174c44c40ff8b521094158805b0bae03fc00f87ed00de1fc207fc6a9097a03fa2ebc0170026081c03787a68ba7173c34e86470cd60eac5db86b3051e0e3c23f841d040916ce5d484248b5b) (ReplayFast.packedGroup 6 0xf0410d832103161aaa01cc0390201010e1408039014e01d468b8247008502f602b80a7151e336c05e410d878e2cba05ec0b7017a0d6c14a40bd80ae0c8419284b1024e02f207bcb5b0009021e2748087000a011c086850f01ee130c2cb80810222128a07bc11d021a021c25f832f10f60c0c2518a1b02e603da08ec0871ba90436043808c81ef2b0c12882390dbd035e2ae8b4c8177058c59a4087897e21ec274840d028e2882033c04704b213a200ac217026900160028001008e035c002808704fe073c03384bf000a005400c819f12be086200ac067097e001404382a9027a21ec6ea819f002a02ec4af8368810f0014000804701ae001403384bf05b2048c50a8a1d14362ab40e883af06fe067a033c00505b2079c09140398502050a019c245005b140c0c08357064e2f142618476800b00144cf40259196257c51d4005807200cc016821101ee0094002804704fa095a002c2b100aa12f4023813d010e0a140028c3d0a06019c59d400599fe0dc40028d2d0995001600c8b37000a1724527867d0b16074413440878562011c4f68e09046a290c52083b3168e349451f4025808e035c02f8047097e0f6402a84bd094612bc50e88c513ba131c28985af03a20ebc012818d1a660064381808709721bc46578c8b0b8a0b6c1108d4481ef084404682b100aa011c07b890305fe249c48e811d0f3a043207bc2b1008e06840a489fd11b6295c07b8a448343382400881a084230154001821108522aa425f8a1d118a27741b38a1a8423000c046c047097e035c4ee8a210032052201cc02d04f600e418c808d030f2b0c091408d808e24641ab8a2d146e08bc51d81d1075e088c17e403984f600cc0168047030e023401c821104af2b0c2ab42118562015413d84bd008e04f40338485003e00442e5861904222cf426842119586326201cc13d011a0ac416480470072047644e891d1246249c19f8920807302341588283097e04740d0803913710686414825710590476267811d1489023613d8591097e0234257418796b2000c01984a303421454121411d80220522019c02d008e00cc08e831909d2049406089e711fe278c2b387fd03a20ebc6a78275128d0476019802d042204740c380c1050b12f413e8ac31319061e08e80c1008e23ac1588055030e200c3ff880704af0ebc14341878022061a08ec047027a047425f8047094612bc50d8a1d13ba095c06b83ab083a1a6400c82ab0b16190a12bc4bf095e28744ee83b914410846023813d04ae047661e8503030236e410881dd047e047459d4257808e12fc0018b5901ae107450d8a1d13ba0f6c5104033805a04f4019824583021264164403384f6011c0198319024628d45168a3712322b0c1d781d106fe28ea019c28304f612fc016805f008e095c01981250946035c2578ac3083a08cc51040338066351c02384bd136e354c584403380aa0a0c13d84bf00be011c0198915122624444868ac3122e088c119844103921b1c230403380aa0a0c25f84bd00be00cc14281d1046609144cd428584f620445138039158628a2019c4bf101600cc6a88b0c84b309ec25f84a301ae12bc4068ac30072288212bc0030849050e05a8a5c818303046a3411d80ae33b203ac07514b9019e13b8db903f100b60338257005a0494274402d823a12f4023802d0286349451c4143808e04744428919009a050a10ec01f09d60d346a7881a82870b3c023802d0286205c00f80aa805b12fc1a18877141e09644858a09101200b402681d10b9a32ec21c821d04461624509425780ce109412b8d251359095e15880030536015402382570f2e0ef40a4828505de24ac277890885df052402a84670562000c02a8a050702201a142c04710a221d444d87ad075e007c23f42578562000c02a804704ae0a1449387cb123a007c1b74285828e26e212bc84b0f4a224c01c8888839f35342514147802a0522033c047027a019c09281ce80cf13a4023813d00ce0ac40e7414582e60c1c02a80050b8e09ac34386150ca6135c19d85fa80cf011c06b8401097e0bbc023842f081a0cbc1ec828500ce00ec374825680cf005402a84bf02e60eec21e80670bf6051c0a2841d0609103613d85908777015425f801f0a3a196434683ba84af2b0c12b43bb80aa005400285df060e05cc1dd85411c1e1034534442f897e21ea214c003057d10760e88a1c850b0c1c142440196b20bba1edc3b306fd0ef625f83bd029216544fa43bd82922232177c2ef024a0ef42748149033d0ef60928047097e035c00a887a85df011c09e81ce8137163404d41cf877a36e417781ce879b004400a879e878b2034007887a874f1e741d387fc877b04ec09c81f904e62d721d3c79d002223fa1c7c01f166e27721c6c5b10bd10e066b585cc86e304f464c838d1b2a155a1b3c30108510d8625f813d142a32545058a1b1b2a035a1a8cc63020a38045784335987236d4355432b9b160cac22142ff804a007c3d742bf808e035a132c7c7001e211a0f2cc1919850506023891c81ef00645c689a081af12fc4874039803e0792019c011003e12f414180f7165a18cc2e286190bea177453a816d02ce05040a2803900660e9c06b841d06e2121c13282be83cb015400881e5088a19641d28b11036d0b3e00a82ce80c7018c30e42cf80221e82164c45f06ad058613c817702c1)) (q (ReplayFast.packedGroup 6 0x7e00289790082011c00f80b1000e0df414b8b4f111e0b0c5ba815b02b2034c07480b481a703a44588047169e055c14b82b501a600dc43040d3808e0df43f540418082265205ac1af03e6058c078840909620e645974097800e11740df4041803e02d4023829b012e034c1a981bf0082036c3f589b30a4a218206ec27704e6060c60440db812e26e2069c0971372007c05a899f1a0a011c111804316d205743f4801f1a0a02d405880210156004448e40979aae1e12020c15d1746300c0208ac901ba053a023c1a1130d007e0db88f1003e257402389b3012e034c037893a81a7355c04bc097003e257204bc963008625b203fc1ad01a6322421a80d880130024578404b893e126c5444047808e2d64025829b012e011c002800b1586007c05b8689098204d40cc85b515422a940c5815506ca0d24129849102e9012e0238005127e2d6405b810112a5011e260800b034a011c07f804b0bfa15d2025c097005a06940d6804702660e6c00f804b116201fc06d80f703920ab465d40db808e2d3c0ad826d033207740aa84fb0276141426e8348808f002c5ce8b4f02b614fc001804701b5025e00f81070536025c1ab81a5035a30040cd81df09f614145e783491b620be426e8337027607240e1862b0cae2e3c4ae41a5800a24b204bc107000a002c561868900162b0c00381ad162e066c5ac815b03c202dc0b18aa1087e2f3c04b4107800a24fc03a893081ff007c4a889590086354203ac19b180206b403a835717a5007e00f81b7000e03fc4b3401f820e007c25e893e803f000400f81a4820f06dc26481070002007c00380e505ee1ac417c85750faa215c2c388a0803f06dc00f878706a506fe003831707ce0b741a4411d80fe047200fc01f00162b0c18e81b7000e132435882f9020e06fc07281ad10b6072c0e28968839725bc45285870fc107160de8966837f25144eb894110aa06f62c681730b860d5200fc001003d06de4a581a1854a341a0cfc1ad1c2d06760d6880080ff01fc01381bd00361f520cac2450059063659184bb19ea013404c8a548317141455041878f2e173a0c0c159026d05fe28981f5071905e61e6826482eb136c57241658036003c602416384da09746c0415f8d46057c1e080030d56109c355800502f225e20afc3c105662bc40b183c115e20acc23681650ad2115c001815f02ea00140bc89ca82eb05941e08af105660be421c8d0514d2195c290416582ca0f0400186ab0d4605d40bcc37b035a0b520bac3c10d562ef42c284ab02bd0596002858513b5058e1748ae682c32b0c4ed414b838a07b40e141498542173a0a3c3ad09a5028e0b980131a5e0a3c32085e30c2a2cc4595816709ea028c20b824f0a79050e0d68141800a25e209fc4e501b22a44646413d82ba122c1f0404b805a012a09aca9b1866021c09b4133835a0a640e5842115362d3c043819902aa13ec0fa825f0a0a146435683c30c3e0b543554127985a0aba06dc519025a0c8c06d817f186607c46c08abb0b760664133412589760c42016c02d187a140c5e283270302101c2284123809a003c00e80aa823b06f428088a08223098c0d14101852e0b0c1608b4f02b616fc04384b10b6e06641a586ac81ef04e409d817f0345039e2a9812e81bf35bc05e80870665035e05e8b9d02fe37a200ac0eb01e62d9c1098014817b14fc6b7827903de02f2060c0071af603aa046c1ef011902f66b781a302a502ee10486cc8173073409f8572815f20745cf882a814f00040e5408d83e630ca043c1a31866087a040c1d100320c1203acaef161230040cd81bf17a6039c586405f9c2e0e2a023c175039a130414b888f058614fc2588d290b5606646198d5f04f1010e02a852108820d0201cc04f02660a8421640338992311a014c84d16a5009602c84c90295007e25f8952800b15bc019827d003e0094002804718f2155a00fc025008e246401480250066049413e804704ae007c48189270f3a015405540298066049413d8075004a011c12b80290506017c0028047027a155c4938043007100a60018140803f12f400f802905fe1f0c6a787d080eb00cc0928025008e2484001827d008e01d412b891d0f9602e44934075808e212a033cbb50ca900ce15f80258102011c019812500ce0e9c03a827d030e27940608024810300cc00286b50066019c09280050246205c0b28011004901d6019812500ce12f410e82cf04fa22140c38a3b009a02aa033c033024a1fac008800502921ad44dc4043839208ca019c03309d100e6286813b01ae07e2019c067000a021c0198047027a010c2638597010230f40c0803916b6139c23981d903aa0f540b084a70b6a113c2c0404380ce12fc0198087000a011c03a808d017612bc2518a1b13ba00641d6836117be0cdc021408d80aa285450d838f101901d607b803280cf00cc2c280048087297c2848195033a037c13c4039898e165c61e85030302138c0ea81788067023425f80870072010c019819f00aa148432b8669095e08dc0db4033800a02ec09e80470066144435183c104360be417986ab0a5a02bc17880551b060ff4159843905c2195432c8c070ba2186c4634043810e00140808066807302340238087000a00e405e8047000a021c03380398202029c02b80bb0502144401c807500861a8c1e082f30a6635e466941018d46) (q (ReplayFast.packedGroup 6 0x145400780030056018466e80631c2e057409e8b8b02a6310402381d703ea011413c4063812e003c02c802b00c2145466e898680c3145414080a902be06b40a3806309720edc137822512fa0c846dc81e500c102a60d6823080ef068c2b94061852a0e0c030860106d607c2030cbef0a9d01161c280a9008a04fc062849c8057068403b802b012e003c02c851502be06b40a383a500a224d465f852100c214541378b5912fa249c05f882c805700ac4c3407780560a04007812311820a0404b800f02462d6405680590a2a057c0a388d7074a09bc4be81c911b60dfc46a402b801e01ec0d080ad00b21454140800f024624d4015807711aa06c44654077933e06846758051015a016428a8097126a00ac14081b1067a0694413815d158626f403b40ad8f0e01660d084bb001e0a040918003194e025c0d081ad00b224d4015805101562d6452c40598502068400781231c2e016401685a680b3068425d882b1c2e004402c82b513f638944924059812e385c02c815f0a220734483812d03d501665ac8e170502003c09180ad00b2315449240ad801e000c1688a011406241c503822317821634113859f0ed5016602c8321124a086c00183c3083610cc355400f834207b459180ad015e025c0d081ed03f607e428b8e1703de003c0928c5505f212ec0598835037a20c2100c0dd026e04e419982cb159209c42f341fb82ba2e2c0a98c3b16d507e60d080ad03da07bc66e812483df12ec10341ed812e06b405681ed00c20a4a0f6c0ad1c2e02bc0d0893500562d641ce89f7100215ec43840af8f0e068425d80ad012e068417b84c1070e2c8c00780ae815b07bc0f680ad034224d465f861916b207e41aa89b883f3148452941ef834207b425d8097034224d401581ef16b211a452c41ef812e0684266893500560a046a68469042907b602680ad96b2068449a80ad197e148444940ad80aa014404b888501ca20fa03bcb131735016602c83170b360c4c14a80ad07060ddc03b8c4a832306440cb827881d31fec408880f061206f204bc09701d107ae0ed8530836707ec2b183b480ff050403f851103f606cc05e8b5904e607640968b4d02750476234899a80ff267c0d0811d000a34144bc851102be0a040d98c01175a2d640ef812303d62184181807f065a12020f5c85f13122e144c741a18006265208ec99f0342000c02a81eb16b206b408e81ad040a000c178815f046207b20f5c1a101d3001407441a19a0a22c44cf80270a22057c0f481eb03662d640d6823103da08040d089bc83db17245378b01173507ae0f48027000a14440af828112e20b340d088f683d32d6410241d583de07cc13c40ef87fe03ba0e7c4a90a15072e320828b038b0a842e341c384f600320dfc40517ae0f5c12140bb860614ec1e94007800e02ea00ac007002906de00382888363001c1fd408f800e023a031c00700c506be0038228806b001c01a41a5800e0a320d0c007081d067600383f88307001c187417f800e0a420bac007083d0466003811882c7001c6684161800e36a2085c0070215051e003845a828b001c5e4413f800e10aa099c007152504c60038378825b001c6be4123800e297208ac0071a8d041e0038c708203001c65640ff800e2f3207ac00716f903ce003863c81df001c07740cf800e033a078c007073d03b600383a081d7001c1d140db800e03b206ac00701d5034600380f2819b001c06640cb800e032a05bc00701a10036003800c816325fc25d800112e5029635289d880ff001c153407b800e1afa027c303009e005c32286570b960f4c14e82de803300640a340798b720f7a037c0170495010625082988027004c151401f800e2c3200ec0071539002e0218980801330f4714853515961692003c0b7035a001c00480f1102d0026003806f014a0104152801f001227ec51c80f505da296409188908013001c0528041054a0af405b80090149001e05b80a5035a01bc02082a5000e0674004882a800f01bc4db8041054a261c0528041016e002c4308b4f02b2056c1c38007052e010c03f85450456361c4dc851302fe02c41f88177064a045403d400b816e029402082a5003e002c091801d1a9a00244fe401d801e007c00e807913660b940a240b780de001402082a50016271c4ec80b71396010c0b040b7800a029402082a5138e01bc4ec82c50ff2007c55682ed13b6048c436406f800a25e403780f1133d01be06d80ff003e0294020838701aa26e403789b3020202da07fc041054a261a078c0010149036e020801f03d60fac0528ae10b3102964ca807980f2025e25f897880f306b43c287eb1aae26e4020801f00f2048c00f804107d22e44052829b070e218404b899e814b01041c3801f07d20a9400585a7035a2d3c052853f1586056c03c89fd1722048c4f28871099203941548e15035d00260208387001101060028040816720cc0af88048083010405987850082036c5ac89b881b7010405989791a0206b428a801f00561fac0088bbf1a0a02aa059c0db000602cc47640db81b603a600189c881b706b4001801f0fca00740088b5905e2080c0288d0501ca22aa020c0411a01034e1f683f2816307a40d84009969e05640d6801f01aa04fc09680b1079e00240eb80b58806068a058ccfb003d01fe00f80d500fe02da023c13102a637140a840419a36) (ReplayFast.packedGroup 6 0x7c5a78297007a135400e8a9b035a00140238007035e2aac03e4007819201b45784005827601ac09940038342003c00a8cf1002e0054002800311fa00ac00a8005117e272c0d0807f13ae001c01889d4801f057c00b8027001d005e0f38015000a02c2001c005002a001c00185590786315435580591396166c18982d701ba046417582e7086a0b1c0dc81c1007e0ffc08140038006005c00a8044802f0054002800713aa005400280591396009400b405985b2003c0f48026806310645318b328057003c083807f004d005e00a800310ba25c400b8972804f005400180450a2a016200ac0150366003a00acb59035a003c05e80150062009c0eb8072804f003c00a80bd0666009c1fa802b04e60a04006810500ba003c01383ff005602440a6819c802b35bc05e8169002a25f2018c06100560a0400680490062019c042808280cf000c1e24027804e03ac0078b4f00ce05340158d6f01a212cc627812f000e12a424f8c1280cf12cc29f800700cd00ae29f8027000e066c01580eb0966019e03381cf011900ae14081230336300458b800f017a009c030800707fe152c071808d096603b408f806f005632cc0eb80ca8057066c600854b001e0ffc58b808d004e12cc076806f07ea077c140800d0092000c25883bf002a04ec0b680970502048c0184027804e021c0038281001a026c04f80a300ba066c5d681e10056313c24a8b2716f612cc078409f813614fc04f80a5175a03ec5d340a5813e026c0138087014a05540a880bd03ae0a04006800700ba0c3406580b701c20e545bd81630952015a052c09b050200340438b1c813f027c04d8281001a021c58e81e0813f35bc007409b8a7e009c043800700c232a4113809b035a027c5e0845309521244249850b1c3613f204fc087004e027c05181a3169d028e03080071c2a0664259815102aa03c40b1825f16f613f45a483dc813f0054136897c81370a0409180bd1ade05f46e880db01ea026c00a83e10305026e0be81d7021e0922013c087000e018465480030502123c1cb809b001a35d4113841508e202f40be824903ae009a04dc00f05020034024808707263044247800308a601742388c0103be038c0668015027605b4018809785e2196a043c087072e2efa043c4490992021c0464091899202360038e1519dd021e0d6808d159e021a046c1930332001c09b833302722b247098014810f11240728b7701a2003a042c0070006329c510801b01d21e7a033c155000e12cc18d820f164d00560338c01035a003c6b78155008e3104034801481072d640018031023901a6073819c804f003c030806718022d640d68bbf00d2051c0e180491ade318c07780d51bbe020c0038003194e15dc56a8b2309760cf4013854114a1020e0018179141621ec0038003194e288450e852101360d644074069835a019c6008061001e35bc0348047025e0052033c0610412077411e800716b206b403384b3010604dc5a48acf09f1020e03384b3035a2d640038b4f159e2c9c08b854b092605fa033cbbf00c22d640d6820903ba08f419c8db9000e000c1408137159e019c07580ed0a960ffc0378cb30a1613f41b2812300620682037c007169208ec27e83771b6d019e0308339177e06b45ac8067028e2b1463183930722036a033c1ad00c20ce410481dd047a04dc5678bbf16b2077c6dc81c9000e01a460a806709fa112c2854067866e10e4140800d00922efc2bf806705c500c659180310b4d01a625383ff020101862888bbf00fd015e04e809f00ae06ea018c00f0366005c0038582802f01bc03083b10766005c2fd803109e9005e0b9804d0612005c30c86110bca1a1c59880691bee135c20b858f172500c60268309002e0214127806f00c20ecc1d884bf02e601341848017166201a40d3822d021217fc30186210baa1a4c0c784171c1e00c4095406f8612005c026817300de031c03485e3038901be030804d0612005c0378df70d161914655828a80df05cc0268309002e020c2c986c3065a1754037828b025606d432080270bc63644598406f8b261b0c34985d5009a0c241968173002e0adc018806f1662179434581a909ad00c60b9804d006218643088da10d0e364426b403182e601342fd80310b961a2c20b84d6810705cc0268309002e021c59880830256135c0a4868c810f01341848017010b178c0e54083809a0c2400b80870516020c04284f48107005c184808705160134041808599561862041c56b0ada005c184808705160ae42fd825506e6118c0428083082e1a5c1858ceb053e1232043c1ab002e190432386150bf613d41278005082e1a443108ceb031d01860b9804d0612005c1478d2f0c82191c2f18b31000a028c67585f0800f06840308087000e003c0d985a6800f0a0400380490019001e043819f011a02440108281001e001c0d988448123067c234408d955226e2003c15d17460034003816d011a0124458814f1b4206141d44087800a1e1c63d4063984e0172030c061001e06b4554815f014e070c1ab8281098202f406b8d6f04e60ccc18f8323010e03dc1a88063159e024406d8bf305f603ca048c54b07fe110c56384fe80c70fdc077855a80c3000c21085150089016600181bf008b128c0524007826e0ccc09c808d029e064404880068057060c0b084ab094e03ca007c09700b2)))) (q (q (ReplayFast.packedGroup 6 0x34aa002c031004e157c01084bf0002003447e8005002233c42e5801313ae161429089da802712fc006855f0042009c018800111fa00442e485f50b9618ac2e7869d0976004a006c0270abe00bc000802504621e14006803100422ab423484e1124e00644fe4025801a132413f87850bfa00c4013855f004200bc25d84bf0002388455682930156173c2e585c9124e295c34e862b0bea004e22383af03a215940a584230a4d0036018802709760004006802504f6004c492854d0b4d004e60081df0062009c2af802f00023174009854d0055004e01880270abe000448c8013120500ae4a583e90a0d0096000855f005e003409182931802077c0108025133e18fc4dc402595861e12006c031004e12ec000800d113a23642a688c104f62b0c015400d801a00c4013855f000224642bb80110a9a36844f2852104f604a2006c031004e003413d8024801b00c4013855f0976000400689250026240c0218ac3124d003619e80270abe0084017800100220e2413582f9006a1e1401981f718fe338c6b7819d001a056c03480c1020900d62af80210062004401385cf0cd615342238c25074a2bc44fe8d6713f100ce561896c8063009c25f800100aa0134028803111fa00144e5886d117e37ec678403180a2013402a80270abe000401888cb123215dc4428c5d003e257466f89e48063014407288b0804f000c4d44025801215344c34009800223ca002c4bf0a9a012402a8051139600cc45f40018002000c4d48143004e385c25d8005001200c401c8021004a02642e385c50b9e178c2ee8c9f008200fc00180270286385c25d8005001200c401c80210b9e327c2e285dd0b8e178c01288d9031a00d459140419196221451b80358142076c01a403f8286009c70b80050012026413f84c90bfa26d201cc0031056207440b8099099209fc2fe88288063000c01280050012050c0138e17007200c440e80530f7900c600182bb00262d0c05d4025804a00c401cc003000a002401381430f4a004c44440318282050c01280050012009c60081df009e18ac18184bb00720cb433681c7087220ac237882c804b041c4cf400980aa014408d81070a8d00160028169017a0502002c141000a00c425580b903b60f2c136810b026212dc0044005828605040128145000a056c0d1803103b62a1458f8133019e050425a80c28063009c018800180022652018c143126a000c4d487eb194626d2002c14102a20504002802507c600c40e98145007e096c3e2403f828200de0cc8c808063000c0678ca5019500960a180d902810006032814100020094013c005130d009600189a91c2e01ec08a801d00921fac4cf88b10036387c35489b506022c7c4d9401782a6055c0aa818501162c5401b40158c5205aa000c01d000a00046aa400f83fe1f82002c005035a003a002c00f1536001400b8027007e005405e80df0386075c199813b061a2d240b680b7079e0f24012805d177e0d1c18d4025800602f41998b49194e01440c2814d02ce18642f28657004a13241a384f705a630740684025800602f419981570afa009419a80d1024200c402082b5052a0be44068b2b10f50106406805710f500c659184bb0b3a2942012c4a906620d2200ac003002e009c0078a9b000a00c4106804104022d2401281d703462a8428c8bbf0006104c00a4041807e005c0138005001e00c409a8003084214640e1818b00ba0c541a4403f8006005c013800f15360014018820d07ca041c600819b007e104c0fe826d04be023c07e80410b7e1ab408c834f06c63632020c26d1c2a131c00ac785002900fe58b819b18022a6c0ea80df03ae04ec18680cb00e202dc21880e1013a0d8c1ba8a60804f001400780311536009c1f2897b026a09e40eb830d18ba04ca018c3d1008206da013c003004e005c002827b007e011c02280ff05aa12b41bd8377158600c4264871680af006c05081650bb60222022c003008e00140078a9b041a009c00b832b0aa2015c136804480af2a6c09a80571901011e0078a9b000a07d40fb8135008e015e0eb8024808f003c0fa81f1034606040238138808b2d3c0888154807f009c14a86ab07920704002803180ba070a015c00311b6233c02188ca804f003c00b84a709520b546448295004e36641b64027953608340028331026a07d42de854f0966066403c4017801e001400e8001002e017414b82c109aa2d3c4bd8d3905ea02540d18d8d022606ba00bc00f169e056414b82c109aa0074013801706be1b140498d8d14c2055423d81af016e075c0ea4027800600040078297058213545a7801d000a2a24013841109623634578847b016e075c03181a2804f003c544829705822d3c54d80050096102400b80570322065c0eb8135004b0c34099401780020074002805c801f016c4bc400b80020172002c27b00162b0c02d8005068a275c0ca816913b616847108003044e272c22a8d690006088c021877b0b1a274a005c00300b600140ca804502f608ac0008d8f13960d7400584c7094900160018169003e2a6c0168007001e034c106807704e200142098e210f0a00540f18aa0802b000c50e82270b4211544c882f114421de43bd87770b1a14e451140059536003c0d68169038600140238137030202d2007c1690179001e0b48b4f0456068c6c78aa7000e10240f980d0800f) (q (ReplayFast.packedGroup 4 0x1441f7801b0fd5003e01281410002050c0a9815b005a0014012800f1161004e00188ce801f05044c380250002050c0078017004d003e001814300021e7400980190a36008c0078155030a00bc40f8173004d003e0288155030a333c68e861917d634640b5801b0446003a011c0010286004c3ce8155030a01440118b4b0056009e01380288047000c011801b09e60eb43ec402980a21e7401481871a32006c3cc402b8006005c0b9881f075a1f32014c00310963524444402782aa00640cc80b88033000c000801302861e7401888b100a2006401d871902e6008c014807b1992267a00cc155030a00cc00c801b00be009a00cc00300a200d440f87c90fb205cc0118d11005601ec00c403580a21e7470f89a10d1e346427985f70ba218b434d87dd03a20624670816b02de05c4293824d01f100ce001879d00661f7c3e78d65104100ce001801b17d634745204031800205540c281430f3a00bc0188049003900c62958b4a805f000c3ce80511696059c011801b09e6186419487d8805b00140ba804b154e04ba009ca9f00261224002401382a6050c2598cb71866068c07b8c3f0482138c0aa80130009009601281408057000c444402595de0012010c01d00090066001881f06022052009c4ed024d004600f802c800b00144ca400d80ea) (ReplayFast.packedGroup 3 0x74024814d02b60a5c01e82c303be371c1a58b2f064a35cc03e816d02ee2a8432d82231371005e5a7815900222d040a6829705820b0c6e3835d021a0d2a009c00500160072007c005000605044c38025001e006400b81430002004c458802300362072011c00300a2077c3ce80231092366c61e402383be01443ce80030b9618ac0c4830508d2072461e840a8027000c4c380250026005c4d540198006004c00b8a3f0012050c00b80191162006c02681df010200040a1879d002e0064458800300360134234843714810066001881c802716640018143002e00043ce80130602125c3f440179162002400081430f3a))) (q (ReplayFast.packedGroup 2 0x12401b819902fa25f40e4823f00fa0c9425882610012001c00a400980320ad4006800302aa007c0d6801302a6005c0ce818502ae0124004801515ba0ab200cc2970009005e5ba8c610d55004e0ad8b4e801b000c60080128007000c0068004800f088c3f94003800600140098017169e05640088b41000e) (q (ReplayFast.packedGroup 1 0x73401b8154800b000c6008005003a002c0018001039a32dc0bb40018002008400280190586082c006801f0006054c01e8155035a004c0c280111692) (ReplayFast.packedGroup 0 0x781410002000c002813b03b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18972 : (runProg 6 (evenMask 217) (s18972,get4 s18972 0) p18972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h9 h13 h21 h50 h51 h52 h57 h66 h67 h77 h82 h85 h89 h114 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have u16 := (R (R (R (R Z6325 u13 13) u52 52) u77 77) u116 116)
  have u80 := (R (R (R (R Z6326 u13 13) u52 52) u77 77) u116 116)
  have u64 := (R (R (R (R Z6327 u13 13) u52 52) u77 77) u116 116)
  have u128 := (R (R (R (R Z6328 u13 13) u52 52) u77 77) u116 116)
  have u25 := (R (R (R (R (R Z7438 u13 13) u52 52) u77 77) u89 89) u116 116)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s18972 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6842 u52 52) u116 116),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u32 Z1420 32),Z7761,(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2229,Z3452⟩,⟨⟨Z306,Z7008,Z306,Z306⟩,(R u113 (R u65 Z1705 65) 113),(R u48 Z2403 48),Z3762⟩,⟨⟨(R Z614 u80 80),Z7250,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1930,Z2840,Z4880⟩,⟨⟨(R u82 Z1140 82),(R (R Z7422 u13 13) u77 77),(R u82 Z1140 82),(R u82 Z1140 82)⟩,(R u112 Z2073 112),Z3152,Z5786⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6866,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u25 (R u21 Z1477 21) 25),(R (R Z7786 u52 52) u116 116),(R u25 (R u21 Z1477 21) 25),(R u25 (R u21 Z1477 21) 25)⟩,(R u48 Z2254 48),Z3536⟩,⟨⟨Z354,Z7059,Z354,Z354⟩,(R u51 Z1775 51),(R u112 Z2437 112),Z3854⟩,⟨⟨Z724,(R (R Z7278 u52 52) u116 116),Z724,Z724⟩,Z1963,Z2962,Z5240⟩,⟨⟨Z1201,(R (R Z7463 u13 13) u77 77),Z1201,Z1201⟩,Z2134,(R Z3206 u128 128),Z6723⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z6901,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1558 96),(R (R Z7820 u52 52) u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2312,Z3635⟩,⟨⟨Z491,(R (R Z7131 u52 52) u116 116),Z491,Z491⟩,Z1845,(R u119 (R u113 Z2708 113) 119),Z3876⟩,⟨⟨(R u51 Z943 51),Z7327,(R u51 Z943 51),(R u51 Z943 51)⟩,(R Z1998 u55 55),(R Z3022 u57 57),Z5617⟩,⟨⟨(R u25 Z1255 25),(R (R Z7487 u13 13) u77 77),(R u25 Z1255 25),(R u25 Z1255 25)⟩,Z2170,Z3317,Z6746⟩⟩,⟨⟨⟨Z262,(R (R (R (R Z6940 u13 13) u52 52) u77 77) u116 116),Z262,Z262⟩,(R u96 Z1606 96),(R u48 Z2360 48),Z3697⟩,⟨⟨Z544,(R (R Z7173 u13 13) u77 77),Z544,Z544⟩,(R (R Z1896 u33 33) u53 53),(R Z2781 u114 114),Z4396⟩,⟨⟨(R u82 Z1027 82),Z7375,(R u82 Z1027 82),(R u82 Z1027 82)⟩,(R u119 Z2022 119),(R (R Z3100 u116 116) u128 128),Z5684⟩,⟨⟨(R u25 Z1364 25),Z7738,(R u25 Z1364 25),(R u25 Z1364 25)⟩,Z2192,Z3373,Z6778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6848,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1440 96),Z7769,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2233,Z3460⟩,⟨⟨Z321,(R (R Z7016 u52 52) u116 116),Z321,Z321⟩,(R (R Z1733 u33 33) u50 50),(R u48 Z2410 48),Z3813⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z7256,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,Z1943,(R u119 Z2876 119),Z5033⟩,⟨⟨(R u21 Z1151 21),(R (R Z7448 u13 13) u77 77),(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2084,Z3157,Z5820⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z6871 u52 52) u116 116),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z7795,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,(R u112 Z2274 112),Z3559⟩,⟨⟨Z391,(R (R Z7072 u13 13) u77 77),Z391,Z391⟩,(R Z1787 u33 33),(R u112 Z2474 112),Z3859⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z7284,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,Z1970,(R (R Z2971 u50 50) u57 57),Z5307⟩,⟨⟨(R u32 Z1210 32),(R (R (R (R Z7468 u13 13) u52 52) u77 77) u116 116),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2142,(R (R Z3233 u55 55) u64 64),Z6728⟩⟩,⟨⟨⟨Z194,Z6910,Z194,Z194⟩,⟨Z1570,Z7825,Z1570,Z1570⟩,Z2332,Z3644⟩,⟨⟨Z504,Z7145,Z504,Z504⟩,Z1853,(R u119 (R u113 Z2719 113) 119),Z3884⟩,⟨⟨(R u51 Z956 51),Z7355,(R u51 Z956 51),(R u51 Z956 51)⟩,Z2007,Z3038,Z5628⟩,⟨⟨Z1307,(R (R Z7599 u52 52) u116 116),Z1307,Z1307⟩,Z2177,Z3323,Z6757⟩⟩,⟨⟨⟨Z272,(R (R Z6945 u13 13) u77 77),Z272,Z272⟩,(R u32 Z1632 32),(R u48 Z2364 48),Z3704⟩,⟨⟨Z557,(R (R Z7189 u13 13) u77 77),Z557,Z557⟩,Z1905,(R Z2786 u114 114),Z4596⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R Z7385 u52 52) u116 116),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,(R u48 Z2035 48),Z3105,Z5705⟩,⟨⟨(R u25 Z1375 25),Z7746,(R u25 Z1375 25),(R u25 Z1375 25)⟩,Z2204,Z3382,(R (R Z6786 u13 13) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6853,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1450 96),Z7774,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2238,Z3517⟩,⟨⟨Z340,(R (R Z7025 u52 52) u116 116),Z340,Z340⟩,Z1749,(R u112 Z2429 112),Z3826⟩,⟨⟨Z715,Z7260,Z715,Z715⟩,Z1954,(R u113 Z2927 113),Z5090⟩,⟨⟨Z1180,(R (R Z7453 u13 13) u77 77),Z1180,Z1180⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z3179 u64 64),Z5835⟩⟩,⟨⟨⟨Z148,Z6876,Z148,Z148⟩,⟨(R u32 Z1532 32),Z7801,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2281 112),Z3613⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z7076 u13 13) u52 52) u77 77) u116 116),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1815 u67 67) u115 115),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3864⟩,⟨⟨(R u82 Z920 82),(R (R Z7298 u13 13) u77 77),(R u82 Z920 82),(R u82 Z920 82)⟩,Z1974,(R Z2996 u114 114),Z5591⟩,⟨⟨(R u96 Z1235 96),(R (R Z7473 u13 13) u77 77),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2153,Z3250,Z6732⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z6916,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1575 32),(R (R Z7835 u52 52) u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R Z2344 u77 77),Z3663⟩,⟨⟨(R Z510 u66 66),Z7155,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1867 u116 116),Z2750,Z4168⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z7362,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z2014,(R Z3050 u115 115),Z5635⟩,⟨⟨(R u25 Z1317 25),(R (R Z7612 u52 52) u116 116),(R u25 Z1317 25),(R u25 Z1317 25)⟩,Z2182,Z3328,Z6762⟩⟩,⟨⟨⟨Z289,(R (R Z6995 u52 52) u116 116),Z289,Z289⟩,(R u96 Z1645 96),(R u112 Z2378 112),Z3716⟩,⟨⟨(R Z563 u67 67),(R (R Z7195 u13 13) u77 77),(R Z563 u67 67),(R Z563 u67 67)⟩,Z1919,(R u119 Z2828 119),Z4672⟩,⟨⟨(R u21 Z1104 21),(R (R Z7413 u13 13) u77 77),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u48 Z2048 48),(R (R Z3130 u53 53) u57 57),Z5733⟩,⟨⟨Z1395,Z7751,Z1395,Z1395⟩,Z2217,Z3397,(R (R Z6791 u13 13) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 Z1457 96),Z7781,(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2242,Z3524⟩,⟨⟨(R Z348 u67 67),Z7034,(R Z348 u67 67),(R Z348 u67 67)⟩,(R (R Z1763 u66 66) u114 114),(R u112 Z2433 112),Z3842⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z7266 u52 52) u116 116),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,Z1958,(R Z2942 u89 89),Z5163⟩,⟨⟨(R u119 Z1192 119),(R (R Z7459 u13 13) u77 77),(R u119 Z1192 119),(R u119 Z1192 119)⟩,Z2125,Z3190,Z6715⟩⟩,⟨⟨⟨Z165,Z6891,Z165,Z165⟩,⟨(R u96 Z1547 96),(R (R Z7806 u52 52) u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2295,Z3617⟩,⟨⟨Z459,(R (R Z7081 u13 13) u77 77),Z459,Z459⟩,Z1820,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z3870⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R Z7304 u13 13) u77 77),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,Z1978,(R u51 Z3007 51),Z5605⟩,⟨⟨(R u96 Z1242 96),(R (R (R (R Z7478 u13 13) u52 52) u77 77) u116 116),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2165,(R u119 Z3254 119),Z6740⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6925,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1602 96),(R (R Z7842 u52 52) u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2349 48),Z3670⟩,⟨⟨(R Z536 u9 9),(R (R Z7161 u52 52) u116 116),(R Z536 u9 9),(R Z536 u9 9)⟩,Z1871,(R (R Z2759 u50 50) u53 53),Z4232⟩,⟨⟨(R u82 Z1016 82),Z7369,(R u82 Z1016 82),(R u82 Z1016 82)⟩,Z2018,(R (R Z3077 u52 52) u64 64),Z5645⟩,⟨⟨(R u82 Z1351 82),(R (R Z7621 u52 52) u116 116),(R u82 Z1351 82),(R u82 Z1351 82)⟩,Z2186,Z3339,Z6772⟩⟩,⟨⟨⟨(R Z296 u66 66),Z7002,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u112 Z2388 112),Z3757⟩,⟨⟨(R Z590 u16 16),(R (R Z7200 u13 13) u77 77),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1924,(R u119 (R Z2835 u115 115) 119),Z4801⟩,⟨⟨(R u82 Z1134 82),(R (R (R (R Z7417 u13 13) u52 52) u77 77) u116 116),(R u82 Z1134 82),(R u82 Z1134 82)⟩,(R u112 Z2064 112),Z3143,Z5744⟩,⟨⟨(R Z1407 u89 89),(R (R Z7756 u52 52) u116 116),(R Z1407 u89 89),(R Z1407 u89 89)⟩,Z2224,Z3424,(R (R Z6812 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6845,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1425 32),Z7766,(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2230,Z3455⟩,⟨⟨Z308,Z7009,Z308,Z308⟩,Z1712,(R u48 Z2405 48),Z3763⟩,⟨⟨(R Z616 u80 80),(R (R Z7251 u52 52) u116 116),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1931,(R (R (R Z2865 u52 52) u55 55) u64 64),Z4902⟩,⟨⟨(R Z1145 u85 85),(R (R Z7445 u13 13) u77 77),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u112 Z2074 112),Z3153,Z5793⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6867,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u25 (R u21 Z1484 21) 25),Z7789,(R u25 (R u21 Z1484 21) 25),(R u25 (R u21 Z1484 21) 25)⟩,(R u48 Z2261 48),Z3543⟩,⟨⟨Z365,(R (R Z7062 u52 52) u116 116),Z365,Z365⟩,(R u51 Z1782 51),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3855⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z7280 u52 52) u116 116),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,Z1967,Z2965,Z5244⟩,⟨⟨(R u32 Z1203 32),(R (R Z7465 u13 13) u77 77),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2135,(R Z3207 u128 128),Z6724⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z6902 u13 13) u77 77),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1559 96),(R (R Z7821 u52 52) u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R Z2319 u13 13),Z3637⟩,⟨⟨Z492,Z7134,Z492,Z492⟩,Z1846,(R u113 Z2712 113),Z3877⟩,⟨⟨Z953,Z7330,Z953,Z953⟩,(R Z2002 u55 55),Z3031,Z5622⟩,⟨⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z7589,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,Z2171,Z3318,Z6748⟩⟩,⟨⟨⟨Z266,(R (R Z6941 u13 13) u77 77),Z266,Z266⟩,(R u96 Z1607 96),(R u48 Z2361 48),Z3699⟩,⟨⟨Z548,Z7178,Z548,Z548⟩,(R (R Z1897 u33 33) u53 53),(R Z2782 u114 114),Z4488⟩,⟨⟨(R u82 Z1029 82),(R (R Z7377 u52 52) u116 116),(R u82 Z1029 82),(R u82 Z1029 82)⟩,(R u119 Z2023 119),(R Z3101 u128 128),Z5685⟩,⟨⟨(R u25 Z1371 25),Z7741,(R u25 Z1371 25),(R u25 Z1371 25)⟩,Z2193,Z3375,(R (R Z6783 u13 13) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6849,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1444 96),(R (R Z7770 u52 52) u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2235,Z3465⟩,⟨⟨Z323,Z7019,Z323,Z323⟩,(R (R Z1735 u33 33) u50 50),(R u48 Z2411 48),Z3816⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z7257,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,Z1950,(R (R Z2892 u116 116) u128 128),Z5058⟩,⟨⟨(R u21 Z1159 21),(R (R Z7450 u13 13) u77 77),(R u21 Z1159 21),(R u21 Z1159 21)⟩,(R (R Z2105 u9 9) u33 33),Z3158,Z5821⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6872 u52 52) u116 116),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1519,Z7796,Z1519,Z1519⟩,(R u112 Z2275 112),Z3560⟩,⟨⟨(R Z403 u80 80),(R (R Z7073 u13 13) u77 77),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1796,(R u112 Z2477 112),Z3860⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z7291,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z1971,Z2991,Z5455⟩,⟨⟨(R u32 Z1221 32),(R (R Z7469 u13 13) u77 77),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2144,(R Z3234 u64 64),Z6729⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z6911 u52 52) u116 116),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1572,Z7830,Z1572,Z1572⟩,Z2335,Z3651⟩,⟨⟨(R Z506 u66 66),(R (R Z7146 u52 52) u116 116),(R Z506 u66 66),(R Z506 u66 66)⟩,Z1857,(R u113 Z2724 113),Z3885⟩,⟨⟨(R Z957 u17 17),(R (R Z7356 u52 52) u116 116),(R Z957 u17 17),(R Z957 u17 17)⟩,(R u119 Z2009 119),Z3044,Z5629⟩,⟨⟨(R u25 Z1310 25),(R (R Z7606 u52 52) u116 116),(R u25 Z1310 25),(R u25 Z1310 25)⟩,Z2178,Z3325,(R (R Z6758 u52 52) u116 116)⟩⟩,⟨⟨⟨Z281,Z6964,Z281,Z281⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R u112 Z2375 112),Z3706⟩,⟨⟨(R Z559 u67 67),(R (R Z7192 u13 13) u77 77),(R Z559 u67 67),(R Z559 u67 67)⟩,Z1906,(R u119 Z2822 119),Z4600⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R Z7386 u52 52) u116 116),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,(R u48 Z2038 48),Z3109,Z5715⟩,⟨⟨(R u25 Z1376 25),Z7747,(R u25 Z1376 25),(R u25 Z1376 25)⟩,Z2205,Z3384,(R (R (R (R Z6787 u13 13) u52 52) u77 77) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6855,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1451 96),Z7775,(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2239,Z3519⟩,⟨⟨Z342,(R (R Z7026 u52 52) u116 116),Z342,Z342⟩,(R Z1759 u114 114),(R u112 Z2430 112),Z3829⟩,⟨⟨Z716,Z7262,Z716,Z716⟩,Z1955,(R u113 Z2930 113),Z5091⟩,⟨⟨(R u119 Z1181 119),(R (R Z7454 u13 13) u77 77),(R u119 Z1181 119),(R u119 Z1181 119)⟩,Z2110,(R Z3181 u64 64),Z5870⟩⟩,⟨⟨⟨Z162,Z6881,Z162,Z162⟩,⟨(R u32 Z1534 32),Z7802,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2285 112),Z3614⟩,⟨⟨(R u65 Z441 65),(R (R Z7077 u13 13) u77 77),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1817 u67 67) u115 115),(R u113 Z2515 113),Z3866⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R (R Z7300 u13 13) u77 77),(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,Z1975,(R Z2997 u114 114),Z5595⟩,⟨⟨(R u96 Z1236 96),(R (R (R (R Z7474 u13 13) u52 52) u77 77) u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2156,(R u119 Z3251 119),(R (R Z6733 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z6917 u13 13) u77 77),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1599 96),(R (R Z7836 u52 52) u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2345 u77 77),Z3665⟩,⟨⟨(R Z511 u66 66),Z7156,(R Z511 u66 66),(R Z511 u66 66)⟩,(R Z1868 u116 116),Z2754,Z4216⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z7364 u52 52) u116 116),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R u119 Z2015 119),(R Z3051 u115 115),Z5636⟩,⟨⟨(R u82 Z1347 82),Z7613,(R u82 Z1347 82),(R u82 Z1347 82)⟩,Z2183,Z3333,(R (R Z6764 u13 13) u77 77)⟩⟩,⟨⟨⟨Z293,Z6999,Z293,Z293⟩,(R u96 Z1648 96),(R u112 Z2385 112),Z3722⟩,⟨⟨(R Z564 u67 67),(R (R (R (R Z7196 u13 13) u52 52) u77 77) u116 116),(R Z564 u67 67),(R Z564 u67 67)⟩,Z1920,(R u119 Z2829 119),Z4692⟩,⟨⟨(R u21 Z1105 21),(R (R Z7414 u13 13) u77 77),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u48 Z2050 48),(R (R Z3131 u53 53) u57 57),Z5735⟩,⟨⟨Z1403,Z7752,Z1403,Z1403⟩,Z2218,Z3412,(R (R Z6792 u13 13) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z6861,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1458 96),(R (R Z7782 u52 52) u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2243 48),Z3525⟩,⟨⟨(R Z349 u67 67),Z7035,(R Z349 u67 67),(R Z349 u67 67)⟩,Z1765,(R u112 Z2434 112),Z3848⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z7270,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,Z1959,Z2946,Z5169⟩,⟨⟨(R u119 Z1193 119),(R (R Z7460 u13 13) u77 77),(R u119 Z1193 119),(R u119 Z1193 119)⟩,Z2130,Z3191,(R (R Z6716 u13 13) u77 77)⟩⟩,⟨⟨⟨Z184,Z6893,Z184,Z184⟩,⟨(R u96 Z1548 96),(R (R Z7807 u52 52) u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2300,Z3619⟩,⟨⟨Z471,Z7097,Z471,Z471⟩,Z1822,(R u51 (R u49 Z2589 49) 51),Z3872⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R Z7305 u13 13) u77 77),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,Z1981,(R u51 Z3008 51),Z5606⟩,⟨⟨(R u96 Z1244 96),(R (R Z7480 u13 13) u77 77),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2166,(R u119 Z3255 119),Z6741⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6926 u52 52) u116 116),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1603 96),Z7846,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2350 48),Z3677⟩,⟨⟨(R Z538 u9 9),(R (R Z7162 u52 52) u116 116),(R Z538 u9 9),(R Z538 u9 9)⟩,Z1873,Z2774,Z4248⟩,⟨⟨(R u82 Z1017 82),Z7370,(R u82 Z1017 82),(R u82 Z1017 82)⟩,(R u119 Z2019 119),(R (R Z3078 u52 52) u64 64),Z5647⟩,⟨⟨(R u82 Z1353 82),(R (R Z7622 u52 52) u116 116),(R u82 Z1353 82),(R u82 Z1353 82)⟩,Z2187,Z3351,(R (R Z6773 u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z7003 u52 52) u116 116),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u113 (R u65 Z1695 65) 113),(R u112 Z2389 112),Z3758⟩,⟨⟨Z593,(R (R Z7201 u13 13) u77 77),Z593,Z593⟩,Z1925,(R u119 (R Z2836 u115 115) 119),Z4802⟩,⟨⟨Z1137,(R (R Z7418 u13 13) u77 77),Z1137,Z1137⟩,(R u112 Z2067 112),Z3144,Z5745⟩,⟨⟨(R Z1408 u89 89),(R (R Z7757 u52 52) u116 116),(R Z1408 u89 89),(R Z1408 u89 89)⟩,Z2226,Z3427,Z6839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z6846,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1426 32),Z7767,(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2231,Z3456⟩,⟨⟨Z310,(R (R Z7010 u52 52) u116 116),Z310,Z310⟩,Z1723,(R u48 Z2406 48),Z3764⟩,⟨⟨(R Z617 u80 80),Z7252,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1932,(R u119 Z2869 119),Z4983⟩,⟨⟨Z1148,(R (R Z7446 u13 13) u77 77),Z1148,Z1148⟩,(R u112 Z2076 112),Z3155,Z5799⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6868,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z7790,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,(R u112 Z2269 112),Z3553⟩,⟨⟨(R Z378 u16 16),Z7067,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u51 Z1784 51),(R u112 Z2472 112),Z3856⟩,⟨⟨(R Z749 u16 16),(R (R Z7281 u52 52) u116 116),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1968,(R (R Z2967 u50 50) u57 57),Z5245⟩,⟨⟨(R u32 Z1206 32),(R (R Z7466 u13 13) u77 77),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2136,(R Z3208 u128 128),(R (R Z6725 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z6907,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1560 96),(R (R Z7822 u52 52) u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2326,Z3639⟩,⟨⟨Z497,(R (R Z7139 u52 52) u116 116),Z497,Z497⟩,Z1848,(R u113 Z2713 113),Z3878⟩,⟨⟨(R u51 Z954 51),Z7331,(R u51 Z954 51),(R u51 Z954 51)⟩,Z2004,Z3032,Z5625⟩,⟨⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z7590,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,Z2172,Z3319,Z6754⟩⟩,⟨⟨⟨Z269,(R (R Z6943 u13 13) u77 77),Z269,Z269⟩,(R u96 Z1608 96),(R u48 Z2362 48),Z3701⟩,⟨⟨Z550,Z7181,Z550,Z550⟩,Z1899,(R Z2783 u114 114),Z4568⟩,⟨⟨(R Z1040 u116 116),Z7380,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z2025,(R (R Z3103 u116 116) u128 128),Z5690⟩,⟨⟨(R u25 Z1373 25),(R (R Z7742 u52 52) u116 116),(R u25 Z1373 25),(R u25 Z1373 25)⟩,Z2201,Z3378,(R (R Z6784 u13 13) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R Z6850 u52 52) u116 116),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R u96 Z1445 96),Z7771,(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2236,Z3467⟩,⟨⟨Z326,Z7021,Z326,Z326⟩,(R (R Z1736 u33 33) u50 50),Z2427,Z3817⟩,⟨⟨(R Z697 u16 16),Z7258,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1951,(R u113 Z2921 113),Z5070⟩,⟨⟨(R u21 Z1160 21),(R (R Z7451 u13 13) u77 77),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3163,Z5832⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6873 u52 52) u116 116),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1522 32),(R (R Z7797 u52 52) u116 116),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2279 112),Z3561⟩,⟨⟨(R Z404 u80 80),(R (R Z7074 u13 13) u77 77),(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1812 u115 115),(R u112 Z2478 112),Z3861⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z7294 u13 13) u77 77),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z1972,(R Z2993 u114 114),Z5479⟩,⟨⟨(R u96 Z1229 96),(R (R Z7471 u13 13) u77 77),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2145,(R (R Z3236 u55 55) u64 64),Z6730⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z6914,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1573 32),Z7831,(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2338,Z3652⟩,⟨⟨(R Z507 u66 66),Z7149,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1859,Z2734,Z3886⟩,⟨⟨Z967,Z7359,Z967,Z967⟩,Z2010,(R Z3046 u115 115),Z5630⟩,⟨⟨(R u25 Z1311 25),Z7607,(R u25 Z1311 25),(R u25 Z1311 25)⟩,Z2179,Z3326,Z6759⟩⟩,⟨⟨⟨Z282,(R (R Z6965 u52 52) u116 116),Z282,Z282⟩,(R u96 Z1643 96),(R u112 Z2376 112),Z3708⟩,⟨⟨(R Z560 u67 67),(R (R Z7193 u13 13) u77 77),(R Z560 u67 67),(R Z560 u67 67)⟩,Z1911,(R u119 Z2823 119),Z4620⟩,⟨⟨Z1095,(R (R Z7387 u52 52) u116 116),Z1095,Z1095⟩,(R u48 Z2041 48),Z3115,Z5729⟩,⟨⟨Z1385,(R (R Z7748 u52 52) u116 116),Z1385,Z1385⟩,Z2210,Z3385,(R (R Z6788 u13 13) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6856,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1452 96),(R (R Z7776 u52 52) u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2240,Z3521⟩,⟨⟨Z346,Z7028,Z346,Z346⟩,(R (R Z1761 u66 66) u114 114),(R u112 Z2431 112),Z3830⟩,⟨⟨Z717,Z7263,Z717,Z717⟩,Z1956,(R u113 Z2933 113),Z5100⟩,⟨⟨(R u119 Z1184 119),(R (R (R (R Z7455 u13 13) u52 52) u77 77) u116 116),(R u119 Z1184 119),(R u119 Z1184 119)⟩,Z2115,(R Z3182 u64 64),Z6713⟩⟩,⟨⟨⟨Z163,Z6883,Z163,Z163⟩,⟨(R u32 Z1535 32),(R (R Z7803 u52 52) u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2286 112),Z3615⟩,⟨⟨(R u65 Z447 65),(R (R Z7079 u13 13) u77 77),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1818,(R u113 Z2516 113),Z3868⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R (R (R Z7301 u13 13) u52 52) u77 77) u116 116),(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,Z1976,(R Z2998 u114 114),Z5596⟩,⟨⟨(R u96 Z1238 96),(R (R (R (R Z7476 u13 13) u52 52) u77 77) u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2162,(R u119 Z3252 119),Z6738⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z6919,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1600 96),(R (R Z7840 u52 52) u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z2346 u77 77),Z3666⟩,⟨⟨Z512,(R (R Z7158 u52 52) u116 116),Z512,Z512⟩,(R Z1869 u116 116),(R (R Z2756 u50 50) u53 53),Z4220⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z7365,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z2016,Z3055,Z5640⟩,⟨⟨(R u82 Z1348 82),(R (R Z7618 u52 52) u116 116),(R u82 Z1348 82),(R u82 Z1348 82)⟩,Z2184,Z3335,Z6770⟩⟩,⟨⟨⟨(R Z294 u66 66),Z7000,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u96 Z1649 96),(R u112 Z2386 112),Z3733⟩,⟨⟨Z565,(R (R Z7197 u13 13) u77 77),Z565,Z565⟩,Z1922,(R u119 Z2833 119),Z4732⟩,⟨⟨(R Z1121 u18 18),(R (R Z7415 u13 13) u77 77),(R Z1121 u18 18),(R Z1121 u18 18)⟩,(R u112 Z2058 112),Z3132,Z5736⟩,⟨⟨Z1404,Z7753,Z1404,Z1404⟩,Z2219,Z3417,Z6808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R (R Z6863 u52 52) u116 116),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1466,(R (R Z7784 u52 52) u116 116),Z1466,Z1466⟩,(R u48 Z2247 48),Z3528⟩,⟨⟨(R Z351 u67 67),(R (R Z7047 u52 52) u116 116),(R Z351 u67 67),(R Z351 u67 67)⟩,Z1772,(R u112 Z2435 112),Z3849⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z7272 u52 52) u116 116),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,Z1960,Z2958,Z5176⟩,⟨⟨(R u119 Z1194 119),(R (R Z7461 u13 13) u77 77),(R u119 Z1194 119),(R u119 Z1194 119)⟩,Z2131,Z3194,Z6721⟩⟩,⟨⟨⟨Z186,Z6894,Z186,Z186⟩,⟨(R u96 Z1556 96),Z7817,(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2306,Z3620⟩,⟨⟨Z472,Z7100,Z472,Z472⟩,Z1833,(R u51 (R u49 Z2590 49) 51),Z3874⟩,⟨⟨Z936,(R (R Z7306 u13 13) u77 77),Z936,Z936⟩,Z1990,(R u51 Z3017 51),Z5610⟩,⟨⟨(R u96 Z1245 96),(R (R Z7482 u13 13) u77 77),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2167,Z3256,(R (R Z6742 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),(R (R Z6933 u13 13) u77 77),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,(R u96 Z1604 96),(R u48 Z2351 48),Z3680⟩,⟨⟨Z541,Z7164,Z541,Z541⟩,(R (R Z1892 u33 33) u53 53),Z2776,Z4288⟩,⟨⟨(R u82 Z1018 82),(R (R Z7371 u52 52) u116 116),(R u82 Z1018 82),(R u82 Z1018 82)⟩,(R u119 Z2020 119),Z3082,Z5648⟩,⟨⟨(R Z1356 u89 89),(R (R Z7735 u52 52) u116 116),(R Z1356 u89 89),(R Z1356 u89 89)⟩,Z2188,Z3352,Z6774⟩⟩,⟨⟨⟨(R Z299 u66 66),Z7004,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u113 (R u65 Z1701 65) 113),(R u112 Z2390 112),Z3759⟩,⟨⟨(R Z612 u80 80),(R (R Z7221 u52 52) u116 116),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1927,(R u119 (R Z2838 u115 115) 119),Z4810⟩,⟨⟨(R u82 Z1138 82),(R (R Z7420 u13 13) u77 77),(R u82 Z1138 82),(R u82 Z1138 82)⟩,(R u112 Z2070 112),Z3145,Z5750⟩,⟨⟨(R Z1409 u89 89),(R (R Z7758 u52 52) u116 116),(R Z1409 u89 89),(R Z1409 u89 89)⟩,Z2227,Z3434,Z6840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z6847,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1432 32),Z7768,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2232,Z3458⟩,⟨⟨Z320,Z7013,Z320,Z320⟩,Z1730,(R u48 Z2408 48),Z3810⟩,⟨⟨Z671,Z7255,Z671,Z671⟩,Z1934,(R u119 Z2870 119),Z5022⟩,⟨⟨(R u21 Z1149 21),(R (R (R (R Z7447 u13 13) u52 52) u77 77) u116 116),(R u21 Z1149 21),(R u21 Z1149 21)⟩,Z2083,Z3156,Z5800⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6869 u52 52) u116 116),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z7794,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,(R u112 Z2273 112),Z3557⟩,⟨⟨Z380,(R (R Z7069 u13 13) u77 77),Z380,Z380⟩,(R u51 Z1785 51),(R u112 Z2473 112),Z3857⟩,⟨⟨Z768,(R (R Z7282 u52 52) u116 116),Z768,Z768⟩,Z1969,(R (R Z2970 u50 50) u57 57),Z5266⟩,⟨⟨(R u32 Z1209 32),(R (R Z7467 u13 13) u77 77),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2139,Z3211,Z6726⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z6908,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1561 96),Z7824,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2329,Z3641⟩,⟨⟨Z501,Z7144,Z501,Z501⟩,Z1851,(R u119 (R u113 Z2718 113) 119),Z3881⟩,⟨⟨(R u51 Z955 51),Z7354,(R u51 Z955 51),(R u51 Z955 51)⟩,(R u119 Z2006 119),Z3037,Z5627⟩,⟨⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R Z7591 u52 52) u116 116),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,Z2176,Z3321,Z6755⟩⟩,⟨⟨⟨Z270,(R (R Z6944 u13 13) u77 77),Z270,Z270⟩,Z1624,(R u48 Z2363 48),Z3703⟩,⟨⟨Z554,Z7185,Z554,Z554⟩,Z1901,(R Z2785 u114 114),Z4588⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R Z7383 u52 52) u116 116),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,(R u48 Z2032 48),(R (R Z3104 u116 116) u128 128),Z5691⟩,⟨⟨(R u25 Z1374 25),Z7745,(R u25 Z1374 25),(R u25 Z1374 25)⟩,Z2202,Z3380,(R (R Z6785 u13 13) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6851,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1446 96),Z7773,(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2237,Z3505⟩,⟨⟨Z329,(R (R Z7024 u52 52) u116 116),Z329,Z329⟩,(R (R Z1737 u33 33) u50 50),(R u112 Z2428 112),Z3823⟩,⟨⟨Z714,(R (R Z7259 u52 52) u116 116),Z714,Z714⟩,Z1953,(R u113 Z2924 113),Z5073⟩,⟨⟨(R Z1173 u55 55),(R (R Z7452 u13 13) u77 77),(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3176,Z5833⟩⟩,⟨⟨⟨Z141,Z6875,Z141,Z141⟩,⟨(R u32 Z1523 32),Z7800,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2280 112),Z3579⟩,⟨⟨(R Z405 u80 80),(R (R Z7075 u13 13) u77 77),(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1814 u67 67) u115 115),(R u112 Z2481 112),Z3863⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z7297 u13 13) u77 77),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z1973,(R Z2994 u114 114),Z5537⟩,⟨⟨(R u96 Z1232 96),(R (R Z7472 u13 13) u77 77),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2146,(R u119 Z3248 119),Z6731⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6915,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1574 32),(R (R Z7834 u52 52) u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R Z2343 u77 77),Z3661⟩,⟨⟨(R Z509 u66 66),(R (R Z7152 u52 52) u116 116),(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1865 u116 116),Z2748,Z4100⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z7361,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R u119 Z2013 119),(R Z3047 u115 115),Z5633⟩,⟨⟨(R u25 Z1313 25),Z7610,(R u25 Z1313 25),(R u25 Z1313 25)⟩,Z2180,Z3327,Z6761⟩⟩,⟨⟨⟨Z283,Z6968,Z283,Z283⟩,(R u96 Z1644 96),(R u112 Z2377 112),Z3710⟩,⟨⟨(R Z562 u67 67),(R (R Z7194 u13 13) u77 77),(R Z562 u67 67),(R Z562 u67 67)⟩,Z1918,(R u119 Z2827 119),Z4652⟩,⟨⟨(R u21 Z1099 21),Z7391,(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u48 Z2044 48),(R (R Z3127 u53 53) u57 57),Z5730⟩,⟨⟨Z1394,Z7749,Z1394,Z1394⟩,Z2214,Z3395,(R (R Z6790 u13 13) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z6857 u52 52) u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1456 96),Z7779,(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2241,Z3522⟩,⟨⟨(R Z347 u67 67),Z7029,(R Z347 u67 67),(R Z347 u67 67)⟩,(R (R Z1762 u66 66) u114 114),(R u112 Z2432 112),Z3831⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z7264,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,Z1957,(R u113 Z2936 113),Z5158⟩,⟨⟨Z1191,(R (R Z7458 u13 13) u77 77),Z1191,Z1191⟩,Z2121,Z3189,Z6714⟩⟩,⟨⟨⟨Z164,(R (R Z6886 u13 13) u77 77),Z164,Z164⟩,⟨(R u96 Z1546 96),(R (R Z7805 u52 52) u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2287 112),Z3616⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R (R Z7080 u13 13) u77 77),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,Z1819,(R u113 Z2518 113),Z3869⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R Z7302 u13 13) u77 77),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,Z1977,Z2999,Z5601⟩,⟨⟨(R u96 Z1241 96),(R (R (R (R Z7477 u13 13) u52 52) u77 77) u116 116),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2164,Z3253,Z6739⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6923,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1601 96),(R (R Z7841 u52 52) u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z2347 u77 77),Z3668⟩,⟨⟨(R Z533 u9 9),(R (R Z7160 u52 52) u116 116),(R Z533 u9 9),(R Z533 u9 9)⟩,(R Z1870 u116 116),(R (R Z2757 u50 50) u53 53),Z4228⟩,⟨⟨Z989,Z7368,Z989,Z989⟩,(R u119 Z2017 119),Z3056,Z5644⟩,⟨⟨(R u82 Z1350 82),(R (R Z7620 u52 52) u116 116),(R u82 Z1350 82),(R u82 Z1350 82)⟩,Z2185,Z3337,Z6771⟩⟩,⟨⟨⟨(R Z295 u66 66),Z7001,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u96 Z1652 96),(R u112 Z2387 112),Z3756⟩,⟨⟨Z567,(R (R Z7199 u13 13) u77 77),Z567,Z567⟩,Z1923,(R u119 (R Z2834 u115 115) 119),Z4769⟩,⟨⟨(R u82 Z1133 82),(R (R Z7416 u13 13) u77 77),(R u82 Z1133 82),(R u82 Z1133 82)⟩,(R u112 Z2061 112),Z3134,Z5738⟩,⟨⟨Z1406,(R (R Z7754 u52 52) u116 116),Z1406,Z1406⟩,Z2223,Z3420,Z6811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z6864,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u25 (R u21 Z1471 21) 25),(R (R Z7785 u52 52) u116 116),(R u25 (R u21 Z1471 21) 25),(R u25 (R u21 Z1471 21) 25)⟩,(R u48 Z2253 48),Z3533⟩,⟨⟨(R Z352 u67 67),(R (R Z7053 u13 13) u77 77),(R Z352 u67 67),(R Z352 u67 67)⟩,(R u51 Z1773 51),(R u112 Z2436 112),Z3852⟩,⟨⟨(R Z723 u80 80),Z7273,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1962,Z2959,Z5239⟩,⟨⟨(R Z1195 u85 85),(R (R (R (R Z7462 u13 13) u52 52) u77 77) u116 116),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2133,(R Z3205 u128 128),Z6722⟩⟩,⟨⟨⟨Z187,(R (R Z6895 u52 52) u116 116),Z187,Z187⟩,⟨(R u96 Z1557 96),(R (R Z7818 u52 52) u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2307,Z3632⟩,⟨⟨(R Z483 u9 9),(R (R Z7101 u52 52) u116 116),(R Z483 u9 9),(R Z483 u9 9)⟩,(R Z1839 u52 52),(R u51 (R u49 Z2591 49) 51),Z3875⟩,⟨⟨Z941,(R (R Z7326 u52 52) u116 116),Z941,Z941⟩,Z1992,(R u51 Z3019 51),Z5614⟩,⟨⟨(R u96 Z1247 96),(R (R Z7486 u13 13) u77 77),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2169,(R Z3260 u128 128),Z6743⟩⟩,⟨⟨⟨Z247,(R (R Z6936 u13 13) u77 77),Z247,Z247⟩,(R u96 Z1605 96),(R u48 Z2359 48),Z3684⟩,⟨⟨Z542,Z7170,Z542,Z542⟩,(R (R Z1894 u33 33) u53 53),Z2780,Z4336⟩,⟨⟨Z1021,Z7374,Z1021,Z1021⟩,Z2021,(R (R Z3099 u116 116) u128 128),Z5650⟩,⟨⟨Z1360,Z7736,Z1360,Z1360⟩,Z2189,Z3372,Z6776⟩⟩,⟨⟨⟨Z300,Z7006,Z300,Z300⟩,(R u113 (R u65 Z1704 65) 113),(R u48 Z2402 48),Z3760⟩,⟨⟨(R Z613 u80 80),Z7249,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1929,(R u119 (R Z2839 u115 115) 119),Z4811⟩,⟨⟨(R u82 Z1139 82),(R (R Z7421 u13 13) u77 77),(R u82 Z1139 82),(R u82 Z1139 82)⟩,(R u112 Z2071 112),Z3147,Z5771⟩,⟨⟨(R u32 Z1418 32),Z7760,(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2228,Z3451,Z6841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18972 ok18972)
