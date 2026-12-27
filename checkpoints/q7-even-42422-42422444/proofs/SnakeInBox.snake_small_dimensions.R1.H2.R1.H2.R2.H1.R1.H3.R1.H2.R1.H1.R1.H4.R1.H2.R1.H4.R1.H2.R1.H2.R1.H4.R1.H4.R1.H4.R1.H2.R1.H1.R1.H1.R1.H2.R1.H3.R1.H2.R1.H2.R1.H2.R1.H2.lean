import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s42009 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408193) (lf 90117) (lf 90117)) (node (lf 30239724216359) (lf 9372080983420424912926) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 725164211797442572) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 761945) (lf 8559982881516640485388) (lf 761945) (lf 761945))) (node (node (lf 7379454317793767399558) (lf 981897981551394894) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879686309) (lf 9371765740242601426990) (lf 11879686309) (lf 11879686309)) (node (lf 12249052440094493409292) (lf 137449758998550) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 8855486620552901755048) (lf 9002758783581515202574) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7674638256168252850316) (lf 7379517368183718068248) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802102669479) (lf 9150548930943806783542) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327672045651) (lf 1157560357318737988) (lf 64327672045651) (lf 64327672045651)) (node (lf 65978684325942) (lf 1108019656671526934) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 120409073885339) (lf 8043708243428550230044) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341815) (lf 9371927887421373104206) (lf 4228341815) (lf 4228341815)) (node (lf 16711884953) (lf 9002704737087451774984) (lf 16711884953) (lf 16711884953)) (node (lf 14020102025499227619388) (lf 7305793449980110340134) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 9592613182895642705925) (lf 3539287) (lf 9592613182895642705925) (lf 9592613182895642705925)) (node (lf 1035927981531652230) (lf 9150404808059149271080) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127007486173319) (lf 1098966829160628236) (lf 127007486173319) (lf 127007486173319)) (node (lf 1777873) (lf 9002758782482003574796) (lf 1777873) (lf 1777873))) (node (node (lf 42334217805837) (lf 7895918111459421437968) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105872015) (lf 9150548926545760272430) (lf 105015105872015) (lf 105015105872015)) (node (lf 647183) (lf 1098962979258638362) (lf 647183) (lf 647183)) (node (lf 138553767592108) (lf 9076743918260092289038) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 14295441541) (lf 9372062965723380514840) (lf 14295441541) (lf 14295441541)) (node (lf 8120639513) (lf 7822338323837052616762) (lf 8120639513) (lf 8120639513)) (node (lf 16443449557) (lf 1126015366369067090) (lf 16443449557) (lf 16443449557)) (node (lf 9372063017957968363734) (lf 9076545766473557393434) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10537361549) (lf 6862945487022662680606) (lf 10537361549) (lf 10537361549)) (node (lf 12819226783) (lf 9372081014206750490710) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356763) (lf 9076545756577952743432) (lf 138003676356763) (lf 138003676356763)) (node (lf 1153061708849987774) (lf 9076843010646034153510) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 9371873823335123632168) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614661) (lf 882783600947789838) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 9224479999337111142412) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863667727) (lf 9371846788543219826704) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879686289) (lf 9150485879449511854132) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 1157540563961659428) (lf 5436448785) (lf 5436448785)) (node (lf 16443662547) (lf 747687700647411734) (lf 16443662547) (lf 16443662547))) (node (node (lf 29688827412503) (lf 9297870667660967264284) (lf 29688827412503) (lf 29688827412503)) (node (lf 4228341787) (lf 9372026955618059157562) (lf 4228341787) (lf 4228341787)) (node (lf 65426780905495) (lf 7748263089678137262088) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554745) (lf 9224317877447106904090) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 86441664369572614550798358) (lf 7896026205547059920926) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105535) (lf 141303619682337) (lf 2105535) (lf 2105535)) (node (lf 6241755165) (lf 9224317867551502254088) (lf 6241755165) (lf 6241755165)) (node (lf 3375377) (lf 9224416979728653418564) (lf 3375377) (lf 3375377)))) (node (node (node (lf 92918464454791) (lf 878288799225069596) (lf 92918464454791) (lf 92918464454791)) (node (lf 1523884) (lf 8855419034664868462636) (lf 1523884) (lf 1523884)) (node (lf 7969930299079227113608) (lf 141298384551958) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642281) (lf 8559982882616152113166) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 927837191354310790) (lf 6198817661073102192664) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 134702591025317) (lf 9297996782744185028662) (lf 134702591025317) (lf 134702591025317)) (node (lf 5772050515) (lf 1098969579348983846) (lf 5772050515) (lf 5772050515)) (node (lf 139104933028021) (lf 945863679390810134) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 17044376608779) (lf 8043600157037493141532) (lf 17044376608779) (lf 17044376608779)) (node (lf 8389107771) (lf 9298276015816687157320) (lf 8389107771) (lf 8389107771)) (node (lf 8120901719) (lf 693629111150755848) (lf 8120901719) (lf 8120901719)) (node (lf 69277555056698) (lf 8560172045895129923620) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 1319065) (lf 7822338308443889827870) (lf 1319065) (lf 1319065)) (node (lf 46734412161093) (lf 1157533965012746248) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 9224011624975863758860) (lf 8523604055) (lf 8523604055)) (node (lf 3359007) (lf 9224471042715391262824) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 1597573) (lf 1597573)) (node (lf 3624255527) (lf 7379481348182792060968) (lf 3624255527) (lf 3624255527)) (node (lf 47284235075655) (lf 747686058225090572) (lf 47284235075655) (lf 47284235075655)) (node (lf 1056849) (lf 6125057699778824273932) (lf 1056849) (lf 1056849))) (node (node (lf 106507) (lf 5829855753602429288464) (lf 106507) (lf 106507)) (node (lf 11611185293) (lf 9150485876150976970798) (lf 11611185293) (lf 11611185293)) (node (lf 14832738501) (lf 1157515274522755098) (lf 14832738501) (lf 14832738501)) (node (lf 16980517093) (lf 7748515294555805351950) (lf 16980517093) (lf 16980517093))) (node (node (lf 1728659) (lf 8043618169236979400728) (lf 1728659) (lf 1728659)) (node (lf 135252682408119) (lf 9298140897932261146678) (lf 135252682408119) (lf 135252682408119)) (node (lf 12544200349672429731908) (lf 1044943976006484038) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905775538359) (lf 7231862351899992031258) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 981871590655615122) (lf 8043744272225569259548) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228309023) (lf 9372062995410194464846) (lf 4228309023) (lf 4228309023)) (node (lf 67626206978075) (lf 7231862342004387381256) (lf 67626206978075) (lf 67626206978075)) (node (lf 16980599029) (lf 9076680881059448520742) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 8855274917277769089064) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486430125394151096454) (lf 1157562552583929868) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1712289) (lf 7748515293456293724172) (lf 1712289) (lf 1712289))) (node (node (lf 112711552868493) (lf 9371720687753653223440) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703087) (lf 9298140893534214635566) (lf 7583703087) (lf 7583703087)) (node (lf 122609439662223) (lf 1107974029354909722) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523472943) (lf 9224416950041839468558) (lf 8523472943) (lf 8523472943))) (node (node (lf 14295670941) (lf 6420178592157042720796) (lf 14295670941) (lf 14295670941)) (node (lf 16711622839) (lf 9298086856935755857978) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 1157562558757945448) (lf 1761367) (lf 1761367)) (node (lf 9372063017957162926262) (lf 8560172040397571784730) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12684861581) (lf 8043537107742221467678) (lf 12684861581) (lf 12684861581)) (node (lf 516153) (lf 9298276025712291807322) (lf 516153) (lf 516153)) (node (lf 9224371956933029675162) (lf 8560172030501967134728) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056889) (lf 9224480013630762303526) (lf 1056889) (lf 1056889)))) (node (node (node (lf 22541129293829) (lf 3506553) (lf 22541129293829) (lf 22541129293829)) (node (lf 128105521160357) (lf 9298140890235679752232) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035271) (lf 945844441963970574) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547845) (lf 882783596853772302) (lf 16443547845) (lf 16443547845))) (node (node (lf 351306061715726346) (lf 9150512881256066826256) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 3959873589) (lf 9150512901047276126260) (lf 3959873589) (lf 3959873589)) (node (lf 14027448525) (lf 1107975679092113444) (lf 14027448525) (lf 14027448525)) (node (lf 1126035163149394130) (lf 1044925280483049494) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 1253401) (lf 8043537106642709839900) (lf 1253401) (lf 1253401)) (node (lf 11585104751533025091610) (lf 9371864833728054919240) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804250415303) (lf 9224002615577585745928) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238745) (lf 9076897047244492931098) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 122606218076303) (lf 7527109338470707314718) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105533) (lf 1157502079175065608) (lf 2105533) (lf 2105533)) (node (lf 16980353243) (lf 9076897037348888281096) (lf 16980353243) (lf 16980353243)) (node (lf 3490065) (lf 9002956972751445442630) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110512261111943) (lf 981891931754414110) (lf 110512261111943) (lf 110512261111943)) (node (lf 1351112876781576204) (lf 9298276000423524368428) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 5302231051) (lf 141300398063638) (lf 5302231051) (lf 5302231051)) (node (lf 61579698176040) (lf 6125057700878335901710) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 44531361882121) (lf 7379409281792660979736) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443154597) (lf 9150485880549023481910) (lf 16443154597) (lf 16443154597)) (node (lf 133605092925651) (lf 1157562554328760358) (lf 133605092925651) (lf 133605092925651)) (node (lf 9298276040563618513076) (lf 1126007667169984534) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 50031738724379) (lf 7600896313666168111132) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094009373) (lf 8043735291414593568844) (lf 4094009373) (lf 4094009373)) (node (lf 5973385241) (lf 891787497707847688) (lf 5973385241) (lf 5973385241)) (node (lf 139105067229371) (lf 8560181053094384680996) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 29139809902597) (lf 8855364983772758523934) (lf 29139809902597) (lf 29139809902597)) (node (lf 46184589230149) (lf 1157552656710696968) (lf 46184589230149) (lf 46184589230149)) (node (lf 14967070935) (lf 882782497342144524) (lf 14967070935) (lf 14967070935)) (lf 3457321)))) (node (node (node (node (lf 106662426886276) (lf 3457353) (lf 106662426886276) (lf 106662426886276)) (node (lf 127005875314855) (lf 9371729708147047514152) (lf 127005875314855) (lf 127005875314855)) (node (lf 5772001351) (lf 891801246301208588) (lf 5772001351) (lf 5772001351)) (node (lf 1827033) (lf 8560027917512914272268) (lf 1827033) (lf 1827033))) (node (node (lf 1155085) (lf 6715317483540607893520) (lf 1155085) (lf 1155085)) (node (lf 3154436111) (lf 8043708253324154880046) (lf 3154436111) (lf 3154436111)) (node (lf 990906280989720716) (lf 1157532866709061658) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16980418765) (lf 9224254820455253835790) (lf 16980418765) (lf 16980418765))) (node (node (lf 14295441555) (lf 7896134288639582126104) (lf 14295441555) (lf 14295441555)) (node (lf 3825655849) (lf 9372026953419035902006) (lf 3825655849) (lf 3825655849)) (node (lf 14564368595) (lf 1107994370789785670) (lf 14564368595) (lf 14564368595)) (node (lf 136905775440087) (lf 9002749782979330211866) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1286173) (lf 9298140883638609985564) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 9372026969911710318676) (lf 8523341855) (lf 8523341855)) (node (lf 8255135827) (lf 9002749773083725561864) (lf 8255135827) (lf 8255135827)) (node (lf 8523833463) (lf 9002902911963730853926) (lf 8523833463) (lf 8523833463)))) (node (node (node (lf 1351813) (lf 3375473) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678565896) (lf 7600959370658021179432) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 48933166964805) (lf 1157509776159227918) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876163) (lf 9224254819355742208012) (lf 1876163) (lf 1876163))) (node (node (lf 918828891648401540) (lf 7379517363785671557136) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288670225) (lf 9372026949020989390894) (lf 3288670225) (lf 3288670225)) (node (lf 122059751022734) (lf 747687708901818404) (lf 122059751022734) (lf 122059751022734)) (node (lf 8456355886) (lf 747682203089190934) (lf 8456355886) (lf 8456355886))) (node (node (lf 954862087519273106) (lf 7379409283991684235292) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12416524441) (lf 9298122885732774887482) (lf 12416524441) (lf 12416524441)) (node (lf 65426915254343) (lf 1157562559697469558) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440393817) (lf 7748524308352129875994) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 17044242358287) (lf 7379481342685233922078) (lf 17044242358287) (lf 17044242358287)) (node (lf 499745) (lf 9372063014101892137072) (lf 499745) (lf 499745)) (node (lf 6241869909) (lf 7748524298456525225992) (lf 6241869909) (lf 6241869909)) (node (lf 2105593) (lf 9076689904751377694788) (lf 2105593) (lf 2105593)))) (node (node (node (lf 22541666230281) (lf 3416479) (lf 22541666230281) (lf 22541666230281)) (node (lf 8560118009301034123428) (lf 9298275998224501112872) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035269) (lf 1107974028549603342) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 1098956382188781582) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938927759) (lf 9372062961325334003728) (lf 96217938927759) (lf 96217938927759)) (node (lf 475190) (lf 9150666023434607001652) (lf 475190) (lf 475190)) (node (lf 14027432137) (lf 882796795087323174) (lf 14027432137) (lf 14027432137)) (node (lf 66528305913909) (lf 882796790993436694) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 84628054252200188107210760) (lf 9297933718055750565916) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325083) (lf 9371900862525073948744) (lf 12819325083) (lf 12819325083)) (node (lf 135804653068487) (lf 6124958618387998687240) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854497302006923448) (lf 7305658340891777351716) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 999903581619609742) (lf 8855274911780210950174) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1450145) (lf 725164211529007112) (lf 1450145) (lf 1450145)) (node (lf 14832803997) (lf 6051171644292049518604) (lf 14832803997) (lf 14832803997)) (node (lf 3424537) (lf 9076897071433748742214) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92919001391241) (lf 927848737702264884) (lf 92919001391241) (lf 92919001391241)) (node (lf 1450157) (lf 9371756733043346669614) (lf 1450157) (lf 1450157)) (node (lf 49483258363914) (lf 141301337702422) (lf 49483258363914) (lf 49483258363914)) (node (lf 128108608430249) (lf 8560027918612425900046) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 82209907429036952849072136) (lf 6715371531134182948888) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7986421815) (lf 8043708257722201391158) (lf 7986421815) (lf 7986421815)) (node (lf 8929206034056162730178) (lf 1157533969039278148) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298276040562678857908) (lf 1126008766681628694) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 50031738707979) (lf 9150422815860589019164) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107373) (lf 9372062994310682837068) (lf 12685107373) (lf 12685107373)) (node (lf 14564384981) (lf 1107960283042856968) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663513306) (lf 8560235096289913225252) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 28590255415300) (lf 8043744273325080887326) (lf 28590255415300) (lf 28590255415300)) (node (lf 46184589205508) (lf 1157560353292206088) (lf 46184589205508) (lf 46184589205508)) (node (lf 14967038159) (lf 1098955282677153804) (lf 14967038159) (lf 14967038159)) (lf 3457325)))) (node (node (node (node (lf 4630585349) (lf 3457357) (lf 4630585349) (lf 4630585349)) (node (lf 127005338427527) (lf 7379517376979811090472) (lf 127005338427527) (lf 127005338427527)) (node (lf 127008023060679) (lf 1044912086343491596) (lf 127008023060679) (lf 127008023060679)) (node (lf 1810649) (lf 7231871351402665394188) (lf 1810649) (lf 1810649))) (node (node (lf 24740957921293) (lf 6715326490739862650896) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524477583) (lf 9371873826633658515502) (lf 97318524477583) (lf 97318524477583)) (node (lf 6375989319) (lf 1044919782924886042) (lf 6375989319) (lf 6375989319)) (node (lf 138554573095116) (lf 9076689875064563744782) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 10537345157) (lf 8855419023669752184856) (lf 10537345157) (lf 10537345157)) (node (lf 3825639449) (lf 8855337977568157040698) (lf 3825639449) (lf 3825639449)) (node (lf 134704470319301) (lf 1157552661676752978) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310323415) (lf 7305658335394219212826) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10478164982626875817996) (lf 9298275991627431346204) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 17114325179) (lf 9371927891819419615318) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139091) (lf 7305658325498614562824) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578889919) (lf 9002956955159259398182) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824393) (lf 9371846801737359360040) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259970569) (lf 747686058359308302) (lf 57729259970569) (lf 57729259970569)) (node (lf 133056343867586) (lf 9076689873965052117004) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 25840603766799) (lf 9297996761853464100880) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702697) (lf 8855256909476329340980) (lf 11879702697) (lf 11879702697)) (node (lf 7583965263) (lf 882795695575695396) (lf 7583965263) (lf 7583965263)) (node (lf 16175145137) (lf 1044919782924828694) (lf 16175145137) (lf 16175145137))) (node (node (lf 30238650343447) (lf 7895918118056491204636) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 9298140900131284402234) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 6051162634893771505672) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950812216) (lf 9224263834251578359834) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 52228882915343) (lf 8043591150937750011934) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564861) (lf 10805583894) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 9224263824355973709832) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 9076743947946906239044) (lf 3449251) (lf 3449251)))) (node (node (node (lf 180157180308168708) (lf 3539325) (lf 180157180308168708) (lf 180157180308168708)) (node (lf 8560118009301034107016) (lf 8043618180232095678508) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595131529) (lf 141297579147286) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 6125012664882062114830) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206245908614) (lf 6862891440528599253016) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 7852236853) (lf 9372062981116543303732) (lf 7852236853) (lf 7852236853)) (node (lf 14027399313) (lf 945847192018108454) (lf 14027399313) (lf 14027399313)) (node (lf 65978550091828) (lf 1098969576328445974) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 14564139161) (lf 6862999529118679597084) (lf 14564139161) (lf 14564139161)) (node (lf 1126004373065261210) (lf 9298140907827865796680) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1108004270019068102) (lf 8559928836122088685576) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 69827377979451) (lf 9076545771971115532324) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270361) (lf 7600959365160463040542) (lf 270361) (lf 270361)) (node (lf 1614019) (lf 1157516372826439688) (lf 1614019) (lf 1614019)) (node (lf 6376087631) (lf 7748272099076415275020) (lf 6376087631) (lf 6376087631)) (node (lf 3391773) (lf 9224416987425234813010) (lf 3391773) (lf 3391773)))) (node (node (node (lf 6198790635083801870468) (lf 1144021519950659638) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12684992653) (lf 7896026214343152943150) (lf 12684992653) (lf 12684992653)) (node (lf 1679437) (lf 134149076582422) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 7231871352502177021966) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114908697059469) (lf 8043537104443686584344) (lf 114908697059469) (lf 114908697059469)) (node (lf 7986405415) (lf 8855392018564662329398) (lf 7986405415) (lf 7986405415)) (node (lf 8929206034056095482002) (lf 1044942874347372612) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440148023) (lf 1126015363751493654) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 405355854314037258) (lf 9371846795140289593372) (lf 405355854314037258) (lf 405355854314037258)) (node (lf 12685058205) (lf 9150548944137946316878) (lf 12685058205) (lf 12685058205)) (node (lf 14564368585) (lf 7231817306008113594376) (lf 14564368585) (lf 14564368585)) (node (lf 1144052310303523002) (lf 9076843009546522525732) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1026915284316102788) (lf 9371927861033094037534) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 117111478853765) (lf 639588121557712908) (lf 117111478853765) (lf 117111478853765)) (node (lf 14966972575) (lf 6125012663782550487052) (lf 14966972575) (lf 14966972575)) (lf 3506485))))) (node (node (node (node (node (lf 81924) (lf 3440961) (lf 81924) (lf 81924)) (node (lf 29689901285415) (lf 7379472340983537303592) (lf 29689901285415) (lf 29689901285415)) (node (lf 8412670170696942895236) (lf 1157509776025010188) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 761937) (lf 9002704739286475030540) (lf 761937) (lf 761937))) (node (node (lf 7379454317793767399556) (lf 1144046259834699888) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879686285) (lf 8043618181331607306286) (lf 11879686285) (lf 11879686285)) (node (lf 14027432133) (lf 141304022384662) (lf 14027432133) (lf 14027432133)) (node (lf 9150634525732254580904) (lf 9076545759876487626766) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7674638256168252850312) (lf 7600878297068635340824) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802505322663) (lf 9298122883533751631926) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327135158341) (lf 1126007669787672644) (lf 64327135158341) (lf 64327135158341)) (node (lf 69277219209270) (lf 1126034055449444374) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 102815008776339) (lf 9371873816738053865500) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341807) (lf 9150666037728258162766) (lf 4228341807) (lf 4228341807)) (node (lf 1794139) (lf 9076491713382424199176) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 7748515307749944885286) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 9371765736944066543656) (lf 1384489) (lf 1384489)) (node (lf 127008023044231) (lf 1157559254048997388) (lf 127008023044231) (lf 127008023044231)) (node (lf 2105561) (lf 9076545758776975998988) (lf 2105561) (lf 2105561))) (node (node (lf 2804031208790383738884) (lf 8043492064049366286352) (lf 2804031208790383738884) (lf 2804031208790383738884)) (node (lf 855780697969049742) (lf 9371909855430677545006) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5302181903) (lf 1098966830100152346) (lf 5302181903) (lf 5302181903)) (node (lf 8523751503) (lf 9224317870850037137422) (lf 8523751503) (lf 8523751503))) (node (node (lf 14295670937) (lf 9372080980121890029592) (lf 14295670937) (lf 14295670937)) (node (lf 12416639157) (lf 8043699252721969889338) (lf 12416639157) (lf 12416639157)) (node (lf 14832804037) (lf 1157562557281550418) (lf 14832804037) (lf 14832804037)) (node (lf 9372063017957968363702) (lf 9224119719063502241818) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12684861595) (lf 7379454321087469649950) (lf 12684861595) (lf 12684861595)) (node (lf 17114325167) (lf 9150666044325327929434) (lf 17114325167) (lf 17114325167)) (node (lf 138003407855771) (lf 9224119709167897591816) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105473) (lf 9224416963235979001894) (lf 2105473) (lf 2105473)))) (node (node (node (lf 891803995215036551) (lf 3424633) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 97318121808009) (lf 8855401018067335692328) (lf 97318121808009) (lf 97318121808009)) (node (lf 119310502125765) (lf 1157532865903755278) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007269) (lf 693632409685639182) (lf 2007269) (lf 2007269))) (node (node (lf 207182076607324170) (lf 7822338300747308433424) (lf 207182076607324170) (lf 207182076607324170)) (node (lf 11879653521) (lf 9298059832039456702516) (lf 11879653521) (lf 11879653521)) (node (lf 7583965257) (lf 1044925284308811812) (lf 7583965257) (lf 7583965257)) (node (lf 16846348531) (lf 882795691481792534) (lf 16846348531) (lf 16846348531))) (node (node (lf 387339256781275159) (lf 9371657643955939688476) (lf 387339256781275159) (lf 387339256781275159)) (node (lf 8254906427) (lf 9298276008120105762874) (lf 8254906427) (lf 8254906427)) (node (lf 103367511432038939215052822) (lf 8559919828922833928200) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775456473) (lf 9003056027753991962650) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86441664369572614550798350) (lf 8043600158137004769310) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548473) (lf 134151224172660) (lf 1548473) (lf 1548473)) (node (lf 8389369885) (lf 9003056017858387312648) (lf 8389369885) (lf 8389369885)) (node (lf 3408145) (lf 9076897070334237114436) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110510650499207) (lf 878304192388087836) (lf 110510650499207) (lf 110510650499207)) (node (lf 1523886) (lf 9150566939844758159404) (lf 1523886) (lf 1523886)) (node (lf 8560262142083443769480) (lf 107756703195158) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129453998121) (lf 9002704740385986658318) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1187857) (lf 6641539518842936737816) (lf 1187857) (lf 1187857)) (node (lf 16443187381) (lf 9371783759039157452854) (lf 16443187381) (lf 16443187381)) (node (lf 6040485971) (lf 1157559255793827878) (lf 6040485971) (lf 6040485971)) (node (lf 136905641074869) (lf 1044942872669356054) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 32437673631771) (lf 9371765730346996776988) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074925) (lf 9372062992111659581512) (lf 4094074925) (lf 4094074925)) (node (lf 5973401625) (lf 738665108095549448) (lf 5973401625) (lf 5973401625)) (node (lf 68177976049722) (lf 9076680879959936892964) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 1319057) (lf 8043699237328807100446) (lf 1319057) (lf 1319057)) (node (lf 42336097181701) (lf 945844441561317384) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376054815) (lf 693631310174011404) (lf 6376054815) (lf 6376054815)) (lf 3490079)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 7600842277067709333544) (lf 100617059377319) (lf 100617059377319)) (node (lf 47284235075655) (lf 1157516373094875148) (lf 47284235075655) (lf 47284235075655)) (node (lf 663585) (lf 7231862344203410636812) (lf 663585) (lf 663585))) (node (node (lf 1812062219) (lf 6715299469142098378768) (lf 1812062219) (lf 1812062219)) (node (lf 12684992653) (lf 9298059828740921819182) (lf 12684992653) (lf 12684992653)) (node (lf 121509793800333) (lf 747686059164614682) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980517069) (lf 8560172033800502018062) (lf 16980517069) (lf 16980517069))) (node (node (lf 14161240211) (lf 7896107267041817853976) (lf 14161240211) (lf 14161240211)) (node (lf 135252279746726) (lf 9371927874227233570870) (lf 135252279746726) (lf 135252279746726)) (node (lf 12544308438262711230546) (lf 1157552660871446598) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204444672231) (lf 7305649328194964455450) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 981886983952629915) (lf 9371909845535072895004) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341879) (lf 9372081009808703979598) (lf 8523341879) (lf 8523341879)) (node (lf 6376087635) (lf 7305649318299359805448) (lf 6376087635) (lf 6376087635)) (node (lf 139105067245757) (lf 9224254833649393369126) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1155205) (lf 3490145) (lf 1155205) (lf 1155205)) (node (lf 57727112224777) (lf 9150422822457658785832) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486466154191170060422) (lf 88520215674894) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9445732885817342951584) (lf 8560172032700990390284) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112711552966797) (lf 7600842263873569800208) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288703017) (lf 9371927869829187059758) (lf 3288703017) (lf 3288703017)) (node (lf 122059751022790) (lf 1157560354500165658) (lf 122059751022790) (lf 122059751022790)) (node (lf 8456634446) (lf 9076897040647423164430) (lf 8456634446) (lf 8456634446))) (node (node (lf 14295670917) (lf 6641539521041959993372) (lf 14295670917) (lf 14295670917)) (node (lf 12416622761) (lf 9371873833230728282170) (lf 12416622761) (lf 12416622761)) (node (lf 48934106587207) (lf 1157560360539963508) (lf 48934106587207) (lf 48934106587207)) (node (lf 9372058511608756486326) (lf 9002893898167406329882) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14832345229) (lf 6862963501421172195358) (lf 14832345229) (lf 14832345229)) (node (lf 516145) (lf 9372063002007264231514) (lf 516145) (lf 516145)) (node (lf 1126021967399051418) (lf 9002893888271801679880) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 1056881) (lf 7748524331441874059332) (lf 1056881) (lf 1056881)))) (node (node (node (lf 40133315338245) (lf 3539321) (lf 40133315338245) (lf 40133315338245)) (node (lf 128104447385737) (lf 9371927866530652176424) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906183) (lf 1157540562485264398) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547813) (lf 891790796242731022) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365063) (lf 9371873810140984098832) (lf 87420906365063) (lf 87420906365063)) (node (lf 3892756532) (lf 9371873829932193398836) (lf 3892756532) (lf 3892756532)) (node (lf 14027448521) (lf 1157560355171254308) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 1098968476816801814) (lf 2007157) (lf 2007157))) (node (node (lf 10330428900450345598984) (lf 9297915703657241051164) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12685107355) (lf 8855365006862502707272) (lf 12685107355) (lf 12685107355)) (node (lf 122609976631495) (lf 639585915353808904) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905641107641) (lf 9224470999834437779482) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 999887088878043278) (lf 7600896314765679738910) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1515697) (lf 1157503178686709768) (lf 1515697) (lf 1515697)) (node (lf 14832853149) (lf 9224479997138087886856) (lf 14832853149) (lf 14832853149)) (node (lf 3522833) (lf 9076743949046417866822) (lf 3522833) (lf 3522833)))) (node (node (node (lf 92918464454789) (lf 878301994170105896) (lf 92918464454789) (lf 92918464454789)) (node (lf 1351112876580175884) (lf 9372062976718496792620) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 6107537419) (lf 108862456250390) (lf 6107537419) (lf 6107537419)) (node (lf 65977744687144) (lf 7231862345302922264590) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 82208726765350394861289480) (lf 7600770210677578252312) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1098981675520925860) (lf 9371846809433940754486) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 133605361361107) (lf 891820483057057825) (lf 133605361361107) (lf 133605361361107)) (node (lf 9298276040563618382004) (lf 945864778902454294) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 32437673615371) (lf 7822257242551085383708) (lf 32437673615371) (lf 32437673615371)) (node (lf 8389107757) (lf 9150539935839179931724) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 945830694041600008) (lf 8120901705) (lf 8120901705)) (node (lf 139105067032763) (lf 9002902910864219226148) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 28590255439909) (lf 9150512888952648220702) (lf 28590255439909) (lf 28590255439909)) (node (lf 378344154973380612) (lf 1098966828892192776) (lf 378344154973380612) (lf 378344154973380612)) (node (lf 14967070927) (lf 891789696731103244) (lf 14967070927) (lf 14967070927)) (lf 3506473)))) (node (node (node (node (lf 1089541) (lf 3490121) (lf 1089541) (lf 1089541)) (node (lf 127004935774343) (lf 8043591156435308150824) (lf 127004935774343) (lf 127004935774343)) (node (lf 118211393167559) (lf 1157533965281181708) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827025) (lf 9002749775282748817420) (lf 1827025) (lf 1827025))) (node (node (lf 15944059559947) (lf 6862891436130552741904) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142112670088899641358) (lf 8855364992568851546158) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1695823) (lf 891801247240732698) (lf 1695823) (lf 1695823)) (node (lf 16980418733) (lf 7748524301755060109326) (lf 16980418733) (lf 16980418733))) (node (node (lf 12147990675) (lf 9371873814539030609944) (lf 12147990675) (lf 12147990675)) (node (lf 3825655833) (lf 9372062982216054931510) (lf 3825655833) (lf 3825655833)) (node (lf 121510330785989) (lf 1157560357452955718) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775440055) (lf 9076536759274302636058) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 33537051025421) (lf 9371927859933582409756) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325111) (lf 9372062998708729348180) (lf 12819325111) (lf 12819325111)) (node (lf 6107586587) (lf 9076536749378697986056) (lf 6107586587) (lf 6107586587)) (node (lf 8523800671) (lf 9076689888258703278118) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 1613957) (lf 3408241) (lf 1613957) (lf 1613957)) (node (lf 101716168335525) (lf 7896107275837910876200) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259987013) (lf 738678859104550926) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990887) (lf 7748524300655548481548) (lf 1990887) (lf 1990887))) (node (node (lf 918828892453732493) (lf 7896026197850478526480) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7583703081) (lf 9298276001523035996206) (lf 7583703081) (lf 7583703081)) (node (lf 999913480378695822) (lf 1157516374705487908) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1974385) (lf 882790193923571734) (lf 1974385) (lf 1974385))) (node (node (lf 954862087250788484) (lf 7526983236581629083676) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 16711622825) (lf 9371909862027747311674) (lf 16711622825) (lf 16711622825)) (node (lf 52232641470535) (lf 5239505895649074839560) (lf 52232641470535) (lf 52232641470535)) (node (lf 66528440393785) (lf 8560181047596826542106) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 34636696870935) (lf 7600842271570151194654) (lf 34636696870935) (lf 34636696870935)) (node (lf 466993) (lf 9372081028500401651824) (lf 466993) (lf 466993)) (node (lf 6241869901) (lf 8560181037701221892104) (lf 6241869901) (lf 6241869901)) (node (lf 2105585) (lf 9224263857341322543172) (lf 2105585) (lf 2105585)))) (node (node (node (lf 40133852274697) (lf 3441021) (lf 40133852274697) (lf 40133852274697)) (node (lf 8560081976655523119240) (lf 9372062974519473537064) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455598217) (lf 1157560353694859278) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 1107963581577740302) (lf 15638257831) (lf 15638257831))) (node (node (lf 113811198713999) (lf 9372080975723843518480) (lf 113811198713999) (lf 113811198713999)) (node (lf 1482805) (lf 9298239976024551850036) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 1157532867514368038) (lf 16174948557) (lf 16174948557)) (node (lf 68727329169461) (lf 891803990382395414) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10330573028833030774792) (lf 9371720694350722990108) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16845889723) (lf 8855401035659521736776) (lf 16845889723) (lf 16845889723)) (node (lf 9076798002144061571270) (lf 7231763262812585050120) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854496202495295672) (lf 7748380198661611896868) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1318945) (lf 9150422816960100646942) (lf 1318945) (lf 1318945)) (node (lf 2105521) (lf 738678858701897736) (lf 2105521) (lf 2105521)) (node (lf 16980353229) (lf 6124958620587021942796) (lf 16980353229) (lf 16980353229)) (node (lf 3473689) (lf 9224471024023693590598) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110511187435657) (lf 981891933230809140) (lf 110511187435657) (lf 110511187435657)) (node (lf 12684992677) (lf 7379517380278345973806) (lf 12684992677) (lf 12684992677)) (node (lf 5235113994) (lf 127554154201110) (lf 5235113994) (lf 5235113994)) (node (lf 128108474212521) (lf 9002749776382260445198) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 82209907429036952849055752) (lf 7379454317788934766616) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228309031) (lf 8855364996966898057270) (lf 4228309031) (lf 4228309031)) (node (lf 8043744303020015894674) (lf 945863684692525124) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 1044950569250865174) (lf 2023543) (lf 2023543))) (node (node (lf 261225272941174794) (lf 9297996768450533867548) (lf 261225272941174794) (lf 261225272941174794)) (node (lf 12685107357) (lf 9372081008709192351820) (lf 12685107357) (lf 12685107357)) (node (lf 14564384969) (lf 1125974681820774408) (lf 14564384969) (lf 14564384969)) (node (lf 1144052860663513274) (lf 9076743930354720194596) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 99517413531813) (lf 8855419026968287068190) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747322053) (lf 1125988426656464904) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587351) (lf 1107962482066112524) (lf 17114587351) (lf 17114587351)) (lf 3506477)))) (node (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 819750800968704134) (lf 7600878305864728363048) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 118210990497927) (lf 1044923633632083980) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810641) (lf 7305658327697637818380) (lf 1810641) (lf 1810641))) (node (node (lf 42333143965709) (lf 6862900443329807499280) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819226791) (lf 9150539919346505515054) (lf 12819226791) (lf 12819226791)) (node (lf 647239) (lf 1044923634571608090) (lf 647239) (lf 647239)) (node (lf 138554573095084) (lf 9224263827654508593166) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 12147990681) (lf 9150566928849641881624) (lf 12147990681) (lf 12147990681)) (node (lf 8120639541) (lf 9150485882748046737466) (lf 8120639541) (lf 8120639541)) (node (lf 14295916741) (lf 1157559258746617938) (lf 14295916741) (lf 14295916741)) (node (lf 140204310323383) (lf 7748380193164053757978) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10478164998020239958042) (lf 9372062967922403770396) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819292335) (lf 9150666042126304673878) (lf 12819292335) (lf 12819292335)) (node (lf 121510733439131) (lf 7748380183268449107976) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204578693311) (lf 9076743931454231822374) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 13355786375) (lf 3506545) (lf 13355786375) (lf 13355786375)) (node (lf 128104984289447) (lf 7896134297435675148328) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485877828) (lf 1157516373229092878) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908965) (lf 9224263826554996965388) (lf 1908965) (lf 1908965))) (node (node (lf 43432789811215) (lf 9371783738148436525072) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702673) (lf 9371765743541136310324) (lf 11879702673) (lf 11879702673)) (node (lf 5436465169) (lf 1157532867380150308) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011328954544) (lf 1098962979258581014) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 47830836387863) (lf 8043492070646436053020) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124059) (lf 9371927876426256826426) (lf 4094124059) (lf 4094124059)) (node (lf 65426781003799) (lf 6124949611188743929864) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445145505848) (lf 8560235090792355086362) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 52231030431771) (lf 6863008537417445982238) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564857) (lf 88521021857818) (lf 1564857) (lf 1564857)) (node (lf 8389369941) (lf 8560235080896750436360) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 9224317900536851087428) (lf 3482023) (lf 3482023)))) (node (node (node (lf 324281164477046788) (lf 3359103) (lf 324281164477046788) (lf 324281164477046788)) (node (lf 12550791341) (lf 7896107278036934131756) (lf 12550791341) (lf 12550791341)) (node (lf 128107132035209) (lf 90170758299670) (lf 128107132035209) (lf 128107132035209)) (node (lf 1108013067185733798) (lf 7231817309306648477710) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 927828394321764486) (lf 7600761203478323494936) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7852171301) (lf 9372080995515052818484) (lf 7852171301) (lf 7852171301)) (node (lf 16174948497) (lf 1157540564095877158) (lf 16174948497) (lf 16174948497)) (node (lf 68177573347380) (lf 1107976775717404694) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 119309428007049) (lf 8043591149838238384156) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094124085) (lf 9371927884122838220872) (lf 4094124085) (lf 4094124085)) (node (lf 1108007568621101254) (lf 9002650693891923230728) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727731871803) (lf 9224119724561060380708) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270353) (lf 7896107270340352737310) (lf 270353) (lf 270353)) (node (lf 1630403) (lf 882794046778015752) (lf 1630403) (lf 1630403)) (node (lf 8523604059) (lf 8559928838321111941132) (lf 8523604059) (lf 8523604059)) (node (lf 3440925) (lf 9076897078030818508882) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7379382255801213173892) (lf 981891933633462330) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1548461) (lf 8855256906177794457646) (lf 1548461) (lf 1548461)) (node (lf 5436448837) (lf 141303619682326) (lf 5436448837) (lf 5436448837)) (node (lf 136904835670185) (lf 7305658328797149446158) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 97316511015049) (lf 9297915701458217795608) (lf 97316511015049) (lf 97316511015049)) (node (lf 7986405399) (lf 9371900852629469298742) (lf 7986405399) (lf 7986405399)) (node (lf 1744981) (lf 1157552660737228868) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 1099005860212703254) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 102815008792731) (lf 7822338307344378200092) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091061) (lf 9298122896727891165262) (lf 16980091061) (lf 16980091061)) (node (lf 16711885013) (lf 7305604282303086018568) (lf 16711885013) (lf 16711885013)) (node (lf 2072701) (lf 9224416962136467374116) (lf 2072701) (lf 2072701))) (node (node (lf 1026919682362613892) (lf 9372026940224896368670) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117111747289221) (lf 1157503178955145228) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587295) (lf 7231817308207136849932) (lf 17114587295) (lf 17114587295)) (lf 3473719))))) (node (node (node (node (node (lf 1106053) (lf 3473729) (lf 1106053) (lf 1106053)) (node (lf 3087335463) (lf 8043555127638289121320) (lf 3087335463) (lf 3087335463)) (node (lf 8412670172895966150788) (lf 738678858970333196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 729169) (lf 9076491715581447454732) (lf 729169) (lf 729169))) (node (node (lf 1006739467) (lf 1144050657881211000) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 7600959373956556062766) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 738675003700289562) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579047833768) (lf 9224119712466432475150) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7674638256168252833928) (lf 7896026202248525037592) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 104465954168998) (lf 9371909859828724056118) (lf 104465954168998) (lf 104465954168998)) (node (lf 64327403610181) (lf 1157562556342026308) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204444672243) (lf 1126035154961088534) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 120409073901723) (lf 8043735265026314502172) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341791) (lf 9298239990318203011150) (lf 4228341791) (lf 4228341791)) (node (lf 6241869907) (lf 9224065665972369047560) (lf 6241869907) (lf 6241869907)) (node (lf 14020102025499227422780) (lf 8560172046994641551398) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1122437) (lf 3408225) (lf 1122437) (lf 1122437)) (node (lf 22542605918217) (lf 7379535391378320605224) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489772093634) (lf 1107974028415385612) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1777825) (lf 9224119711366920847372) (lf 1777825) (lf 1777825))) (node (node (lf 95118293082253) (lf 6715371526736136437776) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719405) (lf 8855419035764380090414) (lf 3288719405) (lf 3288719405)) (node (lf 6375989263) (lf 1098962980131733530) (lf 6375989263) (lf 6375989263)) (node (lf 8523751471) (lf 9003056021156922195982) (lf 8523751471) (lf 8523751471))) (node (node (lf 12147990661) (lf 6198817663272125448220) (lf 12147990661) (lf 12147990661)) (node (lf 12416639145) (lf 7896134307331279798330) (lf 12416639145) (lf 12416639145)) (node (lf 16443416773) (lf 1157559260223012968) (lf 16443416773) (lf 16443416773)) (node (lf 9372063017957968232630) (lf 7305793443383040573466) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14832345243) (lf 7600815249972386922526) (lf 14832345243) (lf 14832345243)) (node (lf 17114325151) (lf 9298239996915272777818) (lf 17114325151) (lf 17114325151)) (node (lf 1126021967399051474) (lf 7305793433487435923464) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1056895) (lf 9076897053841562697766) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 128104984289445) (lf 9150548923247225389096) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147973) (lf 891801246435426318) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876165) (lf 738668406630432782) (lf 1876165) (lf 1876165))) (node (node (lf 351297264683180042) (lf 8043708236831480463376) (lf 351297264683180042) (lf 351297264683180042)) (node (lf 16174686377) (lf 9371846808334429126708) (lf 16174686377) (lf 16174686377)) (node (lf 5436416017) (lf 1157552658589745188) (lf 5436416017) (lf 5436416017)) (node (lf 16577880275) (lf 891802890870751254) (lf 16577880275) (lf 16577880275))) (node (node (lf 47282624069655) (lf 6862945485923151052828) (lf 47282624069655) (lf 47282624069655)) (node (lf 67624193450011) (lf 9372062984415078187066) (lf 67624193450011) (lf 67624193450011)) (node (lf 119311441748167) (lf 9002641686692668473352) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456441) (lf 9076843004048964386842) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86441664369572614550765582) (lf 9371765731446508404766) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548465) (lf 137449759055994) (lf 1548465) (lf 1548465)) (node (lf 14832853205) (lf 9076842994153359736840) (lf 14832853205) (lf 14832853205)) (node (lf 3440913) (lf 9224471022924181962820) (lf 3440913) (lf 3440913)))) (node (node (node (lf 92919001325703) (lf 981891931620196380) (lf 92919001325703) (lf 92919001325703)) (node (lf 1417261) (lf 9298239971626505338924) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 107762944606230) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500509225) (lf 9076491716680959082510) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9346855575561) (lf 6715326495137909162008) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058213) (lf 7896107283534492270646) (lf 12685058213) (lf 12685058213)) (node (lf 6040502355) (lf 1107976778603741222) (lf 6040502355) (lf 6040502355)) (node (lf 139104664330421) (lf 1098986069003108374) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50029859676187) (lf 7379535384781250838556) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074909) (lf 9372081006510169096264) (lf 4094074909) (lf 4094074909)) (node (lf 5973385289) (lf 747672307484508168) (lf 5973385289) (lf 5973385289)) (node (lf 69277487677498) (lf 9224254832549881741348) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 1351717) (lf 7896134291938117009438) (lf 1351717) (lf 1351717)) (node (lf 46734143692805) (lf 1157540562082611208) (lf 46734143692805) (lf 46734143692805)) (node (lf 6375989279) (lf 738667307118805004) (lf 6375989279) (lf 6375989279)) (lf 3522847)))) (node (node (node (node (lf 1597575) (lf 3408201) (lf 1597575) (lf 1597575)) (node (lf 96218610196615) (lf 8855220874082240544808) (lf 96218610196615) (lf 96218610196615)) (node (lf 5235081287) (lf 882794047046451212) (lf 5235081287) (lf 5235081287)) (node (lf 106390194915959185433296928) (lf 7305649320498383061004) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 122891) (lf 7895891089861657165840) (lf 122891) (lf 122891)) (node (lf 1433647) (lf 9371846805035894243374) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 1157516374034399258) (lf 13758931085) (lf 13758931085)) (node (lf 16980517037) (lf 9002893891570336563214) (lf 16980517037) (lf 16980517037))) (node (node (lf 10537345171) (lf 9371846792941266337816) (lf 10537345171) (lf 10537345171)) (node (lf 1107989974287311014) (lf 9150666024534118629430) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12544308438262711230532) (lf 1098987171535028294) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 140204444672215) (lf 7748371185964799000602) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 981886983818403986) (lf 8855419025868775440412) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4228243487) (lf 9371909876321398472788) (lf 4228243487) (lf 4228243487)) (node (lf 6376087579) (lf 7748371176069194350600) (lf 6376087579) (lf 6376087579)) (node (lf 9445872513900345000124) (lf 7748524314949199642662) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 89462576903014139050622984) (lf 9297996775047603634216) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8486466157489704943750) (lf 141296773808142) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892581) (lf 9002893890470824935436) (lf 1892581) (lf 1892581))) (node (node (lf 774704907479523460) (lf 8043564121643404345360) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288702993) (lf 9150666020136072118318) (lf 3288702993) (lf 3288702993)) (node (lf 999913480378695822) (lf 1125988427864424474) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 8456634414) (lf 9224470993237368012814) (lf 8456634414) (lf 8456634414))) (node (node (lf 810733705035399300) (lf 6715326497336932417564) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12416622745) (lf 8043735281518988918842) (lf 12416622745) (lf 12416622745)) (node (lf 65426915254355) (lf 1157562559563251828) (lf 65426915254355) (lf 65426915254355)) (node (lf 2039929) (lf 9076680874462378754074) (lf 2039929) (lf 2039929))) (node (node (lf 8117414157133615939724) (lf 8043555122140730982430) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 499769) (lf 9372081016405773746266) (lf 499769) (lf 499769)) (node (lf 1126020867820241050) (lf 9076680864566774104072) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2105599) (lf 8560181070686570725444) (lf 2105599) (lf 2105599)))) (node (node (node (lf 22541666164741) (lf 3375485) (lf 22541666164741) (lf 22541666164741)) (node (lf 128105521160329) (lf 9298239969427482083368) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502125705) (lf 1157552657113350158) (lf 119310502125705) (lf 119310502125705)) (node (lf 15369543845) (lf 945833992576483342) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387271) (lf 9371900831738748370960) (lf 96216999387271) (lf 96216999387271)) (node (lf 442420) (lf 9371900851529957670964) (lf 442420) (lf 442420)) (node (lf 16174948559) (lf 1157562554194542628) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867093) (lf 1107975676205760534) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330573015638421454856) (lf 6862963500321660567580) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 16845873339) (lf 9150512912042392404040) (lf 16845873339) (lf 16845873339)) (node (lf 135804653068499) (lf 5682236760618164142088) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854497302812360920) (lf 9224480007033692536858) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 999903581619609754) (lf 7896044219945569435678) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1515681) (lf 88519813021704) (lf 1515681) (lf 1515681)) (node (lf 14832804045) (lf 639588114377064460) (lf 14832804045) (lf 14832804045)) (node (lf 3375385) (lf 9224317901636362715206) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110510650499205) (lf 981891932425502760) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879686309) (lf 9372080991117006307372) (lf 11879686309) (lf 11879686309)) (node (lf 6107553803) (lf 141300532297750) (lf 6107553803) (lf 6107553803)) (node (lf 136905372803303) (lf 7305649321597894688782) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 82209907356971112272592904) (lf 7895918115857467949080) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 9371864823832450269238) (lf 1499191) (lf 1499191)) (node (lf 133605361377491) (lf 891820489163980868) (lf 133605361377491) (lf 133605361377491)) (node (lf 9150688575524852891828) (lf 1098987168514752534) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 50029859659787) (lf 8043618171436002656284) (lf 50029859659787) (lf 50029859659787)) (node (lf 8389107741) (lf 9371900864724097204300) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 1044909887320145928) (lf 5973286937) (lf 5973286937)) (node (lf 140204578660539) (lf 9076689887159191650340) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 24191940468740) (lf 9371873817837565493278) (lf 24191940468740) (lf 24191940468740)) (node (lf 41786274258948) (lf 1157559253780561928) (lf 41786274258948) (lf 41786274258948)) (node (lf 17114587355) (lf 945832893064855564) (lf 17114587355) (lf 17114587355)) (lf 3522857)))) (node (node (node (node (lf 872488965) (lf 3391821) (lf 872488965) (lf 872488965)) (node (lf 100617059360903) (lf 9150395800859894513704) (lf 100617059360903) (lf 100617059360903)) (node (lf 127007486189767) (lf 945844441829752844) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105567) (lf 9076536751577721241612) (lf 2105567) (lf 2105567))) (node (node (lf 15944059559941) (lf 8043483056850111528976) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879702695) (lf 9150512897748741242926) (lf 11879702695) (lf 11879702695)) (node (lf 5436465223) (lf 945844442769276954) (lf 5436465223) (lf 5436465223)) (node (lf 15369609389) (lf 8560181040999756775438) (lf 15369609389) (lf 15369609389))) (node (node (lf 14295474323) (lf 9371900836136794882072) (lf 14295474323) (lf 14295474323)) (node (lf 8120639543) (lf 9372080996614564446262) (lf 8120639543) (lf 8120639543)) (node (lf 134705007206611) (lf 1126008769299300422) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775308983) (lf 9224110711864247484442) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 51129237069837) (lf 9298239962830412316700) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325103) (lf 9372081013107238862932) (lf 12819325103) (lf 12819325103)) (node (lf 67626072694811) (lf 9224110701968642834440) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711704186634616894) (lf 9224263840848648126502) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13221798021) (lf 3441009) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 8855337967672552390696) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 1157515273717448718) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892547) (lf 8560181039900245147660) (lf 1892547) (lf 1892547))) (node (node (lf 918828892453707908) (lf 9371765723749927010320) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7583703057) (lf 9372062977818008420398) (lf 7583703057) (lf 7583703057)) (node (lf 122059683840142) (lf 882795691481792545) (lf 122059683840142) (lf 122059683840142)) (node (lf 7584161841) (lf 891797393312530454) (lf 7584161841) (lf 7584161841))) (node (node (lf 954862087519223940) (lf 7600770212876601507868) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16711622809) (lf 8855419042361449857082) (lf 16711622809) (lf 16711622809)) (node (lf 52232641470487) (lf 630578716099051528) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528440295481) (lf 9002902905366661087258) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 52228882915351) (lf 8043564129339985739806) (lf 52228882915351) (lf 52228882915351)) (node (lf 1056825) (lf 9372081032898448162936) (lf 1056825) (lf 1056825)) (node (lf 8389369947) (lf 9002902895471056437256) (lf 8389369947) (lf 8389369947)) (node (lf 3416479) (lf 8560235113882099269700) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40134926016521) (lf 3473789) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560118005452542083208) (lf 9372080988917983051816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906181) (lf 1157562552718147598) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781959) (lf 1125977980355657742) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938911367) (lf 5829873772398985314328) (lf 96217938911367) (lf 96217938911367)) (node (lf 3825639461) (lf 9372026952319524274228) (lf 3825639461) (lf 3825639461)) (node (lf 14027432081) (lf 891803996489564198) (lf 14027432081) (lf 14027432081)) (node (lf 68177774944340) (lf 945847186716147734) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 12416393353) (lf 7600842270470639566876) (lf 12416393353) (lf 12416393353)) (node (lf 138001528610971) (lf 9150548940839411433544) (lf 138001528610971) (lf 138001528610971)) (node (lf 999917878962176198) (lf 7305550239107557474312) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2056315) (lf 8560036937906308562980) (lf 2056315) (lf 2056315))) (node (node (lf 270367) (lf 9297996769550045495326) (lf 270367) (lf 270367)) (node (lf 2105505) (lf 1157515273314795528) (lf 2105505) (lf 2105505)) (node (lf 14832738461) (lf 7231763265011608305676) (lf 14832738461) (lf 14832738461)) (node (lf 3490073) (lf 9224480031222948347974) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261177481) (lf 963877534855512118) (lf 110512261177481) (lf 110512261177481)) (node (lf 11611185293) (lf 7600878309163263246382) (lf 11611185293) (lf 11611185293)) (node (lf 6040420362) (lf 141302814277654) (lf 6040420362) (lf 6040420362)) (node (lf 136905372803273) (lf 9076536752677232869390) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 79724190736521) (lf 7600815246673852039192) (lf 79724190736521) (lf 79724190736521)) (node (lf 7986470967) (lf 9150512902146787754038) (lf 7986470967) (lf 7986470967)) (node (lf 8929188018558074372242) (lf 1157540566109143108) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69827109511255) (lf 1098993765584617494) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 405340461017030666) (lf 9371783744745506291740) (lf 405340461017030666) (lf 405340461017030666)) (node (lf 16980091067) (lf 8043744299713359953998) (lf 16980091067) (lf 16980091067)) (node (lf 16711885015) (lf 6051225685288554807304) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663316666) (lf 9224317882944665042980) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 95119098552453) (lf 9150566932148176764958) (lf 95119098552453) (lf 95119098552453)) (node (lf 125907840344261) (lf 639588115115261964) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967038111) (lf 1125976880844029964) (lf 14967038111) (lf 14967038111)) (lf 3522861)))) (node (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583082487942) (lf 7896026211044618059816) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023109831) (lf 1044912088021794828) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105565) (lf 7748380185467472363532) (lf 2105565) (lf 2105565))) (node (node (lf 42334217707533) (lf 7379409277394614468624) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745419407) (lf 9371900848231422787630) (lf 11745419407) (lf 11745419407)) (node (lf 5302181903) (lf 1044919784603189274) (lf 5302181903) (lf 5302181903)) (node (lf 131956697825452) (lf 8560235084195285319694) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 14295474329) (lf 9298239960631389061144) (lf 14295474329) (lf 14295474329)) (node (lf 3825541145) (lf 9298059835337991585850) (lf 3825541145) (lf 3825541145)) (node (lf 16443416787) (lf 1108000967859552338) (lf 16443416787) (lf 16443416787)) (node (lf 140204310192311) (lf 8560036932408750424090) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 85837127663781805736280076) (lf 9372080982320913285148) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819292319) (lf 9372026971011221946454) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356819) (lf 8560036922513145774088) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881521099733975230) (lf 9224317884044176670758) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208351879) (lf 3539313) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335497) (lf 8855364989270316662824) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485877768) (lf 882783596853862414) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443580645) (lf 8560235083095773691916) (lf 16443580645) (lf 16443580645))) (node (node (lf 43433863553039) (lf 7600959357463881646096) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686383) (lf 7600896326860307644468) (lf 16174686383) (lf 16174686383)) (node (lf 5436448841) (lf 891802896977936420) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 1107970178647539734) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447000599) (lf 8855148809891132719132) (lf 47832447000599) (lf 47832447000599)) (node (lf 8254890043) (lf 9150666026733141884986) (lf 8254890043) (lf 8254890043)) (node (lf 65427317907527) (lf 7231754255613330292744) (lf 65427317907527) (lf 65427317907527)) (node (lf 113643749955257345633878072) (lf 9002956948562189631514) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 34636696838159) (lf 7379517371482252951582) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564849) (lf 141300398063649) (lf 1564849) (lf 1564849)) (node (lf 6241820701) (lf 9002956938666584981512) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 9003056050843736145988) (lf 3514795) (lf 3514795)))) (node (node (node (lf 324281165013917700) (lf 3383707) (lf 324281165013917700) (lf 324281165013917700)) (node (lf 12483674284) (lf 9150485875051465343020) (lf 12483674284) (lf 12483674284)) (node (lf 128107668906121) (lf 141298250317846) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 7305604285601620901902) (lf 1908841) (lf 1908841))) (node (node (lf 927837190414786694) (lf 7895909108658213191704) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11363716799950966136868) (lf 7896044233139708969014) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1728595) (lf 1044926383820439590) (lf 1728595) (lf 1728595)) (node (lf 134706483601589) (lf 1125991174495322134) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 972878685320454280) (lf 6863008536317934354460) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094124077) (lf 9298239987019668127816) (lf 4094124077) (lf 4094124077)) (node (lf 1108007568553951430) (lf 9076437670186895654920) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69827243499579) (lf 7305793448880598712356) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319071) (lf 8043681222930297585694) (lf 1319071) (lf 1319071)) (node (lf 1728707) (lf 1157532865501102088) (lf 1728707) (lf 1728707)) (node (lf 6376087583) (lf 9002650696090946486284) (lf 6376087583) (lf 6376087583)) (node (lf 3473693) (lf 9224471030620763357266) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7379454313395251101828) (lf 1144024269602144328) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1417357) (lf 9150404811357684154414) (lf 1417357) (lf 1417357)) (node (lf 6241755205) (lf 135250735710230) (lf 6241755205) (lf 6241755205)) (node (lf 9150666052579048063176) (lf 7748380186566983991310) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 97316510998665) (lf 6715425574329711493144) (lf 97316510998665) (lf 97316510998665)) (node (lf 65424633159703) (lf 8043744286519220420662) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972369477) (lf 1157559257807093828) (lf 48933972369477) (lf 48933972369477)) (node (lf 69277286588502) (lf 1108013059601661974) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 120407194837147) (lf 8043699236229295472668) (lf 120407194837147) (lf 120407194837147)) (node (lf 12684992669) (lf 9371909873022863589454) (lf 12684992669) (lf 12684992669)) (node (lf 14564368537) (lf 7748326140072920563720) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084797) (lf 9224471005331995918372) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1026919682631049348) (lf 9298275992726942973982) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412670172896167502018) (lf 88520081457164) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778333) (lf 7305604284502109274124) (lf 778333) (lf 778333)) (lf 3506491))))) (node (node (node (node (node (lf 1204357) (lf 3506497) (lf 1204357) (lf 1204357)) (node (lf 3624206375) (lf 9297933724652820332584) (lf 3624206375) (lf 3624206375)) (node (lf 1630279) (lf 1157515273583230988) (lf 1630279) (lf 1630279)) (node (lf 1056857) (lf 9224065668171392303116) (lf 1056857) (lf 1056857))) (node (node (lf 1812045835) (lf 1144052856904466556) (lf 1812045835) (lf 1812045835)) (node (lf 12684992677) (lf 8855337970971087274030) (lf 12684992677) (lf 12684992677)) (node (lf 14027432077) (lf 738678859909857306) (lf 14027432077) (lf 14027432077)) (node (lf 9150666052578913616040) (lf 7305793436785970806798) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1269907) (lf 9371765728147973521432) (lf 1269907) (lf 1269907)) (node (lf 1107989974287311014) (lf 8855419040162426601526) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 64327672045637) (lf 1157540566243360838) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775538391) (lf 6125057707475405668378) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 837756402579759250) (lf 9371900838335818137628) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8523341883) (lf 9372026966613175435342) (lf 8523341883) (lf 8523341883)) (node (lf 51133398278171) (lf 6125057697579801018376) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020102025498824769596) (lf 9002893904764476096550) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241189) (lf 8043618178033072422952) (lf 57727112241189) (lf 57727112241189)) (node (lf 7896134315035445444742) (lf 1157560353560641548) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2105553) (lf 7305793435686459179020) (lf 2105553) (lf 2105553))) (node (node (lf 112710479126669) (lf 7379454313390888255504) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719377) (lf 9150566940944269787182) (lf 3288719377) (lf 3288719377)) (node (lf 114912858267791) (lf 1157559254988521498) (lf 114912858267791) (lf 114912858267791)) (node (lf 7583948847) (lf 9076842997451894620174) (lf 7583948847) (lf 7583948847))) (node (node (lf 14295474309) (lf 6346391615862070296604) (lf 14295474309) (lf 14295474309)) (node (lf 12416639129) (lf 8043708259921224646714) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406084) (lf 1157560359734657128) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9150697582724241866934) (lf 7748515301152875118618) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121506572230797) (lf 7895963155152276619294) (lf 121506572230797) (lf 121506572230797)) (node (lf 516157) (lf 9372026973210245202010) (lf 516157) (lf 516157)) (node (lf 999920078253867162) (lf 7748515291257270468616) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1056893) (lf 9224471006431507546150) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13745036271621) (lf 3473785) (lf 13745036271621) (lf 13745036271621)) (node (lf 101716168319113) (lf 9150566937645734903848) (lf 101716168319113) (lf 101716168319113)) (node (lf 110514274869385) (lf 1157533965415399438) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876133) (lf 747675606019391502) (lf 1876133) (lf 1876133))) (node (node (lf 351306060776202250) (lf 8855364976076177129488) (lf 351306060776202250) (lf 351306060776202250)) (node (lf 16174686353) (lf 9371864822732938641460) (lf 16174686353) (lf 16174686353)) (node (lf 7583965201) (lf 1157559255659610148) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 945846087204503574) (lf 16846315731) (lf 16846315731))) (node (node (lf 47282624118807) (lf 7379454319987958022172) (lf 47282624118807) (lf 47282624118807)) (node (lf 8254873627) (lf 9372080998813587701818) (lf 8254873627) (lf 8254873627)) (node (lf 135804250415315) (lf 9076428662987640897544) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775325369) (lf 9224416956638909235226) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 105014032031887) (lf 7379535385880762466334) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548449) (lf 725156514947497992) (lf 1548449) (lf 1548449)) (node (lf 14832853197) (lf 9224416946743304585224) (lf 14832853197) (lf 14832853197)) (node (lf 3457297) (lf 8560235114981610897478) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110511187370119) (lf 878304192522305566) (lf 110511187370119) (lf 110511187370119)) (node (lf 11068316686594672459788) (lf 9372026947921477763116) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6107553869) (lf 107760797122582) (lf 6107553869) (lf 6107553869)) (node (lf 65978214719560) (lf 9224065669270903930894) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 44531361898509) (lf 6862900447727854010392) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702859460773) (lf 8855337975369133785142) (lf 134702859460773) (lf 134702859460773)) (node (lf 120410953392339) (lf 1157560355305472038) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040563618513108) (lf 1107993268392067094) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 50029725442059) (lf 7527109337371195686940) (lf 50029725442059) (lf 50029725442059)) (node (lf 8389107765) (lf 8043708269816829296716) (lf 8389107765) (lf 8389107765)) (node (lf 8120901717) (lf 882780298318888968) (lf 8120901717) (lf 8120901717)) (node (lf 140204713140467) (lf 7748524313849688014884) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 29140078370853) (lf 8043708244528061857822) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412128261) (lf 1044923633363648520) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523603999) (lf 747674506507763724) (lf 8523603999) (lf 8523603999)) (lf 3424553)))) (node (node (node (node (lf 1597587) (lf 3424585) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 9150368779262130241576) (lf 127005338443943) (lf 127005338443943)) (node (lf 5771952199) (lf 1157532865769537548) (lf 5771952199) (lf 5771952199)) (node (lf 1827037) (lf 7748371178268217606156) (lf 1827037) (lf 1827037))) (node (node (lf 221195) (lf 5829873768000938803216) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 7896134300734210031662) (lf 3288719399) (lf 3288719399)) (node (lf 14832738445) (lf 882794047985975322) (lf 14832738445) (lf 14832738445)) (node (lf 16174915757) (lf 9076680867865308987406) (lf 16174915757) (lf 16174915757))) (node (node (lf 12147957907) (lf 7822338305145354944536) (lf 12147957907) (lf 12147957907)) (node (lf 135252682399910) (lf 9298239977124063477814) (lf 135252682399910) (lf 135252682399910)) (node (lf 119311307530437) (lf 1157559257941311558) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204444672183) (lf 8560027925209495666714) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 981886983952621714) (lf 9150566931048665137180) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8523341871) (lf 9371927890719907987540) (lf 8523341871) (lf 8523341871)) (node (lf 67626341195803) (lf 8560027915313891016712) (lf 67626341195803) (lf 67626341195803)) (node (lf 2089087) (lf 8560181054193896308774) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (node (lf 89464347826477860678582280) (lf 9371783751342576058408) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1646665) (lf 725164211931660302) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 9076680866765797359628) (lf 1990885) (lf 1990885))) (node (node (lf 918820095555379332) (lf 6715425569931664982032) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7583703085) (lf 9298239972726016966702) (lf 7583703085) (lf 7583703085)) (node (lf 114363102445710) (lf 1157562553523453978) (lf 114363102445710) (lf 114363102445710)) (node (lf 7516831790) (lf 738675003700232214) (lf 7516831790) (lf 7516831790))) (node (node (lf 954848893111255172) (lf 6862900449926877265948) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 16711622837) (lf 8043744288718243676218) (lf 16711622837) (lf 16711622837)) (node (lf 48934106587159) (lf 1126035157578367094) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440393833) (lf 9224254827052323602458) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1302559) (lf 6862972508620426952734) (lf 1302559) (lf 1302559)) (node (lf 499761) (lf 9298276037806919712880) (lf 499761) (lf 499761)) (node (lf 1126021967331868826) (lf 9224254817156718952456) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105597) (lf 9002902928456405270596) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40133852209157) (lf 3391869) (lf 40133852209157) (lf 40133852209157)) (node (lf 6789194545579406164104) (lf 9372026945722454507560) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595147913) (lf 1157559254183215118) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 1044913185855029262) (lf 16577798375) (lf 16577798375))) (node (node (lf 113809185431687) (lf 9372026932528314974224) (lf 113809185431687) (lf 113809185431687)) (node (lf 475188) (lf 9150566944242804670516) (lf 475188) (lf 475188)) (node (lf 14027448465) (lf 882796797234806822) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867061) (lf 1125990074983677974) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10330573028833030774806) (lf 8043555121041219354652) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 138001394393243) (lf 9371873840927309676616) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804116164807) (lf 6051171642093026263048) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812229816) (lf 7231871364596804927524) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8191210140627843104910) (lf 8043618172535514284062) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105529) (lf 141296371154952) (lf 2105529) (lf 2105529)) (node (lf 16980353237) (lf 5682236762817187397644) (lf 16980353237) (lf 16980353237)) (node (lf 3408153) (lf 9076843028238220197958) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110512261111941) (lf 981891932693938220) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879686285) (lf 9150395804158429397038) (lf 11879686285) (lf 11879686285)) (node (lf 6040436812) (lf 115459526115350) (lf 6040436812) (lf 6040436812)) (node (lf 132506789404841) (lf 7748371179367729233934) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 82209907429036952849072140) (lf 8043492068447412797464) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655847) (lf 7896134305132256542774) (lf 3825655847) (lf 3825655847)) (node (lf 120410953375891) (lf 891820487016497220) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298262528114529304756) (lf 1107994367903711254) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 50031738740763) (lf 8855274910680699322396) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107381) (lf 9372026965513663807564) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 1098953083653898248) (lf 8120901657) (lf 8120901657)) (node (lf 138005018534075) (lf 9224263839749136498724) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 28589986979844) (lf 8043735266125826129950) (lf 28589986979844) (lf 28589986979844)) (node (lf 46184320770052) (lf 1107974028146950152) (lf 46184320770052) (lf 46184320770052)) (node (lf 14967070879) (lf 1044912086343401484) (lf 14967070879) (lf 14967070879)) (lf 3391789)))) (node (node (node (node (lf 2483101701) (lf 3440973) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 9297969753449839362088) (lf 127005875364007) (lf 127005875364007)) (node (lf 113812943986823) (lf 1157540562351046668) (lf 113812943986823) (lf 113812943986823)) (node (lf 1826977) (lf 9224110704167666089996) (lf 1826977) (lf 1826977))) (node (node (lf 42332338626565) (lf 9371648630159615164432) (lf 42332338626565) (lf 42332338626565)) (node (lf 11879702671) (lf 9298086850338686091310) (lf 11879702671) (lf 11879702671)) (node (lf 5436465167) (lf 1157540563290570778) (lf 5436465167) (lf 5436465167)) (node (lf 16980222125) (lf 9002902898769591320590) (lf 16980222125) (lf 16980222125))) (node (node (lf 14295670931) (lf 9371909843336049639448) (lf 14295670931) (lf 14295670931)) (node (lf 3825639465) (lf 8043681238323460374586) (lf 3825639465) (lf 3825639465)) (node (lf 14832804051) (lf 1157562556476244038) (lf 14832804051) (lf 14832804051)) (node (lf 135805995245751) (lf 7231871359099246788634) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10478020867438799962124) (lf 9372026939125384740892) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819325087) (lf 9298140915524447191126) (lf 12819325087) (lf 12819325087)) (node (lf 8255135771) (lf 7231871349203642138632) (lf 8255135771) (lf 8255135771)) (node (lf 140204578889951) (lf 8560235097389424853030) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402149) (lf 9150485872852442087464) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 747675606019481614) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990851) (lf 9002902897670079692812) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 8043618164838932889616) (lf 1171471) (lf 1171471)) (node (lf 11879702701) (lf 9372080992216517935150) (lf 11879702701) (lf 11879702701)) (node (lf 5436465229) (lf 882795697723179044) (lf 5436465229) (lf 5436465229)) (node (lf 13577380161131920359472) (lf 945840589646282774) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 954862087519273092) (lf 7822131141761518780444) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 9150418326558640242840) (lf 9150566947541339553850) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 65426781003847) (lf 5682227753418909384712) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950943288) (lf 9076689881661633511450) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 34636696870927) (lf 7896017198347805163550) (lf 34636696870927) (lf 34636696870927)) (node (lf 96718788214909369626001440) (lf 88520082333708) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869853) (lf 9076689871766028861448) (lf 6241869853) (lf 6241869853)) (node (lf 3424517) (lf 9002956971651933814852) (lf 3424517) (lf 3424517)))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 7600842279266732589100) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119310502109321) (lf 88521021014038) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 6051225688587089690638) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124955783) (lf 6715317487938654404632) (lf 113810124955783) (lf 113810124955783)) (node (lf 4094074917) (lf 9298276004821570879540) (lf 4094074917) (lf 4094074917)) (node (lf 16174948553) (lf 1157533967026012198) (lf 16174948553) (lf 16174948553)) (node (lf 68177774944308) (lf 1044926379994693654) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 14563877001) (lf 8043564128240474112028) (lf 14563877001) (lf 14563877001)) (node (lf 16845856923) (lf 9371909869724328706120) (lf 16845856923) (lf 16845856923)) (node (lf 1108007568621101266) (lf 7748272096877392019464) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827377979483) (lf 9002758795676143108132) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270365) (lf 9371783745845017919518) (lf 270365) (lf 270365)) (node (lf 9445588753034933305504) (lf 747686057956655112) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087639) (lf 7305550241306580729868) (lf 6376087639) (lf 6376087639)) (node (lf 3522841) (lf 9003056058540317540434) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110512261243017) (lf 981891933365026870) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417381) (lf 7822239238048180518958) (lf 1417381) (lf 1417381)) (node (lf 6040436746) (lf 134151224066070) (lf 6040436746) (lf 6040436746)) (node (lf 136905372803241) (lf 9224110705267177717774) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 97316511015053) (lf 7895963151853741735960) (lf 97316511015053) (lf 97316511015053)) (node (lf 3691307031) (lf 9298086854736732602422) (lf 3691307031) (lf 3691307031)) (node (lf 8929206032956583854226) (lf 1044942876494856260) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69827109511223) (lf 1108000964973576214) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 405355854179819530) (lf 8043681221830785957916) (lf 405355854179819530) (lf 405355854179819530)) (node (lf 12685058221) (lf 8855401038958056620110) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 6125012661583527231496) (lf 14564384921) (lf 14564384921)) (node (lf 1135045111048782010) (lf 9003056033251550101540) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 125906229502117) (lf 9298140884738121613342) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713432342661) (lf 725157614727577612) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587343) (lf 6051225687487578062860) (lf 17114587343) (lf 17114587343)) (lf 3359023)))) (node (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981128999046) (lf 8855256902879259574312) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 118211393151111) (lf 1157552656979132428) (lf 118211393151111) (lf 118211393151111)) (node (lf 1810593) (lf 8560036924712169029644) (lf 1810593) (lf 1810593))) (node (node (lf 42333143932933) (lf 7526983229984559317008) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819226767) (lf 8855401021365870575662) (lf 12819226767) (lf 12819226767)) (node (lf 6375989263) (lf 1157552657918656538) (lf 6375989263) (lf 6375989263)) (node (lf 138554572898476) (lf 9002956941965119864846) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 12147957893) (lf 9372026936926361485336) (lf 12147957893) (lf 12147957893)) (node (lf 8120639529) (lf 9371846811632964010042) (lf 8120639529) (lf 8120639529)) (node (lf 14564368581) (lf 1157560358258262098) (lf 14564368581) (lf 14564368581)) (node (lf 135805189939383) (lf 9002758790178584969242) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10478164998020239958028) (lf 6715371534432717832222) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 17114325175) (lf 9372062999808240975958) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066907) (lf 9002758780282980319240) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153061709118423230) (lf 9003056034351061729318) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160359) (lf 9150512894450206359592) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485861384) (lf 882794047180668942) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241477) (lf 9076842996352382992396) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789794827) (lf 8043681215233716191248) (lf 43432789794827) (lf 43432789794827)) (node (lf 11879686313) (lf 8043618184630142189620) (lf 11879686313) (lf 11879686313)) (node (lf 7583965261) (lf 945846092506480676) (lf 7583965261) (lf 7583965261)) (node (lf 16846332147) (lf 1125984577425457174) (lf 16846332147) (lf 16846332147))) (node (node (lf 47832447049751) (lf 9150296715071022415900) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624059232283) (lf 9298239979323086733370) (lf 67624059232283) (lf 67624059232283)) (node (lf 65427317907479) (lf 7305541231908302716936) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775554793) (lf 9076743924857162055706) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 52228882882575) (lf 7600878300367170224158) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564833) (lf 141302814277665) (lf 1564833) (lf 1564833)) (node (lf 8389369933) (lf 9076743914961557405704) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 9076843027138708570180) (lf 3547567) (lf 3547567)))) (node (node (node (lf 84122371432583) (lf 3539327) (lf 84122371432583) (lf 84122371432583)) (node (lf 1425580) (lf 8043708252224643252268) (lf 1425580) (lf 1425580)) (node (lf 8560262142083443769540) (lf 91270269943830) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642313) (lf 7748326143371455447054) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927837191354318991) (lf 8043483061248158040088) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416622757) (lf 8043618185729653817398) (lf 12416622757) (lf 12416622757)) (node (lf 50033618231379) (lf 1157552658723962918) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028053) (lf 891820483057057814) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269787) (lf 7896026204447548293148) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 9372026963314640552008) (lf 4094124061) (lf 4094124061)) (node (lf 5973401685) (lf 9224011622776840503304) (lf 5973401685) (lf 5973401685)) (node (lf 69277555056730) (lf 7748515306650433257508) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 1319069) (lf 9371846796239801221150) (lf 1319069) (lf 1319069)) (node (lf 1613893) (lf 891801246032773128) (lf 1613893) (lf 1613893)) (node (lf 6376054863) (lf 9076437672385918910476) (lf 6376054863) (lf 6376054863)) (node (lf 3490077) (lf 9224480037820018114642) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7379454317793297612932) (lf 954875284275494988) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318390243469) (lf 9297978763947629002798) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167947789) (lf 141303753916438) (lf 5167947789) (lf 5167947789)) (node (lf 9150666052579048063144) (lf 8560036925811680657422) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 114908697043081) (lf 7896017195049270280216) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407757334) (lf 8855401025763917086774) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327403610195) (lf 1107993271278157892) (lf 64327403610195) (lf 64327403610195)) (node (lf 69277286588470) (lf 1126027458379579414) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 102814874558611) (lf 7896134290838605381660) (lf 102814874558611) (lf 102814874558611)) (node (lf 16980091053) (lf 9298140911126400680014) (lf 16980091053) (lf 16980091053)) (node (lf 14564270233) (lf 8559982879317617229832) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025499227619420) (lf 9224480012531250675748) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1368103) (lf 9372062969021915398174) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 141296639590412) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 778329) (lf 7748326142271943819276) (lf 778329) (lf 778329)) (lf 3522875))))))
set_option maxRecDepth 524288 in
private def p42009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c443d88b130cbe2bac3308a230f5e2c543d183cf0d361a648388abb0d9e0d9c87483df07e62bec2b385bb0f0e214c3dc881d0a1943a63d687b116261ecc588865f15d61984511865d0c4e188c30e852708ca01bc03b8137026602ac57643438f5a1ecc58887b11626197c57586611446197443c87af0c4e188c321869b0d3211e4874845f06862b8e3d887af07a60f3c31c86e90cb207cc12843438f5a1ec458987b31622197c57586611446189c32e862308ca01dc483856f064201d445a84c7056a076c02286cb0f5e2c543d1861d07aa0f2487586dd15760d9c0a987cf0fa21ed43dc884f0f8a200c3c3878101e60edc2e185b501220d0c4b18b0b15c606040d650eb8f5a1ec4589856f06421ecc58884c7056a076c365865f0f5e2c5457d85bb02a61f3c3e887b50f72206c3e2850d01e600741f650e98f661ebc32186990d361eb458887b11626197c5758661144619743d186230c3a18541e983cf07be0fcc37386f115f61af435f81f30b4a09645858075088e22d42a981db098e419458250e79a52164468c50e585d21ba2871c46504b22bac02b8a22a1c333f486cccc72147007c1f649c5938a428c68787ad10f2189c3118011004a00cc5f68cfd08c210d457550a382124362576c61d07aa0f2485149c58f5a18741ea83c915da27144b190a3820e06b24e2c7ad0c2a0f541e090a315c6041c6538163039a2712851c7ad0c2a0f541e08107194e435463d81cd19c6271432c81b104420a746274aed8f5a21e400890a318461eb430e83c907aa06b44b1862707a600940198105116a026c2488aeca147057c3d687af162a2f043d190a312c6170c1b690df8336436e3ef87bd10ae1e1a851c7ad0342308c86d90dd0232428c48350dd8f5a21e400850a398461eb431383d507a60f3c012803117da041486b88b500a2288c127829d2145436e01d803f21ad436663d8d1b0f5a188c30a8d0f0aaa14e458250d7989e1eb431383d507a62fb408180e5116943561e483c11ffa0d62865c6c72195434e0468472a1a3089c52750cf8936345a866c1270311432e3d787ad0ee2168c7fe50c985ee0822863c10b0021431633b8752a1870afc0f9824e92a3430c1b0835d12a1430e4a6836b12e543063d485610bae183285fc3db085942a626890a8a11b42340cf50bd8c2a12ca85dc3c10c2a073a85cc115002105fe0bf8010a16f184425850b58c7e1012845c60d21161432859c3dd0aa942c632681faa1530fcc230509b87b217ac854909aa15f185430b83d6a15b1b0c18450ab87e6173424850a98b8a171c202480190020eda84dc4cb213618aa853c6450805429608381869363429405e80bb136142964ec80b91509428e12782590ca60882850c3d90805427e10682a2a13b07cc12c50598e4a416439186370d8a004420d8554a137110c256509987b6105c0085097820e04b2392c7250c661ca284ac7bf105d424e1058304a1231ee4421508d8c1a1f644288824a0cb16c48464a5da0ca065a133c3b704ce200452dc8510fdd14d652d8a5d0f5214d2846c5d72119423e0ef85d5015606b2846c55f09be1834284908b904a4226428881a90571ef4415860c90b7217442d50878b263dd2842c2570082118a82fc04120bd420e65d8cb707ad420631f8402a0ff1494175507d8cf21a7283dc67b0ea5301e6038c0507ad41e61c98262a0ef078482d862307ad41d63618638a0e71afc31c507183e641be1bb82eaa0db18ec31c506b86ee0afc1eb50698af21344833c3f308c941963ef83b70f7a201a831c1dd03c22382830c041002108ce16f823303f541261ec9048a0bf1964110505d8afa416a2bfc1e10afe057282dc1e102b9416631a86570caa010c008505784ee098282ac36d209d414e32686388a6b14d4297860ca0a30424008442587b61092827c7a70b860edc0cf8801209b21443ec504b876e20dc41c8804a093146c27b504784fa02b2822c3d9088a1092821c2750159410642e881e970b19543934a2b8f661ebc3d68b8b0d4a2e12514c62707aa0f4c0548100944b1ecc3d88a2b144a197c514500b8d8a402a81fc03701b540f60d78178a0631ecc3d89030a07706c40bc5039804e07e281bc53b18d940d60148010a0671ecc3d886630cca2c32818c6630cca2e6a817c61d0c2a169a808c53708213ff63d787ad1ffa1dd43b886c3202140b613a81fca057007c0f85029803607c2808d011204f0ce416850258672400a80dc7b30f5e406a7fec61d0c2a3ff42d34af38d521a9457950238d9e0b3a810c6d309c5407e12d869aa03b00c40fe501b84ee1a6a80cc7b30f621eb45898b0d0d462bd280bc4450cf9405600e83f0a0270a441044ffd83fe1ebc3d686c70ee60ce47fe900b05a2404617c9004a01f089c103500d805e0042805c7b10f5a0f3c1e083050e453ff63638ffca01318b43d987b10c4e188c32884610d0d401e0188010a00b0bdc63f500385f20b427ffc1091ffd400616d82ce9ffb3ff431687b30f5e189c30e83d5079e0f240848ff90d3609dc13e82eb035a12447ffc0330a3604d27fec62d1ff71ecc3d786989ff31ec43d7851d0dcd3fde07a803701b93fd637d8ab49fe71be45c44ff1811e3fbe24d84769fdb00fc0084feb8f621eb42a787209fd300dc0084fe78aaa1c827f2c7b30f6219943318ad09fc70f4c1e7820b04a1) (q (ReplayFast.packedGroup 6 0xf241e0803920ed442632f86f119f6441e21a8d0aa20b1ecc3d886230c4e118434287ad16c6248452980570de1440e3d987b10d0a1eb45d8891f149e2d7c332805717d140168028ce6a2031ec43d7811502261baa842c63d0f661ec43d789630cfa04a484250ff8f661ec4313862307a60f3c12784610ca619f2483c525120d43f61e783c1061143ee1ac8262a0ff0f3c1e4907ea1f3116420050f78f661ec432982410cfd43d617b828ea1e70a7410e47cb8f7e1f2a878c05117d143be1908342a1d7045c00850858c661ba280ec56f02a54026313862307a60f3c034908496e3192c174901c96df189c1ea83d300ea04125b6c7af0f5a0be4698877306ae3ff25a4c6410f661ec432982370cfd2c1617c828e958f022423941f796262c143d787b30f5a1ec45b88b7316de189c311861d03ee1b345b68ac71ff618b4317863b0c8a149c804872f0cbe2d2422f8feb07d23402804cc1f198a33ec00d83f0958f1ebc3d982770d3d07de5638b050f5e1ecc34f87ad0f622dc45b7900903ee1a62563cb050f5e1ecc34f87ad0f622dc45b98b6f158e2c4c36782772011438e0838010a013308c6638ffb003618ec3228d2519fa197c1f64b138f661ebc321869896231f6442887ce96171eec41b4b058f5e1ecc13e869e8d0f1ecc3d8867f00ee19f2342c6870c5a1a12378cbe117ba10cc5f446eb8de218bc3754afb87a60f3c128825715d7009c7f44abb8f661ec40fb81f30d0d288e087801092c71ecc3d887af0c7a1b9c319867c920f192443cc033080920360888010887703cc1a1c7c50f721f440a9428f8f5a1ec458987af162a21e4313862306860a3c322863b0c86349436686cf15f62aec08b812b08762fa44068aeb08be22d601d8010901b1ebc3d68b15051e191431186430c3a1ec4589863b068634943668afb0d9e2aec09489630b860db43d1862f0c5a1c8c69387310e662efc09189070876054c3e787b5109e1e143ec819b0fa61eec40887d10f72209c29387b31622130c21e860d0a7a163c58284e7161510ee3d687af162a1ec4589828f0c760d0c3218d250d9a2bec3678abb0c8a188c09189070c8e189c1e983cf008a438a147c7ad0f622c4c3d987af0c46187430a8699051e10ec2b085670ad615bc5828afb15d6241c1f9852702461ba435e855688770a3c3d987af0d320d0c3d687b116262c543d186230c3a185445a86cb0d9a1b3c57d8abb0a4e048c09483df07e6241c4b18aeb03b2170c1b6843b0f6a1f64427819b0f0a057c2d38597161510ee3d687b31622130c3d88b13064207643d186230c2a1f3c4068841029e10ec39d85410de6155c58248b586861eb43d88b130f662c443d78b150f46189c1ea83d32012258c0eb85c306da2a043c383b3063e0c8442788571446241c3da87bd10661f7c35b819f0986131c0488aeb116a01dc08250098f661ebc34c869b06861eb43d88b1316221e8c804873d1082210c42487b50f721ef442788350faa43ac48381d902a6011487088b521db0ad426386b6a1d71ebc3d68b150f46047408d8afb157616ec86bc3670f0d4026190831b120e046c55d4a8186da170c39e8787108f2104305c851109d0a3e3d687b116260a3c511831f09ba1ecc3d786990d360d0c58a87a321ae2bec540884721d61cf43678abb0c16402487088b500a2048c48350e18c4e0f541e990e0a0131ecc3d88be90a36402433f460b8f5a1ecc58882b30f622c4c18f83430f46011411887e70fd21ee43dd88350fa61adc30584c3098e054c57588b500e6241a875c7a30f5e1eb458a87b116260d0c26e828f14460c7c86b8a8115f61ecc58882b30d3221e431386230c0a15842b586b7160a2bac41a84e907e61ee431c87e7083208c40228460908f1eb43d98b1105661ec4589831f0f5e1a6434d83430f46189c1ea83d31086211c3dc87bb106a1fa435b8231098e011445a90e18152041286bc6cd0ace16ec39e850b21122102540c28f0f661ebc34c84790d3609941a187ad15f62a0428d8cfb177b007c1f84a818f5a2bec0f287b11626288c18f84790f5e2c543d986230cfe193c32886870c6610bc1f990a9008a2a0416986cf0dd24382540c7ad15f61ec458987af162a2aec1f48d01177a3fe4091812919fa241c4b1873102a6170c1b687cf0f6a1f64814819e851f0a3c4e2c6c11ff10a3e3d690d70f661ebc34d83cf21da1eb43d88b1315d615ac3d98b1109861ebc34c869b06862c543d183d307821b3c1b3831b1a4a1cf433e86531082210c67187b50f72213c41a87870d6e170c14782b512c62a0445a80ab054603344e250d78f661ebc34c869b0f5a1ec45898b1510f20f3c875907115761b3c3d987af0d360f4c1e7901b04fa2714611806921ae00f412750eda0e22aea875c7b10f5e189c31186c10dce18e41f9867115c6117a1a1c7ad0f662c443d88b130cc2288c32e83d3079e43ac1a190dda03609621a1c7ad0f622c4c3d98b110cc2288c1a1865f21ba2baa875c3430f5a1ecc58887b11626197c57586611446197431386230c8a119486ec06900de042486e50e9908a214a1a1c3430f5a1ecc58887b11626197c5758661144619743d78b150f46189c311861d079e0f2487486450c8e149c23282eb15f6011403b8abb0d9a159c2dd890706ce0c6c5e0878710b2054c3ebc7bf0fad43a61a187ad0f66) (ReplayFast.packedGroup 6 0xf0423081030a6a0abc4c58bed1a4a313c67e84391036230412b820d217a07444d8498b8f661ebc442c6430d3514d631383d307aa03b408180d70c46047c89b84fb079e1a5482d853490371ecc3d6881b0cbe447a40dc7b30f5a446c5af45358c46189c230800b000a1ecc3d881330a6a1a1455d90fe8a6b188c31384610f5a243425c9103221223041d88a3889730f4c1e7909c8763198487840ed8016001408f86cd01ae44dc27d87b30f621eb4313862307aa0f4c1e783c9078202dc01b803d08c241dc097813301da04141d890c322061a1488488c1147219845f4805112190ec6311862708c21ecc3d787ad07a60f3c157869b04ae190c323910317da338c6639109044a28e2076c3d307820f241e790770c46189c23087ad012202ac05382af121a095c88191091182131c07642af8f661ebc25c40ed83b6159c36687b30f5a0c8415780ed01de014c15a8b5e855f076c2dd87b10f46188c30a87c30f8a1f1c3da87b90f76206c42787d11052142c3c38153029e13741b580530aaa14d208fc0d7226e16ec27d87b30f621eb45d89065023e24842b483b1000a002c09781331316451404880ab014e068453588d1055e22143d887ad0f46189c30a83d5217612b44ff8b890bca02ec30680ef229a20a24cdc5091045221600587b10f5a22143d987af079e00dc01e910515f6430c25cc63b0d350ec63d687b10f662ec489b86270c2a0ec48a2899b0972131c5c488d101ea12b28a2c6270c3a1242874c60d173f1f44422882687631eb43d889210f662ec427d87af0c4e188c1ea83d308c244145b184c31336041446880530de218ec4b1869b21fe2fb455d83b093371ec43d68885012200ac4cd80110226440456c86d32289266e3d687b1124215a483285bb09f61e8c30e8615133604bc1b68107021205f484685a7173e175c5d5411f8f621eb444290e90da62b64087811f228e00428a6c7bb0f8d451e1e983cf07920f0483b87ad0f62452c4ff86270c2a00dc8a384ad1711452e311861507aa0f3c1e0905b229300dc0e851478f5a1ec43d98bb100be00dc033806511a22d8c52986850176198c626513d8c2a0f541e081cca1d31ec43d680d7227a266c1b69065110a16ec27d87af0f46187430a83c907821e1c42b87bd0fbe066c0af9147021e047c00890e90c861b9c35f86c106b216a45a281691755451e3d887af0f5a189c31186eb19fa343c8a28135004a11845f6843516c5451668787b10f5a04240be8d1b18f614e45cf513d8f621eb4442810d0232446408d8ad90da60044874cd0f19fa189c31190e900ce1182874c7b30f621eb45b1843508662fb469280650d0941963d887ad03ae07644cd89212232046c5e083b18da62b6206bd13709f61ec43d6862707aa0f4c1ec80330c8a123420183b101ae07640ed892111a201cc08240d78f621eb41d8803307b213ec32284030c460f3c06b855f0ad22e7c490817d20b6176603380108a1321743f0417d8c461854084855481af1ec43d683b10f662ec489b803307be0f642dd87a30c4e1854832913d01ae451430640d7a26e0f641ef80330762419427d8645080614243d887ad0c4e185408380d7175605f44ff85e5228505f60838623079e05f4008812f00ce416a06bc7b10f5a189c30a85d90bba2e244ff84ad01ae0042284c5bb0f621eb43d1861d0c2a451c5d585a70b5613743aa85090f0a43a440e51478f621eb430a83d5078217740e689fea28b12e48a1c4ab1711450608483590b4e1dc289ec5bb0f621eb43d186230c3a185441287b51036213c284878509ba1d542d28bab09be15545cf50658f621eb42dd87a30c4618541e4836d06c20dac4cd8b4514d6423c0c0817b02fe2eac4ff85dd131618348328825173e1ed440d850909ba15524c5c7ad0f621ecc5d886270c2a12e42638b8911a2033c25643b180660f6427d8645080644dc24683df08f216ec3d887af0f46189c3118615079e0f0436685670a1a206c40e87b50f721f3c412884110a61e1c1d683b106da1cf439c865d0de6118c0228153227a1b9c360855313161be4184828e93171eb44c59119122d44f63d18d0f1846022423984950932183289bc4fb226e44ee1ec9138a26f44ec3d787b30d3e2c4c0fb8ffb0c7644dc366913d19f944fe68787ad0c4618540848d1b0aaa31ec29c8b56a27b1ebc3d9869f04fa11fc61151378c4e188c22f87b10f5a0f3c89b8b6319fa33ec33186d314a641c456c513b962607dc27d87b30f621eb4313862311062ec4366913919fa0f845af845f0c763fea89cc64510f142d601990b4a26f1ec43d686270c460f7c1f0845f16c544d60a98b11033d44ce3d887af0c6218dc3735131868e0b42897c2fb051d44b63d887ad0caa1c8a895c025002144a61e783c10609241e1ec8906a20f1bc421c9106a1cb188c31384610f661ec43d7863d0d0a19f487f863321c9449e37486e7224b04ac87551238022041c2d45121823e004288fc665149d447632581faa237198451c51198f621ebc08e811b0dd52436313862308ca1ecc3d887ad123e2484884890ca22f01545f451158f5e1eb43d88bb50f662ecc313862308ca2d9432f805317d1444e3d787ad0f622ed43d98bb30c4e188c230908522122d92888c6f91739443e3d887af0f5a2ed437c8ba0a21b1ec43d786e902521b9a885c3d3079e))) (q (ReplayFast.packedGroup 6 0x261e5c8812915a92486313862307a60f3c12b84632205244e3d987ad0c4618541e783c10ab60c345ce813d051d01a63d687b3021a247c311861507aa0f040e889fb124204ec5ce841f0ab61bcc3d687b10f662ec4086891f064215bc0ec80910f5e2ecc3d180d700d201144898b9092f3190c7fc49218f5a1ec43d98bb1021a247c190856f03b202443d78bb30f46187430a814f122a1f3c36587b50fb2213c18a8783132e1d540d085ab18b2245e2cb8ba69227054c34387cf0d9e244a20fc7b30f5a189c1ea83d3083e00ec20d8b8702062d7c467805301762f2a48ac7ad0f621ecc5d8810d123e0c842b781d901221ebc5d98c7b029e1b3436787cf1722244e56a87b502521f6418a8996921b220c00848c18f5e1eb43d98bb30f622ec436686cf1722048c56a410d87a60f3c1e483c120ee008c04887b30f5a1ebc5d988830f622ec4086801100ca019c8a5805f006e293c342881b13f6233c18f8bbf18ea313415881bd0362415464f81a1132d04361ea87af0f5a1ecc5d987b117621e8c30e86150782041c0848111021e04340e68b9115aa1bac4cb89fb0b761b341b38bc1062a329c3ef81650f7a2e9c42b85a90eaa1e0a43ec7a3109e1e1a343c3210e72054c095c849023f20b43ea40d78f661ec43138623023e118406b863b0d0a0abc13b90fe81af188c313811f08c2035c03487b30f621eb430e83d507a603b443e8b5f16c62d4429381090d0e2efc69286cf158a04a4091812b12f22434190891314720acc1d888c1020a040c04890550022032c06689df071a2a32489c11f01da188c31384610f5a1ec45b180d70d0e34943678ac50f661ebc1e983cf04b212e4468c6470d351a1e30e811f01ae188c3d680690c4e11840768b510a4e04243d88b6310fa1ecc3d783d3079e206c12c82570062191c34386990d36438425c828911822b143678c2301ca1bc462746878c8e1ec43d68b6310361ecc3d7891517d9047e3d987b10f5a189c31183d507a60f3c1ec80330c8a047c231840108061234082868717622d8c468873714a6095c4898be10f621eb431386150936450a489c7b10f5a014c49081112216004239bc663222d1a1e31386150956035c08f86270c46118c322803307b2100c1e983d50802123408287370f661ebc3d683cf0d0e096446689130936343c48ac6cf122e2b12489c7b30f5a197c467849b0f661eb46878be10d9e014c56a8123123d233624d8d0a8e6f1ecc3d68b4f170e232c32f8be91a4a014c367891302462b2a343c6270c46118c3d6881b1a162fa424d8b4f14820154465411f8c8a1ecc3d883d3079e047c33e86850ca6406c127411f8c8a01a43d887ad0c46047c3438b928de300f4008411f8cba01a43d987ad0f46189c31183d507a60f3c08f86f103ee1234854810517222e3446684c7056a1adc41a87b9108624544c383210e6d261e3d186230c2a1cec379855a922b1eb431183cf0ade1cde82d89148de3191423c8ffa862b0db40cf411f80d2035c18a865d0c8a188c08f8687a1523fea08fc52907b21ecc3d787ad0f46189c30e861507aa0f4c5c89139091a041446681db098e0ad435b8833106e1ed43dd87d91052047c5c783eb0b4a169c3b9815f0302261c2e1836d03350fae08484f4862b197432287b30f621ebc3d687a30c4618cc33f86990d3642a48708b91119a131c15a86b7106620d43da87b9109e210c18a83eb17190c563d687a30c4618541e786870aa61bcc38b9071051e2b3418a86cf0e6d1a1e3d687a3079e13b45c790710b6a2b342b0c6cf21ad0fae3d687a3079e15848388acd0d9e0c6c39e411f8b6a430206bc0690f661ec43d787ad0f46189c311861d0c2a0f541e98b130c86035c1ec80330a4a12342018b9117261b9c08284630d7a1afc36088cd0cba154c2d281db098e0ad435b8b8d171e20dc2da87bb1052430206bc7b10f5a189c311846121ca03b406b8b6281db441c3788cf1086e33ea06bd0e50c8601a41e983cf21ba188c313846121ca2c4c23c881b19f62fa400c83ea80d31ec43d787ad0c4e188c30a84fb01ae047c366806901da118434386430dd61b9c872898b0d7a1b0425c85531036342c67d8be91a4e346421a853716ad1a1e311862708c21ecc3d683d3079e2fb467e8d0f086a2d7c89f8687136228e412c89ff8c7643fa4d8c7b30f62088c33086851a491a1e3d6887d200d03b6034811f0ace1b3406b913709f61eb43138623004a03b422f86871a4a33f4687843310fa44fc008491783e61a6a29acce3079e0f0429a8c7a8d0f00943d887af07a60f3c32186eb22661b9c174898b0c661af43438251122e01ec514829d21fa088248bc02514451a1e0128a2300fd03b602287b10f5e1eb43d186230c2a0f3c1e0865d0c7643dc07686e70c661af43608687060e154c1478315200a1cf437c8849122e258e3de81d90faa054a076c63b21ee11e467e80ed0c9e27fa076c7b30f6219f433f842f04964362034c11f0d9a035c27d87b30f6203b401c89b10c76258c4ff864f00d219f24ffcce318f60f3c1e0830d1a560bf414749638f661ec43d786e712c618cc034c0690cfd26c601c86270c460f3c1e0845f1362206c63a853519bd26c601c800b000a0f4c1e783c100ca094409982e918f6338c29ac30521e903b6076811f0d9a035c3d686270c4618541ea83d3079e) (q (ReplayFast.packedGroup 6 0xa3c5338acd0d821a547fc40eb8f9e1eb43d987b1176203ac48f810d0ace15ac5c88b5f02221ecc3d6888307a60f3c1e483c120ee04842ec426780e201cc40d410d8f5a1ec43d98bb106361ebc5d986cf0f46210439c86f30f9e03ac086891e822b2e7437c828e821b1ebc3d687b317661ec45d886cf05a6220c1e983cf07920f0483b8c7b004a1bac28e8111159a0044147910b060903ae18d81d70ade053a034c7af0f5a1ecc5d987b117620244086891f03b215bc1908115124204543d787ad0f662ecc3d88bb101d62b54367802b00d2220c008910118f504563d787ad0f662ecc3d88bb101d62b543678a3913f6043448f83210ade02443d183cf078204e414783090de61ce442087b50fb2099c4cb81a10229099e0ec85c3062904563d687b10f662ec4086891f064215bc3d187af176603ac56a86cf147227ec09c828f079e0f0418486f30e7221043da884f06ce00ac0348883079200448808115194e2e442dd87830eaa0d1c3de422d993e1cbc65540eb81d61ecc3d883cf0792099c1168b490ca62aec175422d84ce00ac1e783c90f7608b4175864d10f908b603480eb0f661eb41338627055e188c11684630cb2087c3dd8a3913f61ec45d8810d123e0c842b781d90f5e2ecc3d183cf07821b2c32483090de61af439087390dce104c42183f3170e1ee40fb85e5096e209c489422d8f7601141168b510c92099c48ac02b10fb09d40fc47bb84ce0abc07580690c4e188c232845f008a196410f822d0d961eea3f4c1d922691eee3d687b10f662ec4086891f0ade07643d183cf07821a1c3798308845b1eb43d98267149e03ac0ff87b11762043448f83210ade07641e783c905d607940a987d304ea1eec53387e9055608b2157c02b00d2043403f910284cf1eb43d983cf10fa41c453383c905d6079451c89fb021a247c3d78bb3171a2e442dd891504ce0aba5c6c7ad0f6600ac034888321d521f611182d30f5a1ecc51c89fb0f622ec4086891f064215bc0ec87af17661e8c1e983cf07821b2c1748b51171a04e414783090de61af439c8687108201143da82590c7a44344cb85c306da21f25c6cc5d18d22d5e00f81ee96a31eb43d98a3913f6043448f87b10f5e0f3c1e0864920fe2ac437386bd06120a3c09c8acd8f5a1ec43d98bb10c46185463f855722212ac63d887af0a321b0437342678f5e1eb43d98bb306d628e44fd80eb0f622ec4086891f0642076404887a304162ac41c682a504cd2b1642287d0957718f433f4a6b8056438a51cc0690f5a1ecc441802b0022041c89e49df80560042490c9970b860c54588814e8fdf200c1db47bd86b22d02075c02b00d21eb43d9810d123e220c07580110f661eb430a83d5079e0f0408389de855f04e4147426b879e0f2417540eb8f5a1ecc086891f0f622ec40758a3904d61fbc4288a6a81d70f0407580690f661eb430a83d503a227ec3d88bb1021a247c190856f03b2220c3d180450046054400887cf0fa21ed43dc87ef100609ac3de8921076e09f415749b18c7e19f2490c7af0f5a1ecc5d9836d06ce265c0898ad48f7b0f3c1e0838913610abe3d687b314ce0f4c1e782ab149e0abc12840eb80d21ef43d687b10f662ec4086891f064215bc0ec809107a60f3c05b8921008a008c07a8151119e01e403d87d1089e1ee412887c504ea03ac1568a66924328e4566892094d70c842b781d90f9e053a490cbcf18c21ecc3d683d3079e31d412b8229149d1ef603487ad0f621ecc5d8810d123e0c842b781d90f5e2ecc44187a312420114011815100221f543de884914d6197439e86cd0d9e2e4408b8ad494d71eb43d887b31762043448f83210ade0764490804502a21f3c3da87ef18c20f4c1e78c7504d609448688c5c84d71eb43d980910f5e2ecc0f2827514ce0dac1354921878224841e982a314d52486630810d15760a34562892114722b36320901a958b01a4086802301ea01e4111820495771eb43d98ab114d602dc3d687b10f662ec4086891f064215bc0ec8091008a03d40a888cf0fa20a9c3dc87c501d529ae51c827504bd28e65e78c610f661eb41e983cf049e31741128a4e922716fc306441f801600143d987ad0f6218541ea83d3079e0f0401f804103a2095c12789fb0ca2190420f867d173a426409d8b87017630b20dec00b000a1ecc3d6861507aa0f0484c803f170e2f2c0e880bb13f501a63d687b10f662ec4086891f064215bc04887af1766220c1e783c900d20ebc1b6836706d6265c56a8a67034204a484780a503ee233c260843b008a014c0288b5f149e402486181f3216a19cc02090fe80d31eb43d887b31762043448f83210ade02443d78bb30f460f5403486030b8616ec2df8997172207dc0d081290156029c56a8a67119e1b3c1568913217627ec0de873d0cba10ec029805116be4024527443b83b210ea511c7d1108a1f120dec1d9108621243dc87bd0f8a200c3ea80ef076e06f40a749138f5e1eb43d98bb30f622ec40948ad50d9e247c311803f006e00f4854892116be42140298bec80d31eb43d887b31762043448f83210ade1e8c034803f006e00f4490865d14461cec39e86f30d96244c48a4a238f5a1ec43d98bb1021a247c190856f03b202443d78bb30c2a0f541e783c1108221243da87bd0fb21f5418a814f132e06844efc1cd13f604e44d8c305051d) (ReplayFast.packedGroup 6 0xf5430a83c1051206640af8a6b020e1f643e387e11716065c420c1d114011f86313861509611f1e1ea8623079e00dc01f815d21ca1494097419783b602ec2f280ef0f821f1c42e88390fc21f740e183a7032d1f663d787ad0f622ed403283d50c4e18541e983cf0782210439b8039006e094425681d114aa2e2c5008661017631320ccc7af0f5a1f645d683d50c2a0f040cc81cd14011f6630e86150b56169c35f89788333019426382b503b61ebc3d686270c2a16dc0b281990fb221443e180ef094202dc2588b8a8e6f01943d787ad0c4e188c1e983cf04b2118c52a873716c921063d787ad0f622ed403283d50c460f4c1e78041007609440ae8a550762248a3f2c7af0f5a1ec45da86230c2a0f3c1e0855706122e8414786f9027e31fa3efc29d01c10c562e190db06291efe1ed8029088e10023dec649156117663d787ad221e17645d0441f820e401a201c41f07b6189c30e8b13020e100c008412b83b20c842b7814f02561cf23ddc8570f7320b43ef47b58d7a18e2216c3db0c4e188c21684270edf19442324687a21e2e8449185d9827a31fa20fc3c90782107c1ac86bf0f621ebc32186e70dd20f6c892453f8c9218e2285c6430c71107e30e83c907aa06b43d684b9083e142c317863304c209945898479227a045413b853e822b04544c9897502de250a29fc7b30f62300c6578c89003614fc64f867d085e11141f68c908a7f01943d887af0f5a07b4111866102322ed43ad8baa822b04544eb81651675142e3d887af0c861b9c30e86271626149424844b98f5e1eb435f8772883f190c30e8615138a16a20fbc7af0f5a1dd20dec7bf0fc9066e82586b6824b111c03e411980ca1ec43d68b450cc228ba08ac16902c627e206bc0d7112e028445440d7813602744a9406999be0be469340658f661eb4441806900ca265c57680d7004a22d403487ad0f6601944cb80d7004a2bb444180110f5a1ec43d98bb100ca265c0fb81192232247c0ec80d7008a1e8c2b786870de6188c30a83cf078200e4186855b0229046606b81f700d20f543d687b30c4e18541e983c1023200dc01d8101189e074446789fb017612b45c3411980d21eb43d98065132e035c0128aed1219035e0fb806901ae046461140d78f5a1ecc032899700d2049488c8aed1106035c00887ad0f66247c31383d307aa01a408288cf083e293c88180510379035e3d987ad0f5e035c5d941258f621ebc09281270dd5046608c87ad0f66189c1e983d500d2041446781f70c3a2fb40728c4f0336100e019849083371eb43d9806903ee01944cb8aed1106004401e853482331eb43d9862707a60f540348105119e07dc31183cf16262fb408c8a4f00a2416c48f411980d21eb43d98b1303ee308c3d78bb303362d7c08c80d683ef1eb43d98065132e1ebc5d987b117621b34367898682331eb43d9862707a60f540348105119e01944cb8aed11062fb402980e5123e313c08c8fec83371eb43d9862707a60f540348105119e07dc032899716262bb43d78bb311061ec45d8862308062b543678bed1846039462780d7007e0044019819b08c907de3d987af0d3d019603487af0f5a1ecc5d987b11762189c1ea83d3079e0f241e0850b020a41dc467891f00ca07dc04d8bc900a601445af8a4f1626308c3678ad50d3e100e25c819b8ce63fea032c7ad0f621ecc5d883d307820f241e7850b20ee247c190856f0c4e0f540348105119e1ebc5d9836d0b8601943668b91080642ac5af80e980a6066a032c0650c4e01a430e849100661eb43d887b317620f4c1e083c9079e142c83b891f064215bc1ea8105119e06443d78bb30f462fb45408c2300a6014432e809916be293c53390ab097204da032c62700d2187424886450f5a1ec43d98bb107a60f041e483cf00ca142c83b891f064215bc1ea8105119e1ebc5d9836d0b86075c3d186230c2a1b2c5588787109e1ed441288410e721bcc2ab8b9d0a7614fc60b8be501d21832285c7af0f5a1ecc5d9836d0b861ec45d880450a162e4420185d9123e15bc3dd419b83ae066a2ecc4030f5e1eb43d985d8880701a43d987ad0c4e187430a83d50782057c0e689fb02c605945a08ba70b56169c3b78403123e23044bc851b184633f4248847f03ed142e3d787ad0f662ecc1b685c30f622ec43d1861d0c2a0f541e086cd0ace1ef40af81cd13f605945d385ab0b4e1d5426e878310a61ee428547bd8f5a1ec43d98bb10f5e2ecc366836d0b86075c3d190de8f77075c190819b82a62c440cd471f8066004234ac3cf07820c1432b83088bb32ecc1b685c303ae1e8c46090de8a17207428544038f5a1ecc1e0861500ca0f540e689fb0f5e2ecc44187b117621e8c311861d0ade0c8409d8139173a0a3c27385570b521bcc38f87170eaa18e420186cb0d9e149c56a864d20fd100e1b685c30f06211c39c40658f5e1eb43d98bb306da170c0eb87a300ca1ed43ec884f0f0a066c0af87550f661eb430e86150b56245a157c6472035099e3268402821b0db42e180eb83ae067a032c7ad0f66075c3d88bb10f9e019448f856f0642053a032c7ad0f6603ac56a884111061ec45d883d3079e0f241e09077021e00940918b910ace043418f8a4f00ca0042086c3cf118231ec589806917fe0f4c1e083c920ee1eb43d887b317621e8c39e873904ce1bcc46783090132)))) (q (q (ReplayFast.packedGroup 6 0x130c32f856b108610f440888390fa61ccc5df811b12460c840a9411b8f5a1ebc20b8adb00ca1ec45da8b650cbe210c3998bbf098615ac0528407087a203c42288270f460f5430a83c10246046c0e88c75172a267450081bf0b7a183220bc84300ca1ebc3d687b1176a2d9432f873317d200945df80ab1a4a130c2b580a5080e10f440888390fa6105c443831b0da2054c5ca880d12451cce3d887b3014a194433e863f0c5e105c3d787ad110e10ac342806516ca130c5da856b080e197c21e881110721f4c05583d50c4618541e783c103a228040ea88a90212153c45a8bed02ba2fc4491873302a522d63d787ad082e221c89548a9814a188c30a83cf0782155c39b912d04820c12421c7af0f5a2d941ea86270c460f4c1e780450206234c029881f82ba248a3f6cc4f189a1cbc62945e38f5e1eb43d88bb50ade0c8405583cf07822e8409d85e318f6053c3e6885d103e150c379872f221e31d458a8b4906191f1e362884e8e6f2f740558bed0f5e1eb4311861d17ca073e29385031729029e3628fea814b1ecc3d687af0c4e0f4c1ea80a50206234c05387370f8e18fc3d888a90ca619fc3118615079e12cc421820b039e05f40ae87250dba248a0e7c7ad0f5e1fb420b88ce814f1fb43d687af0c4e0f540528417110e188c30a83c1014e118c5a48011083e073c46040a7814e1eb43d7862707a60f54052810311a61ec45da806516ca197c45a8c4d17d2039460f47c78f5a1ebc31383d307aa029408188d30c4611843e38b6501da22d65a488a88fdb1eb43d7862707a60f54052810311a600cc01887c78c46189c23087b30f621cdc4ff8684814f105c3d787ad110e0f5430a83c10f8e029c50047c78f5e1eb431383d307aa029408188d30c2a12b45c580bb0936311a053ca6b039d02963d787ad0f622ed40328045014a197c3308b6514aa245c03b80751246234c190856f098e10ec3d687af00ca1ec45da80a50cc2295405382351151029e04880650f5a1ebc3d88bb5014a197c5b2866114aa01d4469807700de189c311865d08be105c05580a704d608c60998aed026d029e3d787ad110e0fcc5b9809b21722672052c7af0f5a1ec45da89130f8e244c48b86050f5a1ebc05288d303b60114053882d116a20f440587ed0faa1ec45da823114aa01dc80e8922916b01943d186b6846308bc0ff88a8814f1eb43d78913116a245c02287b1176a1fac45481ff0482295418f822e814b244c45a8459122e011420b80ab0f5e1eb43d88bb507aa189c1e9806d020201d4039809114aa248c18f81d90ade029c4908b95128629b4052899d123e054c1b287d515b620b413587eb03ca08c24a1c7af0f66099434f49218f5a1ebc05588870c4618748288526814f1ebc3d687b1176a15bc04880ab110e188c30e80a9014e0044536899d06d2247c5ca81090a4d247e2de87e88c0b01143d787ad0f622ed403283d50c4e0f4c3028603098e12fc4698b73020201d403980a9014e024452a892314da267418f83690fd122d631386231226117c01488b4922f01943d787ad05660ad452a807511a522a6313861507a60f0445448c191822802489c7af0f5a18541e083d503a2280420b88870f661ec401288b50d0a09044608010921b105c3d787ad119f221c00848c18f621eb41e783c1021205f418287250fc922d63d787ad0c2a0f041ea81d11402105c4438c4d18ea06c48718c9e882f18541e08417007200ec31383d3115312cc1518842882f1ebc3d6841716ca0f5431386230c2a0f4c1e783c10206234c454804102ba07444918a0100a62f2c05c82a3156d22a603287af0f5a1ec45da841716ca197c31386151152313468584ad093a2e2a454c62707a6105c3d987b10c2a0f0434284b3213e210e3d787ad171601943538ab6882f189c30a8843082e12b244bcbe101ca304a421c7af0f5a210c5c547c9905a1f22421c00b000a1ebc3d680650f62188c30a83d307821a9c55b82a32216085401c804112462c5482c884291071ecc3d883d50c4e0f4c081806300c21a1243ec2b5098e03ba427c7b10f5a193c39046dd8f5e1eb41e783c10db9210e2ad85d89083234c1d88a548f8f0c7c1908a5500ee248a36ec3090f8d1a1e68c8c750ce314e45d0442386b20982055c98b0f621ebc3d683d50c2a0f0432180ab08461b9c36086bd0dba1ebc3d686230c2a0f3c1e085530fca0c245008b1522961a1a211c0ab0c861ebc3d687b1110e147433886e90c72048c49184230f621ebc3d686230c2a155434a87e1962a1c942ec44238f5e1eb402086552252108c3e3c5d9162919c628e80ab0f5e1eb41ea861507821af433886dd807e1f9442046718dba1af4292851d01561ebc3d686710fca2802338c00b000a0f5430a83c1229604b48a491128157190c3d787ad110e1ec41ea861507821f8428e91270d7a1f9450087c70f5e1ec43d688870156190c58987e1224e100c09080251246438433888d28fc302ac20187b10c861ebc37386c10d7a0f2437586bf16261eb444383c1021e248c3f286711402234c51490e101a2009413180110fb3041c1ac410f821e4482338c6150d821af43d787ad110e0f541e087e5140219c43e3c011020e0732338c033004a439488a41998d7a18f43278638832f19c431c40ab80ca1eb43d78b130152234c26382b5015626740158091110e) (q (ReplayFast.packedGroup 6 0x1b762f687a08d5b29f47fa8aa08d0f1ab433086fe8ce30554099460589b60b1c08145e389a2171c31545d989b204022b5c6e50b9e1e322b3c7af065e1b843a74535819a05fa261c36d0f0904de014863f21f104c609b8007026112fe3228400882f191420243b18ae617c4265862a85270f8425e8480833f18344cd81c48237076c04d85c1033d043e0eb83690132067a076c6c107ba042428e84f681570c842b7860d173e053a052c7ad0f5e046c49180a501da00dc05587b1176a221c1ea861507820094087801115b604240888107172a07343688a010a6a1f9432b829d043a01c406c411b814a03b401b8045016e1ebc3d687b1176a221c03287a307aa18541e081d9064215bc0a987d50fa220b442288490f8a00940088109020e073450087e50de61cec32f866116ca295448b807511a6131c07840ed8f5a1ebc31383d307aa03b408288d303b61ec45da8623079e057449183210ade0a4c42287d102362d94029815282371eb43d783d5079e188c0ae8923052621143e8862707a603b408288d30f622ed42b7832103b6046c52a805102a5046e3d687af0c4e0f4c1ea80ed020a234c08d83cf0c46057449191150ce6189c30e82a989223fea149c7ad0f5e189c1e983d501da0414469811b222a197403287a3106a43b2076c0a502361ebc3d687b1176a221c3d183d50c4e188c30a83cf078200ac0768a6b002204240ae81cd0e6e248c50081d9064215bc3f286f305262d9423084650cba1cec424882d0faa053c09c813b162a2e841d8830485271ebc3d687b1176a15bc19081d9014a02dc03287a3079e0f0432f80570e76295441f884910ba20b43fb87d5029e04e458a9093060a2adc0ff82a9071a0a4a076c11b014a1ebc3d687b30f620f5431386230c2a0f4c1e7803f007a11840ae8b65124603b4342824f0c8219f4327855b0db905f63618772823700cc3d787ad110e05f400887ad0f5e0f541e780a50c4600dc0ae8923007a046c0e7865d0f622ed430a83c1060a2c5420b813d174215542ad864f2015105e2b7832103b21e8c0a78c610faa0be441688490e7505f608d81cf0c7e1ebc3d687b30f620f5430a83cf07920f04084810702fa073450087e50c9e213c392867f0d86424c87d411b814a02dc3d787ad0f622ed403286270c46046c20b8b950ace12fc32f866116ca2954231807500ee011448b88d31246076c26390ef01e112fe08d87af0f5a221c6858033098612fc00844c3814a1ebc3d683d50c4e188c1e983cf006e00f45f4846304ae05745b28a5500ae248a20bc11b082e342c3d787ad0c46185428d8d1918ea155433844bf821205f434344178236029405b87af0f5a1ec45da80650c4e188c32f866116ca295423183f300ea011448b807716e6234c49184bf0687076c190856f068603c208dc0650f5e1eb43d88bb502362d9432f80a5007e221c261864d083e01943d787ad0f622ed45b2865f014a00fc44383cf07920f0420b90d506b2337c32c829d0c7242b41104417993e02943d787ad168e0d1c6948ffd19be048614e826282371ebc3d687b1176a0194223811b0242198452a80a5007e1ebc3d68887083e0f3c1e98257014a00fc20387af0f5a0f543118615078207340ae8a01124607542f183b188261f7a090c0a5007e111c08d87af0f5a048452a80a5007e0f3c5df87af0f5a221c1ea86230c2a0f0420f81cd18ea207c3d787ad1402029401f8407079e0f0409c85e3162a104c84980e08243046c32680350f5e1eb43d88bb5110e01941ea862707a6088c0fd81f90242248c1d888d3020a02a48068117080904863d787ad110e043a08dc7af0f5a1ec45da806507a60f3c12c8a550cc2130a052c7af0f5a1ec45da806507a60f3c05282af023604840e78c4d0cbe19845b28a550463111c12c41cf8f661ec432881bf888a26c2090c11b014a02ac3d787ad0f622ed41ea862707a606fc05387ed0242234c0818045089e1cca053c655014d04860df8109039e243427d82af023630d4621801f0f5e1eb401281211796248c02983ee839f02ac08d8c4f055e1ebc3d687b1176a0f3c1e48b950da20bac56d41bf8236310c0558c4f0f5e1eb4311861d039e312a095c5270461046e05283d50c460f3c08d81bf089e0574052811b037e111415780ab0c4618741e783c9082e149c175812a882f1ebc3d689230f5a1ebc31383d307aa029408d81bf089e040c4698615079e0f040e88a01017202ec55b8b8b08262e843e3813b0bb22f3c58a8051061a082c52a412b8f5a1ebc56d8923014a046c0df844f0c4e0f4c1ea810311a6197405587b1176a1e8c30a83c1172a1b445f6812b01ca308c0e8802b140204cc0d88107194d06fe08d82af014a1ebc3d687b1176a01941ea861507a60f3c1e081bf0cc2295412c807500ee234c49181d1140202e405d8ab717163f8c20987e0837f046c3d787ad07aa188c1e781bf1246105c0ae41bf8f5e1eb43d88bb50ade06fa261c0ab1a4a33143d787ad079e0f2417582db15b5105e08d80a50f5e1eb41ea86150782009403988d303a231d450081b10176327c5c58107213106fe20b80450c0a06fa20bc2af0f5e1eb43d88bb500ca0f5431383d3079e040c12c8840837f1ebc3d687b1176a0c845df80650f462fa40a989170faa20b441d86b68237029420387af0f5a1ec45da806516ca) (ReplayFast.packedGroup 6 0x1eb45928b7716fa2de45bd8a3b0cc21d6469448118c2a189c10080b709661ec43d68811094234c4456c99716f91fde3e9865712a618b43d987af203e188c30a87d30cae154c31388cf04011f4e3fb87d291531ec44544737816e0f041e982a30c2a189c25987b30f62337c4a187371036207c35289b2903f1ecc3d888ac8fa7080405b83c107a60a8c30a862709661ebc3d6861d103e25e450787d30fb2128c1488a99152e1d5c2d28a90903f080405b83c107a60a8c1318357103e43544a14a0f816e0f041e982a30c2a189c25986230aa625e425188348fb3345c3ec8d308fa71f4c6734a0984fa098240fc35721aa335c40f8ce69287128c66b4923953e1a8c55148cf816e12cc25088349153248c4a18a0f0cbe28223e9ccd70a6e336a1fcc7b10fa60fe240fd01119b51f6629b8d228fa71ec44549031103d080631987af0f5a080432c87d90ee61dc41ab85830fa6311c7f88c308fa7080401e829d0fb21eb431987af0ee60d5c1ea861507821f4c4674a1f86ae245e81787708fb30f041008657079e0c241008917053a097c31a87d9007a004432983d3079e086c0fa802504b1245e319862d0f661ec43d7869b055e09f41328c3517f6006c0f882d305b61ba462747d984020f241e0829d0fb2098a1fcc8a916aa198451942018c661ebc3d682010caa0fe43b98339147d0fe610086550ca218d43198a4d124200fc57d8011143e28bc27a83f9085b0f041e78307122d0fe620a83f9085928be32a83c1079e0c1c3288419122f230451788b5122d287e32886550c3a18542d28a79143e339a53cca790c3a18542d286550ca21e4450f8ce894f31954536c3c1079e0c1c460828e94cf0094232442d804a10b252ac791051e206c17c8cde94971ec43d68065175619845254a4d8402293408486350016001c30e86152245294e30e86150b56293e08585a4949b042452747e58fca1f845264a4f8caa0f041e783070ca223041478a1f19d21e446734a1f87820f3c18388c1051e185431185570f62293c6948d311a46320c29d89931602198450f8a1c949f0a3c3d987911a3e164451e8b06949b1ebc14787e50eb22c22522c7b30f5e01945d287591669080610087ad0c661ebc3b983571ffa32343b885831fe2335a521c08f08ed28fe46082d0947b1a9410447378f661eb439b4a398f5e1eb45bd8b7d0eae2dd2408c7af0f5a20443f08b330eae2cc2518d0cf1a6240446914a25811e165c23b49b38cca2e0a408c7af0f5a204459742019366213c10087f6943f0f4c4cdc3cf12eb0abc12847f78f621eb431186151335080632786350402335c685897502161a5457d87f7116a0bdc636497599ae0f241e0835904c60a348648c6c8403193c31a862d0f661ec43d787ad143e042c57d87f70d2a1c942948a2f1462080466f881b12ea289451c901f12471ecc3d88922944b18d457d87f719be206c31687af079e0f2451282c90eb20abc4e282eb15863f9450b49758a52030420842018a52042c3fb863515f618b43d987af05ee31d440d820112ea407c31386150956126c42149758c6a2bec3fb82f718ea206c4ba8a398d461042100c7b30c4e185406082010d4a12ac51e4a31916a337c500d027140128be6748d29145222d250fc3c907820d643278a1f146233a466f8a2f191928c61e083c906b228a417b8c7518b228be1a38109144b18d43d88afb0fee28944ba86630cc22c6a514c2f71905287e1e483c106b228046749131191928064ce82629363126c208484f87820f3c18386270c2a230414784ab130e1e44427498787820f3c18388c11362339a4bcc3c1079e0c1c68b8d13123e335a4a9c953130e344a4a9c97912a526ce3138615187612cc4d949ff921a1c924d8c7b3136126ce34a89b293f72e2454a86a5170520d63d987ad106a2a3a4d9c7b3185a0bdc4d8c20915e60a3a490c92118a92676146820893371a542aa8724932f2bbc37b8b7893271ecc3d88b9b0dee2bfa4c3d0371a0d25e629b854118e122a63d988a89183230463082fb200925d640d87b30f6220343ac8a25167a199458c480d8f661ec43d7880c92a7347c29c8c7e9153290c8188b5290371ec43d68065103622a43318b62928719843318a8892472ab45068665150d24861e083cf060e30ec629891f8f222c1248bc8411a4d244e6988d170f66188c30a855b1906150417d8afe921b0bb416848cf839a0382466c529082122d63d987b1116a40cc573866115d1230617c9004916b1ecc3d88a1f1442197c50c48ad947a28fc32f8a3091531ec43d6881b14a5221e466885d8f221ac2427d0cf1a2e188c30a855b1906150417d8aee8d5b1ec43d686ac90871ecc3d88a951526197c542484198ea1e44897483596fa1a945bb46ad8d5a20d437b86f514f120d63d687b10d5a0a3c37c8aa280d30f3c1e0830700d20a3a40fc65f148920465cb87591731203e37d8764901b2ebc526866516b91fde31a86270c46117c23187ed806e40d23f2c7af051e2b7c3ab8ae08fc31d743ad80a48fbf1f545c0875916fd1f563d787ad164e2cac3ab8b288fa7189c30a86590955030635486a700c902f605e88a3018222b205ec0bb017a26d23e8c0650d4e2aaa3e3c7b30f5a27b44f486a513651cde5428b4f0d4a2d2a041c1b101910206041800501011cce02982ad013210ea372c2c10201))) (q (ReplayFast.packedGroup 6 0x154c3d987b11a6234a43ec869516f220d45bb8661041628ea45ec20b119d01ae0358258915b189c30a84ab0f5e1eb431183cf0782339c674849b060e1a542a986c70ee2160c2d18a4319191a5634a87b10f5a22b245ac7b10f5a01945c4865f169d108631186150ab61d5430a88c70c4e12ac2108217116a220c24d84ef14a622f2463c6150c46156c10b84210c4e185425588b50eaa0f241e083591106126c08588bd88220f7445e808d08ee434c2c1847909f218bc7fd48bd98a6150461648b58f621eb4313862319be339c3c8849b00ca2e24397865f19c62d3c3de845e910f096403580d8910701dc1e783c10612210a20ec9530c4e1854255841c90870a7401e82208843188c30a85530c4e12ac4a9861d0c2a1d542d2841d893628e210bc21700ee07fc210900b0c5e1ec43d680770e42188c30a8554842f1074210862f03fe0f3c1e08307042e432c5b6828f147a244a3f2c28f0f66189c30a84ab15e608223efc35704c51f567fe8a308fa70a8c12f47298f221d9220ec1ff00ee1ca420e47c780260042210c1ff00ee1084394d00b04251a161ab817d8f5e1eb40be44ef8faa1f843d787ad0fbd10860ff83c1079e085c03b83dd0c720c1c36090cb0f62189c30a84ab083a34c46948d2d219e0be43978af4883b189c30a84ab03fe261c0ff83c1079e0c1c48f42a9860e23043f2421783fe0f041e783070c4618542a987b31182254c48b828f0d4a2bfa109c0770f621eb43118615079e0f0418285550e510846364906c841f0b6c0f542018a82104203bc077079e196410b83d30ca225d203bc6270842085c10782130ca601dc31a862d0c3a0f4c1e7825f04c60804085801103ea096401480230551080630a8627040202dc21084b3042e083c10986350c661ecc3d887af0f5a0f541e483c121761a141ac8771094208440088a1f083a210c45e87d2842318543138201016e108425982170422083c32b807709de1f1c41a4841945233a2210c2010942080405b83c10c2a189c259807707aa231c210810b1106074442048838c9e080410b8223110e0814673484184020f041e7864f060e02dc1e982a3042e1ecc3d887ad07aa189c45a88830496040c420488387820f3c3278307040202dc1e982a3116a085c3d987b10f5a093c441884190821f4c37b8af29107085c10080b70c6a220c035801088430f0410080b707a60a8c13190d508411f1e1ea80b721761f1c34a8cab036231fa463c3d31336085a45ec8c9017222f432f88c6919327a432f89d8910f0a44673484193da02e446547d393d602e446446958f621eb434a8ff3051d1a5637a86fb15e910761ea862707a6040c0118100842f080431987af0f5a085c32986590cae107469387d30d2a0a3442088871a520d5c3b948418402327c045808318e91a5610b8653083a195c69382630d0a0d5c694869510811a1632986590c2a189c10080b709661f4c1ea90bb0d09107610b86590c2a189c10080b70966107410b80770212287a20ec4a10839287e32c86530c6a189c311845f08c6283e01c9034842f080405b83d307820a8c10b481f8e5e1c0220ec7b3103e10743328661169510763d987b11706198c5a642178402085c20e86510caa339c6938291115210544a1c4a10255107610b8201016e189c30a841d141e339c32784b3128604ac66f4a0f883a085c03b8201016e1ebc3d686270c2a432c25984a1153204ac54b8a1f0c9e283c6984a1f8402128403b90cb1a52283e3ab8737811a11da342cc9f0f8e06c463a441d842e080420e8cd719ce193c4a18737085e103210bc077042e1a143288a1f0d5a283c20c90cb1152337a50fc6f3079e0f041864a0f8ca21ab420c88a914aa34a245ac8b514e926ce3668a9c916b1ec43d68a990dee2a52342c2170de60f3c1e0830d0de6188c30a855b0d59085e10087b30f62085c3288685085e107466b89430819108610086330f5e1eb41e483c106b232343b8808b07f3160c23b42178de6098c10080b707aa085c20e80c107f220441ab90bb191a1f1c0d88c6087f3105445a83f8883b0a4410042178de6196a095c7b30f62282c54a8661152501de20e8529040202dc10b865907820f4c15186510c6a18cc31686230c3a0f3c12f84211366094412b8ae304ea07cc0fa803b084e01dc223812a9367080405b82170cb20f041e982a304c618cc3d787ad143e085c32a83c10cb20f3c1838421040202dc1e982a3083a14a432888110d5a265e673891791820822408c7b10f5a03041488cdf19ce33a43c88065171219845204421840202dc10b865907820f4c15182630ca218cc3d787ad079e0f2420a8421132e0944408891706b1265e10080b7042e19641e083d30546107429486550ca222d414888a91a4e1ab41768208916b0f3c1e08cdf19ce206c37d83071169248e1ea86150782074220ec2170caa188c30a8557083a080405b82170cb20f041e982a30f661eb40608922883b085c32c83d30ca20f3c4ba841c902318d420f441d840202dc10b865907820f4c15186550c4618541fc855710690fe610080b70cb20f041e982a30caa19441e78415083a0fe466f8d2705220c1c35642178c2a18cc3d787ad0c3a085c3b987f78ee20d5c2d347d38946342a10bc7d30cae254c3e987f704c6085c31186150cae154c30e85a51021233e3d987b10f5e) (q (ReplayFast.packedGroup 6 0xa409242938b720a4a261c7a7098515863d48560905b1ec48624829865641aa413c3252125202e3d8907a8e7b1ea439e473b8f521cea0cec1d703391e563d287948e731ea439c47818f4e1e02079c1db01e503be0ed80ee8d6f1eac35b415383b2054a0a6c1d90299053e0ec814e829707640a5415183b205423c1c7a70f051e1e3d387868eff1e9c3bf47858f4e1e123ffc80b0ffd1fd640587f4902720b440947e3905a1f8a40cc83910311fc641c87f080432114010481d908a207240ac85110291836417860c904b20a43064823904e1832403c8250c192016411860c876f201c1db47b7900a0eda010c7b7004121e61ec900c838307540e041c383aa070a078c1db01e107160ea81c48dbb1eb436e456b8f5e15aa372c1e30dc917660f185d884cf00d413344bf87b212fa20bc3d9082d213e0ed887c906f1eac876480f87b221e2404c3d921690fae1ee83ea90070cac86147f7805a410a3f3c3d921011f561959070846700c411947d1818228aa082c1e30209040e0f1810288030f64200410183c604020d6c1df035907460ee81d0839b07740e646bb8f661aea1ffc3d907fd10161ec840489eb0f7427a44f387ba13ca278c3dd09e10ff61ec83fc88570f6c215442787b6109a214c3db085113de1ee84f689f30f7427c47538f621d4a3d0c7ad0f411d463d887508e9f1ec43a7474d8f621d320e5c1dd03951e7e3d6879e8f3b1eb43ce478d8f5e1e32302c1e30c0904de1ec813686fb0df48474695845e0edc40188450fcd154e1db860d212a202225ac1a1031912be1db880b1011107607a80b087ab0b4440784e482fb12d430984ae82bb022c041406b82fa057403b86c500d60f74836415d82fa0f74035807702ba084e363906c82bb01ac3d987af0f5a0f54313861507a6213c2a984b302ba311c68b8d130f2218ec87b821302061a6424684a1112e232a109cb4900ee1ecc3d8867f21ee43fa0aec3cf07820c24109806b109e18543138553096605f41ea86230782156c0e8849b0d2a34c46298c7f082202341fc83dd07aa188c1e784f9083a18bc09e813f21ee057447542138c2a189c2a984b302fa188c1e483c10216294c2ad835909361a5410945539106213a277c28d04c512e63608638883b1ebc1478af70eae2bc2109cd31093613ba0fac037225505f63d787ad0c3a18540fa82130d861fdc0be421383ea084c20e8d130c4618542a986270956220c4cd8c46883b01ac1098b490c4618542a981f500ee1ecc3d887af0f5a189c30e84ab093610742d383570ee612e413182610c5e099433f822304161a54695820f199510760fa849b0c4e185425587af0f5a1dd41ab88c68427188c30a85530c4e0f3c1e083070426344c66b82f9051e12ac34a90190d461bd44c9421383ea1d5403580770f661ec43d787ad115a1f541ab87730c5e19fc11188c1040d07d60fa8975042610743e8421384261f4641b81f51a2e344c3c88d070f5a189c30e86150956169445e8591188e2e0414e87d0906f25e40fac61503ea01ac03b87b30f621eb431185550e4218bc33e842f0fcb126c206441d80d62d2403b87b30f621eb431386230c2a0f241e0829d007a048410e835904821554390862f0c6e19f487f84ab00ee00f414e821d084203740c1900d16dd07d60fa86150c4e12cc3118553079e0f0424d841d119234c220ec61d0c2a1694311855308391f66263860d105220e441b90ec842f18ec33e41f59106187430a85a50c4e12ac1e783c1060e07d46748d3105f21f920fac49b0c4618542a98953147101ae03b87b10f5e1eb40fa87d90d8e1dcc19c806b121a1c8a035c06b0fb2189c30a84ab042e335c3118d131106311c2ad899a8fb301ac68b81f500ee1ec43d68917188e22d4362872305da1f6245ac06b122e311c30a86270966345c0fa8d130f22128445a49878672099413048b59a161ec43d686270c462e2445a872f130e117a4ecc01b03d9261e3de8d0e83eb01dc3d887ad0c4618544c381f5130e01ac48b8c470c2a189c25986231a26154c4cdc7af0f5a1284046869505da0b4419c83f90ee9261e035891712eb311c6838d17123f12842c88736922f085c0358cd700ee244e42182ed204e048245ecd171a0e1eb430e86150b4a12842c88b8088430a7401e80e080d701ac21086c500ee1ec43d68721106b14a44d847d98942023416887e108ed01ae21080770f621eb4311861500d607d63618fe680d7188c30a8555084207d403587ad0f621c9430a8627096618742d2849b121a0ce42778d23190614e445e883483eb01ac210821707a60f041518c3b0946098c19c88cd0f621eb44ff406b884201dc3d887ad0c4e188c30a83d3079e0f241e084ab0fb20a7401e821d04c6097c07080dd06b2060c2aa87210c6e00440fa806a8fb3084c210c421042e1ebc3d686270c46185425588ad0fb2220c24d891f0d8e1dc42c189130ab6245a48fcd31119a245e1e783c111930c2434a47d9842e108445686270c2a12ac3d787ad0c46154c441849b0fb223241ab87750b0643f434a89138e6e314a464c421042e22b4441849b1192347c6298cab011a233e2c984769193108431386150956085c456849b0fb21eb43d7861d0b4e1dd419c86230aa6243434a48c78c2a18742d386230aa60f3c1e0830912a61a545ba8d1f0b2632aa3ecc6230c2a) (ReplayFast.packedGroup 6 0x1234060847907a60f3c1e483c109d211cc23780890b222eca034c62f0f5e1ecc34c847900ca123453680c100d21e44274c62f0f5e1ecc34c848d00ca030423c84730112023c61487df180501a65638c2680cb01ac03b80650082313c03480a58e2e10aa034c06900d6073c03b8065008208741e983cf088e336a034c06b00ee019462782ed0082087468787b30f5e18bc34d87b10c46187403480a519fa1c94680879109d2341455986c70a4e1f5454d86d314dd1c9667e80a70d861c9468244e9814a33f43978cfb169225e465d40a58d7e1af468287911a0101a603b806b00ca010410e8d0f0f661ebc317869b0f621eb40528ab500d233f413e840280d31b2c36787d514e10196687806b0f621eb4311861d09d2029455a884100d2029c35e89b300d61eb430e8615039e169455590e7039e1ec43d68ab500ca0f4c1e78a7280d31ec43d684e9156a0194687806b07a60f3c0348d01039e29cc69340698f621eb42748ab500ca343c03583d3079e265c0e7806914e7198432f8a1117422a324d9ccfd0a4e26ca4cbccd3079e0f041838b04908313a468783cf07821b0c420830719a62c1468044e99a1e1ecc3d887af0c4618741e783c109d21afc36386c3060e21046698d010a4e33f417c8a7714fa1b3453f48418c5e1ebc3d98699091a01ac0e786c30d7e11e4420899719c521064cb8c0b19ce210466f49978fbe3ff2420c72f01122ab423944e9879e0f0418284e88e4b33d430e86150b4a164455446ad99d20be469844e99a1e18bc3d787b300d61ec43d6861d0c2a13a405386bd0e4a1ab44cb884114e62abc3ab85a5154929ce42080770f661ec43d786a314e62acc54b84130cfa2a2c32f8cdf05ee31d2539c7b10c3a18543ab8d070b4a2a9a4cbcc7b05ee338a356c0770f661ec43d78a7d14f629fc3518a75082619f4539865f1a52341c69244e98f661ec43d786230c2a230453e8a7f132e1e443568d050aae13a43de8cd714ef2be43528a769a2f0bdc16847178e2e43f2689c01f03d9343e1ef8d0b8f661ebc317869b0d32189c30e8cf095531ec43d787ad15562a9c5548d078eb2408a678c27d0921336e157825899af1b346964caf846a31fa64bc7c5191b2b140a94c838d9e1bd46954aad81821ecc3d887ad155a1a8c55a4c7f80720872638cc7117d2089c5ec4c71844a08ac66f4c6d804601f2634c7b30f5e11e434f8c6904fa308a634c47908fe33f43228ffa98c30ca43a84c5d835a0de40994c598b8a16aa629c0350801313e0208220988730fc621862a98971b1c2d1810b09ed311e217868093db0a344f64c2d893611ca60bc237172a087c0fd8323182b0e6c1844c1398ea31cc1eb46a98d521c0a5ffc60b10012fc629d84e097db13ec2c184f697c30bb410f4bdd85f2081a5e7c2fd040d2f2e2948bc989f613d25e0c5a302162caa5dfc3dd218d2ed61bb82b707ad2ece60b8c1507ad2ec664b8c9507ad2eb6397866a84070be41014ba785f20b325d0c44704ad2e7e76885031db12e7616981fa972b194c5ca4b9b886a35fa5ccc537081d2e5e2668428972b08dc10e4b9393d622b25c8c1071e31092612482e185c244725c7c4fb171b160c2714b8b89aa1b925c4c1071e3d2e1e270842f0a5210aa5c1c041007e39a25bec0191b0d2dee328842896f3010401f8e7c96ef008c0084ae788b22b9a5baca2907d92dce36384f709ea151459e4b6f86521d3a5b6c6c707d522f624e88bc861f11e41ff430b861e0eec18548bd917a10325b2c16f01912d7e17d82d096771b1c59d4b5d8e5e0bf43804b558452081a5a9c63f088a10025a8c1090a2e13da5a7c6490a3210125a6c6c70212146c1f584f707fe15142208b3c945310bc5144b4b8b0614a45954b478a361f9a5a0c3330e9d2cbe59784f6967b16642ce862a9677042427b4b33805e1002598c51909ea2cbe003840496571b1c27c40f781ee02b2594c2e30dd928e60208a38964b13ec4074b19877a0f2c1844b158f1e1c0a0d3c18903be069c3154b098d7e18f431c4b078aee155a57dc2fb12f12bde27d84e295eb01045614af38052111c8504af1888210a2574c651088a10a24ffc22513fd2b9e01487e695c713242004ac38ca22b0a570c01700052b6e01f8e4495ab0bf41044acd80661002561c44508552aee23c84fb08092ade31f802f0fce10042b885cd0c552ac62ba874e95470f6431f86389543009403f4a9f803e005c6cb4a9d885e13ec8504a99844a081254ac7010cca081a549c433081d2a3e21b840e95130bb4111821e950f10e46bd4a858e5e1b62540c49d08e529e62008a5d885e103a52ac019000529361928308947f19344634a3d89aa040a172c2e503f928ee3b3863894730f6c5354a3389161012518c2d30dd928be21a840e9457358c00c8ec2945323242144a1f845627fe00b81ec93db0bb411049eb8a52124c85f49e98b2610a44cdc49308ed264e111821c92f30b6c166453f87b21afc29f49758a0613824a9c64d0809245e0d080b49197193401a84049193124c23948c7806a07f245ec473085e11e420044b5820e12d245ac447007601ea456c59309c9225e24e841091071c0c272878f0b061de243ec1d7211921460eb8a5c8e67131439941d987b2429a055c1d901550c560eb8314908b1e9c540483983ae413a417c1d720a919c60128670824b))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c26e8183045a0aa218bc4b1085108b6032806b09d2187426e86150b4e00cc1ed90e280e701cc698822d1a5a1cbc18384dd00ca01dc31386230c2a01ac15784e9199a19ac1138ce9053a12c4352422d80e6019403b86270c3a190c03582af13163fec2748ccd04ca09f423c8c290922022400d847303e2124c169822d08510c1e03983f51a460c1c18b8d2c860f01cc1fa82af199a34c439786cb0cba1ec41e983cf07920f0417582db07ee33a43568251060e089c51043f78f621ecc56887ad15b201943138615053a12c43518ac887eb19743d883d3079e0f241fa8d1f07ee346c397806b055e0aa466082eb05b62b042238be504b208ac50a43f780ca1ebc3d686bf1316096c3b943f58f5a1ebc36387710b460f743d687af0ee2160c03b877d03ee18e423c8645063e32248518c90863f023c23a43178c862712159c03922550aa6313861d0c2a07dc0c184910b4e0a3e1ab8a0884d7088c5ce422d8f621ebc58983f30dd50466216811880e71b4c32e80650c4e188c0358073045a299c32283f71ff508b61ed84e90021046608c87e1149505fe01d8b7680e70abc36987550cba019403b87b30f5e189c311861d079e0f04003800b14a608b412d869f13161a6c1fa826b08ca12440bf80ad01ea01d4491807306120a3c10f88c082ff002c003806b07b60f241e0817f06b101ce04880450f661ec43d787a3015a01d403982a90eae0c7c5288ad714d22ebc4cc89fd05660d8c18b81650722214218fc7af10220c7c4a588fb142e16dc1b48402863f1ecc3d78661063e2b4c48e899506c615bc2db87e890231ecc3d78a070cc22992154c7b3055220e44088a610cc2281241cc7b30f5e2e943308a4890230dac4088949142623e42e184038636100a408c661063e263448c85c3080715bc3f442a98f661ec43d78ba31752291c4fa898f14c6246c56782b307220da418c8838845b1d54529800b00d619740328a0915da0aa40c58403045910b63d987b10f5e10b43f08757167e2d0c3308a2c885b1ebc522842d0cc229243ac8a26885b1ec43d78ba90eb22cda201ca090f2210b465580890b2e29143518476845b100c116881085530f3c1e08923053a0aa2116c7ad031604541168ca690231ec43d68bab0fc22d12369c8a910221ec43d686d31a021cbc3c88b628da7204436580650f661ec43d787ad079e0f2415789970e5e2d845b187591636096c34f82eb08f22b0436983e8932f0abc3d987af1996007c1f6847908fe1a7c13e8c26915301ac275c64500ca1ecc3d784eb0d36096c45444eb8c8a0f6c3aa806500ee1ecc3d7861d0c2a18e434d825b132e169427584ed21422486002842a902326cc490881113f633f43228ffb08f2123423a8089184527ee00f8c6907d9276613281ec902301943d987af0b0622a42c8859704b6346c653869f0d36042c23c862f0c8a13dc4088cfc936701ac1ed89b291531f843d787ad115126ce321875500ca01dc3d787ad0c3a18544c5863904b61b042d289970fc222a24cbc7af0f5a2c5c5ad875916b124861578cc691532c7c3ab8b1c9083007c1f7481189f60fa23e8c02520a11a962ab90be89d30f4c1e0803f00820a8a216c791184d07de03287b30f5e1eb434f869904b618bc3b9418380ca1ecc3d787ad0ee207dc317901e82570a44102406d87b601b2037c03b085501b601d912a80cb01ac1ed806500ee18e4060863b055e01b41e783d300ee010410e825907b6189c30a812b030612c4214806f21c5060e1e783d304b20f6c0bdc10703e904ae1318077189e1ebc3d6861d0c2a0f3c1e483c106b20c243b880a70b4d030613e825e80db04ac06082af00d60f6c03280770c7218ec1e983cf04a2190c32287b30f5e189c311861d0c2a124434f826500da12c427487d102f6060c1488ffd18aa310c6188bfb0b56165c23f8b668307334c6598ce3003e1b3c0f8417b879e0f043ef817b060a44b20bdc811124101b603b87b30f621ebc3d683cf07920f04036872105d60c1c460828f0d4a2bfc5878ab919062c32036c263007e0f4c3138615078201b40c1810501b2073401f83d30c4e041406c8263079e0944311861d07921f7c0bd82eb085a416c29381308307098c01f83db03060094871442d814e10b20c1c03f07b600943d787ad0c3a18541e483c122820042036c03f07b6189c31186150782119420980e100da0372095c06b07b6019403b86390c86191431d82af0c4e18541e983c1025600fc131825f04ca09f4420849301c20374214810500db01b40088183039921061e983cf04a2210467d86cd183d2106454842f0faa21046698c0f1287089c4ec4841803e344c1f6822708fe302a3eac3d3079e0f241e09083180e1b36044847f08e504ae1e983cf04a201dc313861509621f5401d8429085e04ac61a8943198904ae42084e90f5e265c0958a9719f6349400f86cd07dd265e4cb8227094230ea4cbc4a1189921063d987ad142228343518a0a8fab0f4c1e782510c4e188c23288a919be2fa46268cc5044a1284505477d8c8e18e2392c60b100d1c5e23c84fb119513a655687b30f621eb44fd40a58b221392034c77d0aa501960358d0b039e18bc3d787b300ee0194020821d189e1a6c1e983cf04ee096422380a480cb1ecc3d7862f0d361a64313861d19e201ac03480a700ca18bc3d787b30d32) (q (ReplayFast.packedGroup 6 0x41e2564c3a30bed2ad601a864d15692b1e1d885f104ce15c431545e38bd2178a559c2770c8e1a82555c02d04ea24545558ab303f92b062c884e29573001455ac26104be07e40fe8aaf06de2ad2559c36f15652ade130825f156b0e54559c2b907ad2abe0fe832b03f12ab621c83ec955709d40168915065607f2554c00b165613dc2b8855a93f701044fd44d789ae1aea552c027046a2a92553c5cd0c552a960fc837703f52a6e02090be952f09cc1304a8d8c5a087a545c4c9096117de2fb87a0951315dc82d4a7f8b2211da53ec43307dd0dc6131837104bd29ee2fb879e94ef0d2c0d1818689b7090463f42c789b60b1c060810094eb1e4438145e38ae6178a539c6c10a1529c6248869c94df0ca463087530e12142a536c27b069b0d34130461d84fa1872533c6590082299a534c25f07260c945224a67843a0c941318393148f291c1314a658bea0742531c5ef03a12986250847694a70a340644a51872e0742525c27904c12926146825c948f097c522c2bf06e20f5a516d07904352886136825e941b00f45064a1798b62f3450ac1e303c200e4013823500f1284e0f181dd141928460159046941b0a7406c4a0b8a721042470c1dd03c21044103813d027e2382503c033025d24460f181dd03c2244444680bb11d928160f181e10072009403c4953806a0dec345856b12a527f626682bd0d7527ee32c842893d718b4350869b09a61aea4ebc109004a191428d880f214213d427b84570bd2178a4e6c5f50395271617b820693670ca45b787530e121c4c83649ad8aea1d42405c333101526ae52d82688ce708a433541978ce6065a4ccc02b0259265e588814e8fc71f8c41580e7038526562c08752932318d4318867e9317055c22b807a92e71234599494b84be0e5413049278b8e173427b42c1816a02bc1608102924718640d5891d8a2e246e09a812f065a416a48cc0c913d6051a47dc23f0602087a032c065176923e60328b4c91bb019455b41a780ca069a460c06516e522a60328b3c8bc701942f143b180ca0ec2428c065213520a603288288c57019431543d780ca0f5a205c537081520e635d82bd103709c412f481180ca097c10e822104e20c941eb480d8672098a311c62313ed1f860b289728fab021400147d1892610323dec07501611ece49c813911b91ec6496813b11ad1ebe4be89e302c62c8a3d6c10b0b4606223d1c927135a05a44d546fd81ea01ea369c46b00051ab61ab82608d4b19ac544870081a711dc24980d3217d1a160118bbe8cc7267c50e813b11e1189e17b82cc8c472ce40b189908c3b00ac05846158212412220ec023083913b62c984e289d7140c1f744e98082087a216c28d04bd102601581a1020e04d2201c53b09c90f4e01b8bbe879f00e400843c9811640ea1e0c9cd137604f447342af8eae275a154c51d09e908c637a8408842f010421541f78d8e18e20e7c2fb0e01060e3798794824b00e4013823500fd046601381ce81a714a427240a78f221bf203bc03b07b61f42039c02b02124182035c2f904110196053864500d601dc039842f00ca13a421582170c2a124c1ed81830f661ebc30e82af05523fec31c869b08f2123412d81f70462034c662811909da1692069c06b0c4e085c30a84b100ca13a405387b30f5e191434d82651ff611e40c1829d01a60aa4092849318e211cc00081ec84632b1c61441f78c8a01dc31c86230c2a1b0c3638556814f01ac1578627042e18542588065053a13a405381f700e60f4c1e783c90782420c21c823083ef01ac31382170c2a12c4032829d09d2029c14681f707ee334a118c18307a60f3c1288073085e019427482170c4e185425880d309262f5403e80230fa907de032806b09d2189c10b861509620a740c180a700e610e415783d3079e0944118842f1036124c3d987af080611cc23b847908fe1d5c34f81f704fa30a2201c06500d613a431382170c2a12c414e8183014e0abc1e983cf04a2034c039842f051a02241fb8c0b18da2f621fbc2270409029e035821709260f6c0c18cfb014e11cc044808f183e29ac64f4231885e1ec43d7880d0cc6197c528421780e610bc032807709d210a20e7c23503f1060e039842f00ee1ecc3d8821680e7060c03981cf00d501ce039818304621ef468c864500ee3fec29f8479091a34a460f83f58b220c1e0448474846301cc6928073030619143d987af055e3fec34d8cc5091a09941838c1e845b0b6c0f841838f661ebc313861d030618ec34d8cf10d31060e03982af198a33ec00f83ed014f1ecc3d7847908fe1a7c13e8c1e80e7019403b87b30f621ebc3d686270c3a197403982af014e060c1168a090462124434c862f0e463f8c08c8ccd1a0a30a400f831788fe0fb2118c231045a282403980a703060abc32e87b30f5e191434d8265055204646668c29060f0b6c81442a9855e01ac03280770c4e18541e983cf04a2096414e820d088e0c5a118c22d141201cc053818300d60f6c157865d00ee189c30e83d3079e0aa424886450c721af469684eb04620462154c65d00ca01dc3d987b10f5e1eb434c8b130c5e34b43918fe3023108b603980a703060f241e0835900e601dc3d687b10f661ebc032825b0d3618bc34f86270c3a1914248806b0e460f6c1e783c1060a085453540a780d6029c30e86150b4a1a142d3407380e6) (ReplayFast.packedGroup 6 0xa3406f48bb917609840ee81df0316322c4628c9b04ca09dc4a18c86918b11fc6478c8b04c209940198479026e2f443228401118a27fc64348c584ee41f40fc48bb83ba077c0c5808908e6078c0ee849311891ffe3ff8858917307740ef818b117222ec64548b989de04840ee81df031630bc45c8ca9134a32b245dc8b903ba077c0c58263051a22ea4d2c4a110b922ee0358ca8917307740ef818b0c2e0efc3cf88b91176124c5048c0111eb022423b48bb83ba077c0c58a09180232b40f188bb118b128424d8c2f1852324a45dc1e303be23145c08b2713021d6404c809b16fe297c34b8b669173185c1df879f03ba077c0c58263051a32b41e681e3078e0f440f088b9185e04841308c8b04ee321c2c88bb11176036c5f4803f17a2093c62b8c93044a126c47a89a50272082245dc6c50c2e0f3431483bf095619542a783050e5522e60ee81df031632b445d8617077e1e7c1318a0918020f340f183c70c3e0f4405b82a30cae31ec3c68ca3117203945e88a15190e0bac16d80b70c2e18a425084b115961d7455e40b983c607744f388c501722a42469c6c50a9e13e245dc3cd078e0f441df83dd1a0d22e645c875b0eae22ea45cc8b90eba234a3fec63d0e7e19f23f1c3850fc61ff41a442af855e1d6c3ac89f8855f0abc4e74d078b222ec2646cc8d104534160ef81dd03c223542b1856f127233d449f4d018fae054a0ddc1bb098e0ad42a983b7032a1f2408f884f0362053a0ddc2b503751fbe15a856f06420db468081bb837606d43f74d0186da170c26382b50ade0c842a981b3015533f60ee89cf03be0e441c4811519ce2b7a66bc11f0ada335a67dc62503ba0c7418c89a913721b8c4054cdb8c4a0f340ee885f10b21e54379874f0d961b7c66d4cf58c2e0efc38687a099d307740ef8381070e270c3c9cce702291e0e0ee81df02c6339c08a81e31146131c1af862503a6159c5b78cc513ee1dd43658d2f0f06215c3c9882a99cf185c1df870f8e1e1e82671c617077e337e3d08ccd0f3d336e3c189f699af014c0a949a383be07844d14cd38dc21b7c0984ccd8d861dda665c6e31309331e0f181dd11360ad44e849f583ba077c4e9816512e11f860ee81df0fc123660ee81df03c223640b288e6931f263c0b189f4998b058c2e189f691df07740ef81e111de058c46f4cc183ba077c3ae87590c4527560ee81df0eae1f863f089d49977195c3d04b0d99062c32659c5e90aa932ae00d801f0901329e2e581ac993f0cbc37187529923022c00148cf811e233a644c08d14c1320e21584cb217d31ee35e850a98eb1b0c3bc4c718d7e1e243bb4c6d80520ffa634c4cd0d75254e144864705ca123434e89530d413186326851b101d3156223806e989f0a7c14b83d6946700bc519476f8c22184c85f876f084d14d613e80c114120f64246802f016214d405a498783e2261c1674ab98c8e2ae2626c4432141099e1ec82669887008c7f44c3b8c9e2a8a61ac29f01ea0f5c618c15500f11b7635f87890eee1dcc1d186dc985300fc06d46818ca2111431f8680984f001c0574c2383be07741ab90a497ef2fdc042808b18012fde5fb8087185d2036146880c983f020403d802704a1303e012807a91d707740f088eb027a2792605c5370a7231f2601c2eb02612fee21782230d052fa60f181dd207d2f96362906c97b3041c64a4bab8c4a078c31481e100f20204014845e97472e8c046808917ee28460f181df14212ea601580ae97472e8c30b81e303ba077c3148bab0956037c06d8421000a002c05781dd03be02240478c011752061a5d5cba303c6077401f80d914260a340448bab0c3b078c30e4ba39746078c0ee80db092611e45eac58308dd2ed65e6822518b52e8e0028ba303c6077c044808f208e30025d7c73f0dd12ea60f181df051a096c0568baa9747002c0ef81dd030e00f42c18ba31752097c146808917572ff48648c08975311e40f181dd04b6037c5d2c49308dd2e8e00281df03c6411a5d0c3cd07a2096401c8250973b103c64947ef829e2b143f74997874e0ea44cb80ea8387179c1c881c296e742443e24a1984ca07c24d1c4fb026123ce0ee81e1134604e447948b183c6078450c890100a222c25b1c43908662f7a5b0c327043d2d6e1958323043d2d6621c83ee85cb00b4816427384e60b925a6c44f007610a2372c07900fe1364372488d914204e44464b4980fe01e42b984d90c552d162518a23886610324c8c2b9057a26422aec3210ade054451180f08ab31574308855896870f641ed86130c22117a59fc47b08fa208a105c3250572082c12b473986421ce22fdc5fb03a115ae2bc857108550a1e32c80410b5a16ac2f5854b217d0a16307861b09610a06143828107ad09fe13f828507ad0dee1bd856a967b196402082a101b20e746274113822602d2563c3db08262b1c62985cd04cd2cce26b8b970d752c7e32b9074963b14e42704b1b89b2040a589c1a1030d2c4611a8027007219043298b9503f60464546c21f07360c8c03241258072009c092832d064e2a340fd45d984ea0982092c0790bb20492587c23307ad2c36232842a960b13ec099426d84c2098c139826d05360f5a555c27515552bfe320802704962be613b81f895db1b0c3be4ad98c822b5e32790749557097c130894b15552b4e21983ec95a3140c1f84acf8736))) (q (ReplayFast.packedGroup 6 0x12bc42c87b7229a078c0ee80e902c6228c30b81df077e065407785fd0132026c3d187af0d2e188c3c287550f3e0aba0c9c1e303ba03a4087816311460d7c0ef84c1098e1ebc3ce868f0f4602644d5410f81d2078c0ee81d303be18a41e881e1139e242445b8193021e0d941da87310f5215bc0db8c71118604541c881bb08762cd20cac7b70aa645340ca80ee836f078448483b50e6215bc3d483650326078c45b81dd139e21ec07481d303be0f1c30f86e3166a1fbc15a84c703762ce41c881b703660e341c4878d022a157454186a50ece01140288053144e2c5c0cb820a8dc707744e7887b01d2185c0ef862907a20efc3718391022a1aec3cf87a10fbb193c399c6c320d91b8e0f08909076a1cc42b78365021e064c0f188b703a618a41e8843b8876197435d46078b861e1a21dc7a9108a1cf459c884b0d1a12bc1568a58876b0d94087819303c622dc0f0890901d218941e681d319fa0ed45e187530cba066c59a882d0cea289c040805117d50ed60748cfd06ca043c0c981e3116e078448481dd139e074c0ef8c71118604543d283b5166a0ad40dd84af0c0215a442c8b2d0f0e1b7c59c43b583ba077c0748c711186243c08a4365821e064c0f188b703c224240ee89cf01d2074c0ef83b506260c8418c86a50e622afc67381150bce0d9437086e30c462cb42e185690f0e0c5442b8099013620ac52c87af098e1a3c59a436583c22424190873106261a9443d86251365043e0f0890910f61894365810f06260c8435289b30e61043e0f188b706ca2964156819303c2242407481d30876181c300856f021e1cc43dc8cfd076d10ee1e3861f0d961f7459c878d03c622dc1b28a5901320ab40f0890910f603a431281dd03be18a43998b17105e180c2e085bd08761ebc596804500a20fcc51384650a4e1b1c0cb482f83c622dc0f0890906ca29643998b1701320ab4365819303ba273c074862503a6043c3f487db0f7201445628a27029e202c0d987310f520eda3eec1e3116e0d9452c8099055a078448481dd139e03a42e187dd0e6215bc190882f0366265a3eec6cb03c622dc1b28a59055a257459a87a70326078448480e90c4a0f340e9875319fa20b433a8a27162e0c7466b83b686cb1b2c0c981e3116e078448481dd139e03a431283cd1376188c3d385c306ca0ecc15882b5144e2cd4416868f0e622c8c2b784c1013603ac43e87db036a2b140a743659376188c0f188b703ba273c30b862912ba2cd43478b230982026c3ee914d01de02dc05d83648fbb078c45b89bb0c46257459a868f1646064c3ee811a92bb170c3d3819303c622dc0f0890903ba273c0748625079a074c0ef87ef098e1cc43a98cfd0cba20dc41d883d16161f24257895d0626289c352880b19ce2c5c08a856d0bce20924ddc19303c622dc3468697166a2c8c04d85c113761f7407549bb83c622dc30b8629229a213c05b84a106cb12c4593419381d207744e78161075a0ebc1b4819306ca0db452c8abf16721a3459a89bb03c622dc26381e112121894079843b0f9215a42b7883b165a1cc435b865d193d26ee0f188b703c224244d2c0470005263e3c384c10e49066e15a84c7033526360ef81e3112a25b407482ad056a253c346879c9187185c1df879e90ff1a2c4ea477f81d225ec63886cb03ba077c0f0886310fe045466981dd03be24bc1c885dd03c6224c46c8625079a07843f089d50b6a1dfc426885510b62c2c3ca86f30ea2197441b896f0cee19d4461894492f731c436580e90c4a0f340f181dd03be07840b4816f111e218446a887f022a1d742ed8387117e25041b08781109a215442d8b0b0f2a1bcc3a8865d106e24f433b86751186249245fc1e103be334a45dc34701d11e760ee81df131a058c4f9405783ba077c0748617077e1e7408a8625079a1d4447781e303c219dc33a808112f622ec0288057117d25ee0ee81df1292058c4d4490f9172243a4aec051063a03cc0c984ae921f18941e6875103c622dc0f089090cee19d451388c38102014445dcbf30f222fba45cc62907a21cfc35d487f8c2e0efc3ce870b18f51cc60748731166d188e07481dd03be188a3f1c3870f291cc60ee81df131d1a9607481dd03be2b7c4dd816512b903a60ee81df031603a45048c0081d322e431286170c52187c04888bb0fc612441ec8a3b0d8e1b0c2ab81dd03be062c62b81dd03be062c45c8c711946024445d87e30c52187c24883d9147618cc1df83c7079a0f443638bb10d8632a4312874f11861a940f181e105f60c245808add12be22cc4828afd15ca0c84398835f0b6e03a2352c6290c3e124421786a500822e72352c42f0d491f8e0ee81df031622e463883cd078e0f441df887f14be18bc36386c3176232a43f18b2509c2230e29d8c568d4b1a9464d844517391a9639786a48fc70f3431288b918e207740ef818b10fe297c361874f077e0f1c1e886c71762328c3aa8bbb03c6074c30f81e1191e149c23f89a516422da4461897b13c2243c5b5835f0bba16142b787e290ff328c312861f07b20f74647852708fe269443f4a5f91721de430b83bf0f4222e40ee81df031622ec6388ca30cae18e43be8645190e323c00d847f134a0fc251dc7770ef2185c1df8cbb0d231a4451d49f98cae18e22fbc7770eea1b0c2fb49a5879a0f1c1e883bf09f6140c59d8bb0918b) (q (ReplayFast.packedGroup 6 0xac418e87c50f922b1441d86b713a219d40da89c6823f131c26289d10cea271a08dc05701d218941e681e303be064c3bf87530236058c46c8893023e052c26384c512de19d44b2414b83c6077c449894500a20ac40dc80f0823f078c0ef8893128a014418e81dd125e0f3431287530cba06c40dd896f106e20ec08f814a8377078c0f0867501022f320dcc1e303be224c4a2805105620c741e686250ea619743e287c9158a20ec35b896f0cea25940dac56d02a5058e1e6862500ae1dfc3a9865d02c61bcc07481e303ba077c0f0816f111e23540da8925063a0ac402881b9127a19d4498856d098a06ec3f5822f0416325c078420b83fe07740ef83d1077e02dc14882a3125106ee0ef81e303ba223c26281e111aa15b430b86290f92204c078843d016e101c25184b3126906e60ee81e103be03a402b816f11aa078c4478051106e20c441d885b0372341408a875d0fc506e608f831d02a5046e074805703260f34312877f0ea6197408d880b0372078c0ee81d303be2364449892f12de25942ee87ab056a131c41b856d00a620ec3e48813105603cc21f85b30b6240520dcc3cd0c4a015c3bf87530cba03a40f181dd03be07840b8816f111e235449e8931056a131c41b856d00a620ec3e4881301e610fc0dbc01d000506d602b80e903ba077c2ed85d7022a33d449c419383ba077c4fa816f127d058e02b8625079a1dfc3a7411b80ae18941e681df023625c43bf882c8237015c0748625079a07740ef816f127e25ec416405781d218941e681e303be015c4b6889502c60ac415a89490f3a046c398882d0cee22e43a8411b80ae058c07481df12da078c44a82b50f3a064c1588949054e255c1d981dd1276078446f83bf0ade046c0a88139104e258208dc05702c6263431181df03c62254156894f01d225b415a879d0d1e25f42df83af0f9e182c08d8784832b06c40dc90e902a1064e0ef81e3112a0ac44a481e111be18a41e88053037625da0b1c1dd03be015c0b180b71276078c44a80bb130205ae30b86290961058e0ef805712da22ec0f081df00ae237c0f1889502c625b407481dd127605ac4d241838cb21df20b1c18302c6077c02b896d03ba24ec1c281e3112a18941e681d301e21f240ca81b50e621d3c0c9856718e2256c5e2835b076d06d60ef81e300ae22540b181dd1276078446f83cd077e157409c830912c106560ef81e300ae22540b180f10f82216c3e4896d03ba24ec1c281e111be03a437981950e62157409c813b036a25844c487950e3a04520cac18303be015c4b681dd12760e1443281d30326082c1db835d06b6253c4ad8693032a1c140db420b83be015c4b6886501d207743d587a5178a1e7408a87670d1206de3858638832707840ef805711be0c4c18c896112b6339c0ca418382c6077c02b896d01d2077449d838503c6225431181930bfa16fc2dd87af130a046c67181150eea06dc1a280f10f82082c42d8182868b07840ef88df03c62254029804712ee0fb41f98d028417046c0ef805712da188c1b087a703ba24ec1c281e111be18941e681d30f861f2430583b70f020c84365874f0e6106de671877503ba077c074811b00ae24ec0d88c808327188c0c9811b8eaa185c1df81dd03be03a43118057023625b20c9c1df00ae25b41b087a702c6077449d838503c2237c0748625079a074c3c2884d10ae216442d84af06260c8418c89610e62256c67381150bce1e5441586f30ad2332c3a7416383be015c4b681dd12760e140f088df03c6225407481d307a2182430184c1098e12ec3d7879d13021a3c345862312a2058c3c28859095e0c7419089490e6219dc634416381d2185c0ee81df077e1d5408dc759021f1e7c08a405781d2077408788ef02c6046c0c9805707520d1467487310ade06dc3118cc50986214c562815301d2043c0b181dd03c6228c477811b0326015c1d48345036e331431184c310ae335c4ee885516160e0c4da83811386011402889a90416197433c88370f3906de074810f11de058c08d819300ae07740ef8387022a0e0c4da83811386078c451835f036e1e741b287a30d2607744348617077e0e263cf87a10e3641d21b2c4c7013209a43f98a5b0f9220cc07986b7008a014432e820b135106de0ee88690c2e18a41e883bf0d121aec3cf8ad70f41064e0f181dd01d2043c0b188a303be1eac3d3879d13ee1a2c34689e30166026c5db411b83c60774074810f02c6228c30b81df077e0ab415a87a30f3a1a3466f81e303ba03a4087816311460ad43ce81df055a1e8c34789e30d1a3314311835f055e130c42b87b90235015e0ee80e9021e058c1af88ef03a6077c1e3861f00ae17fc30085630ad215bc2b689f113de1cc44ee8cf519f604542578cdb0eaa330436f878c80af0774074810f02c623bc0ef819306260c8418c89c30e6226e46738115032a188c66287751982130c42b884d10b606dc2f089f10e2a015c3c1879c836f078c0ee80e9021e058c45181d31056131c3ca879d0de6015a0cac625078e187c2b386e118ea1e320c9c1e303ba03a4087816311460d7c477862503a6077c3148801076e047c66b89dd032606540db8553198a17042de87af02a627bc345804507e61e74232865d033506ee33c86ba836f02dc0ee80e9021e058c30b8629094a12c44f3419583a6043c1af88010326) (ReplayFast.packedGroup 6 0xd843c2885710b220ac25784c1098e0ab4499893d0d1e1e8a079c0ab070e015c2ed875d023603a40b481dd03c2077c0b788d50642078c44787a90c4a074c31480f30b6616c449989370d161a5c49e87a3056a0d740cd84af0cba197c42f89310f2a0fcc35186f508be24d4209893881e703a402b80ab02d205bc07883870bb61d7408d81dd03c2077c46a856f0f520f340e983bf100a216c3ca86f30dee0c2449640f183be078c0ee888f0982131c499868b127902ae08d87a900ae03a40f181dd03a6077c46c856f064202ac63880f102ca16dc44d88c3022a176c0b1805703ba077c07480ab0c8631c4078816510ce230c08a85db03c6226c2db86cb023623642b787a903a6271c07984c11056165c2c98467109234844e587390d8208c431c84151a2903ce02b80e901e205940ee81df015631c446181150bb6078c44d81670b6e046c46c83210ade1ea44e480f3037207740f1889b03a627442638c8c821f054c28690890f9d03ce0ee81e3134a226a078c05701d207740ef892f03c6224c46c80f1008e05b400140f183ba077c07480ab18e2230c08a8057125e17740f188930d96046c46c83210ade1ea40e980f101e625bc08783af055a2534347868d12ce263c3f0410f83be074c46c81e31126077449785dd01e625bc1c881b50982052c43f896681e70ad426381b481e303a40558c7100ae16242c380ed1a4102ae0f181df00ae03a40558165112623641e3861f01e216d42d985b10b0e1f844b5878d01e60144087894481e703a402b80ab02ca077c0f1889301e625bc08d88d902a202dc05d816b12d1043e0ef896710c6078c4498053008e043c4b283ed032e0fcc3638cf282a3078c0ef8893098e0ad41a1410f83c6077c44986250c520114029906712c903c60f181df00ae03a40558165112603cc4b784c7056a17740b6811b11b20c842b787a903a618343e589a5032a03c2079c1df00ae03a405581650bba046c46c856f0f52185c0ee81d3077e082c0a8894503661834412882b0f961f5c40c8857045e253407989670d1606ec08787e0845f082c0f181df11262364190856f079a0f4434687e10ac225640f98153008a014c12c867912c903ce0f181df1126189431482ad013a03cc240804500a60f7c4b2867908c906ee10581df0d1e1a2c4a887850fc106ce02b80e9015605940ef8151128a078c44984c512ca19e408f415181d2015c0b2820b03c6077c44985dd02362364190856f0f52185c0ee81d3077e06ec26089670d161f840a8810f8eaa1d5c087415182ca077c0f1889303a623642ee820b037613044b3868b0fc21a3c4a880510562052c3c281b310a62b140a8420b83be16d42d987e10d16259a0ddc051056206d60ca860d0f9603c20a5c1e303be224c0e986030982259c347868b12a21f8425788590f0902ae08d80e900ae2364190856f03c607740ef889b125e16dc0a589a100a206d405584c1098e27244e881b98d1e1e8c1b480990fd106d60ee814b1342078c44d811b00ae03a430b83bf036a130426389c913a21e843cf868b199906d646c81dd03c6226c02881df125e16dc43383210ade1ea430b81d3078e187c1df8d0110b220f4306858f09861f843c687670326274408f906d0c9e1e820c9c661106d052e0ee886703c6226c07481df0c520f440a58cc7055a1e8c34789c9098202ac0c986ba8297015c0ee81df125e16dc0f1889b023603a446c83210ade1ea40e9814b022a176c0b189c7036a06e405584c1098e12ec4e489d113961a3c34589fd0f461f844d783690f0a0e3c5ff40ab81d2015c0ee81df022a06e42ed892f0b6e046c46c856f0f52189430b83cd03a60f1c30f83bf03c220ac42b84c30fc21e3463a87790d8e02ac1848557078106e61e3861f0eaa1e344ea41b583ba078c44d81d30cba19e40da416380a61314646414b80ae07740ef892f0b6e219c0f1889b023603a446c83210ade1ea40e9814b02c619740c981b58fb227420c9c617077e19bc3d087330f3d058e0ee886703c6226c31483d102c61aec4e841638c2e0f340e983d1077e131c3068d010f421e7c02286c304ae096432b877c829703a42c68056823f18a41e886ba8237015c0748625079a078c0ee81d303be078408d81650b6e05a444d88e713a6052c0b1880b0ea620b44e3865d023e27442b687ab106e20ec66b882b0626176c3c986a482c7052c02b80e9023605940ee816913a618a41e88163198e19dc35d41638d96046c074805702d205940ee89d3117e1f841b685b70f0e2154585884d10b6077c63888c3022a27542ed814b03c6226c31283cd02c60ea43ca86f30ea2197433b811f0d6e27420b1c6cb023603a402b816902ca07744e988bf0fc20db42db878710b2215c0ef8c71118604543d2814b03a612bc0b1838b0d49058e0ee886703c2239c0f1889b0c4a0f3466b89c70cf61d443898a6e8297015c074811b02ca07740b489d303c2239c0f1889b0b6e0f340e981df077e268418e82b100a2052c3658c71118622fc08a87e10f4a27541b6878717e62164257838b0d4a2814182414b81d2015c08d816903c207740b288e703c6226c02882b113a6219c31283cd03be1d3c3a9864f023e052c079809901361e8c4e4869720da1f8438287090e0e1b0c15783c11901052e0ee81e311360f343128753023e19740f088e700a2)))) (q (q (ReplayFast.packedGroup 6 0x882347c3d706021a3a349c039043d1a4601c868f847a087a0e5c5ef03951a3624d8e5c8d0b00e434246898d1226dc09c88fe8d17150453e8ea68d1304fc09e88e283a30e840e8467783c2077c096466f8576040a32fc545089605b2145c28b04de0f5a2b3c38d0ace197c3378e9f0ceb189c800466f8ace007c270852907de1996217816c8cc30b6c300465f871a159c00f865f1d2618ec53e8e9c8cbf0e342b386310cbe18ec74a81511aaa00e453584ed1cb9197e31d8b1d003e29f4727462786722822311c1ef07de199436c460986724002300c1ef04462f84166456783fe18c473786011706159a300ce6f1cda2c7472245bd848201fa1c6c62f00de13ec2db838d003e16f474086011d2e0fac294854f1d56394417e85b114ea398c6258eac8c0313ec24d89b1081a14a41f08bd509e116f630084fb0c5e0fac2a785bd081212ec301cafb1c85180600f84fb081218042d88e5c8c0318bc2fec83507d50e362db84fb0c5e39a4739838d0a52042420484f71cae160c31d8a431ce2126c736854f1cea2d7472245b789f60ed400f85b70812176e2d88e628b6f13ec28184091cbe12ee00f85b0876b39cc2818e6e80df10ec2ed85d700de12ec21d85db0bae01bc31d801f07de10bc5de84790c5a16dc215803b1ab227fc2d883b48b6f153c75385b71c9d01be00f8e810c7639fc037854f1d062bec72345d78876176c2eb801f177a11e41f7863b0c0210cc2fe8ea48c0318ec74a815104fa03046aa894b0546008c15d80b08bfb18ec00f83ef0866131472745d78bae39ea2edc5f71cda18ec73881511a9e008c01d8bbf1cae16c431880130032353c01d90508877176c2fe801f0ade3a7c31d843a8bff14dc27045fd8c6239bc2fb8e6d0bfa2b6c2b3c4e30b26159a2fec4e30b26164472b8e7705ee08242fdc28d0fbd17de24d840d0c7610cc73845dd8032353a2edce691cfa175c73d801f0c7639fc270852900dd175e00f863b07de10cc73f45c1844e2f3a2dec4fb1d563a0c2818ea102120fac2d685290292394c17b81448b6b0bf42da45b7803e0bf431d85b58b62081c11282271ab23984011803b177d16ce0aa807e8b63023c00145af85b62e9a2d6c02b0265163e2a08e508b1b18ec25d8ea48b1308944ff8205085b099421645878b8a18aa2b7c01f177a1b4c271406f8c5a05441f78d51085e01ba2b6c03b089e10aa2b3ca6b1cad15762a784f48aa7164c18f44c788d6138a262c2db0c4d130e01d84c18212277a25dc227094b081421fc28d018110f60f786d10cd510ee74e83c1844e0ede16d81ee876b398413281b8876714e454943af851a0fda1d5c43310810ea617b8a00874f203410443a585da1c9a1c7c52905da1cb4393438d89f60faa1c5c2610713252c1ac434d84f20d321c3c59509c90e0e2d4805686d3041c72b4365868e0b3a1afd05b0afe15dc212435b825a417409a4345811a22f21a1c08f13d10c8601f8aa8824b08d4092431d8c9a2b1a18cc02b12450c5601988f88627023454042e586da0c5215ac03313150ac614d8a2c855f299c82f42ad852a2882153c0230df909563248b3084a7193c3fe4231807a43ca117c64900661494850421784aa0f2c129420b84ee2ae20ddc56f0e7106e60158916836b193c47d41b38c8e2452055c3990155066e32c8a9a832f19445a641958c8e0b920c9c3a50bf505b632c821682d328545884167866a26520b2c64512e5058e3268c5282a7160c29484f882a300645ac414b87b6196431c411b8866428a08ac5af0c1e16b2079c541081d03c62e4878c81d30dd43b4878c81571db404ec5ed0f3d015e30b81dd03be0efc07480f3022a337c0ee81df01d203cc08a8057015605bc0b480f1013a175c49c811b10c2230c3b386390d26098208dc617077e1c643d040f18eaa230a04ec1dd03be03a407981150236015c055816903c205bc46a856f03c6223c3d4861703a60efc0a583a7070224b40a8809d12821e1442b882b097624d42fb879e813b046c3d480e900ae02ac0b4816f03ba07840ef88d50ade052c1d380f3022a0e04496815101e21fd41d581e3111e218430b83bf02a624cc04e87a30d260e2204ec09d04d1054e34b826082a307740ef88610b6a16cc4a089330c2e0efc3cf87a10e361a420a5c1dd03be03a407981150236015c055816903c205bc46a83210ade078c44788610f52189430b81d30c520efc0a581510f460d7407885b50b6616c44a08933126e1a2c49e819b0cba197c498879f0f420fcc348865508bd03c642c81dd03a6077c306878501e225020a8c1df03c6077444781d302a2183426084c712661a3c49e415183ba077c0a9414b823603a402b80ab02d207740f081df02de235419081e3111e1ea40e981510f46052c0a9c5b50b66250434b8932829703a40ef81dd00ae02ac0b781d302361ea40b481e3111e078446a832102a21e8c07981150ade218430b83cd07a20efc0a5894101e22094585868d0d2624f415a87d90326154c32e892506b61e7c3d0892b0ece07cc31c865704a105461ae82ad095d052e08d80e900ae02ac0b481dd03c2077c0b788d5064215bc0f1888f0f52074c1b08785095e215c15a82ad105624f43d184c10d1e24ca079c11b01d2015c055816903ba07840ef816f11aa0c842b781e3111e1ea40e9875d0bb60e1c07989410b6a) (q (ReplayFast.packedGroup 6 0x29ea42ac2fb14e920c62a4842a8f6f191441847a386521d4a38dcff701b2098c2fc8397039911b629c8003141611b427247078c8e1c6c3db87a30e0d214e763810b1d5d21361a982629097041c3f447a38f6e1c6c3d186450c8e3b0a3d1c6450e361edc1d48a0b093a191c3d14849820e3aba422c10b1dc11ede322871b0f6e2124422808f0006006c33a8de89093191441a48458c8a190c772483d82123b8241dc1091da920de0838eb0906b041c75948338c863e1a418c6431e551ede413871b0f6e1914416882f898a04247c147b78c8a1d5c413871b020e20b43db880b011e04247448e29093a06c452980c0905b0424384482b82123ed23a6c1071e2d0386005826301c20ce481e45698c8a1d32087c56905aa043a413c5391361209629c88ac903304240838f1a902704fc064480b820e042479347ff8c8e190c31d8f768ffb042477a47f582123bca3f5c1070fd51f66779810b1d711f16321863b1f3d1f0e08487d88f07041c75c475d82123b1a38dc783003e191c31d871b0eba1f0621987e48e3718ec32186470e361e0c00f86b71d960ecc7bb471b8f06007400f86470c761f04219871b076a041c0848f0c8e371c6c6f247c1820e3c3a38cc6470c861c647094787820e1f121a4c7ff06911e0e3c18109020e191c32187870006023c04687d91e1a13143e147878b623cf23c1c78707661e0c08385b10f251e1e3c38503020e1f0427687ef8c763ae23c3c1070f8a164c27285390c761e1a3e8c7d11fed1fae0848f3a8f73191c3dc47e98c8e191478447e39ea61d5c73747e1820e37fa3ecc1071d6d1f3e0848dec8f9717e40e647b78036000c0438085098a1eda384c6430e111f1631d86431e851f0e08481071cbe1d5c78d47c18a062c723dcc6451c151ede78b87571cb51ebe78387571cad1e8e7a787571cd51e7673987571ead1e563238ec88f27190c75d47878c863bea3c1c50314f91e0604380028eff041c78647758a820bec0a34141829205023b5c4c51df11d9e11281ee8ebb04247b847598e5a19aa3abc00b0e251d36321863b1f7910b60f6842d07ed1ce611389c48e670884192821c8e6303d4056471d851a432238dc00f001629ac7574719801e002c5358f108e2b0c041104713942618b414e8843046229a4090470b843a088419282588e1319147db4707821219147af443d845610f2382c2db130d1b8621a84ea8da310d420646b78a0613b21dac539081d03c630786190aa902ae1eb90af0c4a1552037c0ab01e20ed403746a589f62102247c48f0c5516d62f58c58876b01041da443b8a52066a1dac62d16b628241b782ea842f10bc24989fa830310bc294816c80df03c405582d30c5e18ec0c0810900de13ec27a854f0a8a1d341da801f042e0e3431784f50a9e18ec75385b51c9d085e31d8e811cfe3a0c397802b1cfe18c430d8011042e354420d822b087228da1dac6311cd239c473a8e45179e08a40bf8d4e830302ac31d82d308760ed40c0801f071a3a742818ea48d3f089c1128d588c470684097461b8c6205fa18fc61b0b9a0b020c0ce810a0639f20b3c0ad147a02d208ec00b000e113c03f40f18156060431d8167021218bc08e84fb09ea13dc2f485830a5209f450480c106de0a5407886ad0ed60bac19786b70ab6188435d869f08f226c418f8e5c8bef0cb4544411d8c760b4c08e85f68bbb10e4420411d82ce18ec13e8a090182252c1b78295023a1772302c1df03c602b22eec62d186639c41eb843316b600e42ee83ee8bb706440bb437986f20ddc35283c506f20ddc08180ac82cf0b4c0b383b50dc218ec2ed8e9d003e18c42d88e5f14d600e46ab822b03dd176e31d801f0a063a940f88265023611e40dc85da82cf0b4c31d81670bef39b474b8e950baf007c311423b84760f5a2c6c22303dd0606055858d0bae13ec0c0827d0182252c1a682eb07960a8a0c0c62f01e3042427a84f70bd209f4504836f01e217dc2d5818105d600ac196812e8bef249c2e5869f016a02cc01186048b1b02ac16985f7076a007c31d858d0a0639f41c68e9c8b1b163474045f781560b4c31d81671cda39ec74a85b7803e0e3611381ee82cf18ec2fb856f07563a72089c479022502ae318838d0156059c02084c109f6059c20483b50cea3a7c7318593011e16dc294899b033516de4568e9e8b5b121c07f80b0835700ac24781ab0169059e31d84fb0c5e1c142d681670b6e0fac36884f68e0b18ec08483b50dc219d474f8ea50766394237ec04113bd1b8e01581a904f202b2370ce970a063a4a36fc3a30e451b4e14d82208d4b02d426a80ac8acf0e4c1eb40ab871a18c42b3807301551a2e1dc83c507860c2412c821e841b18bc316820c866f1cbc0e74215851a264c0f7420d8a8a15ac27a40ab8ace02ac1c6411d803e0fbc21984351ab216c43428e60815718ec3178109041a13e41f586310c5a282406089df067202ac10a80390e560cdc00f811d0d4a1a2c8008e968d4b393c0a88d4a866f39b472286a50a8239d2106c1090a5218ec36986a5023b18ec01586770c6209f406089df05360a5401c820d042a00ac5de8479016202d430281a9023a1a7c1eb877b066e1cb436a8e9715263a92369c63b021218bc2d684f702ce1b462bb85e90ab61ade318862f0c5a282406089df0156085439146a59cda2a4c73846a3872a) (ReplayFast.packedGroup 6 0x47a2d4c53b05f6020c5f88865059a073c27d82d30e5a22b43768b88832b187c31486170c0a0984248819503571da4350411f810626d408f81aa889b09dc5b843e787ce000a0d5c08307be001c4da82770355108e0058007182d0b961df83c708450a664568593011e272a0d5c61f0c5218145384195936a259430f85a88227044c17286550106002c003819502be1ef400e801f003226bc14c896b1c1e32fc6c6827d14120304226894b035616b41ac862b078a22ec151496b82be04544b2429982be04544b28e0f1eea32fc6c683470b2e0a644a0c3c91cdd1ef62d8819582260b9432a80830016001c0ca801f00321dfc4a281191281065608980830caa003c63d8107192a3cf44da87050efd044e08982e5032a16c435b87bc92cb26d41df8007136a09cc4b547bd803e00040418655001e18e435e86c30de6164c3de8965129224ac7be47bd83fe298432a800f0c721af437987bd126225964b28ce113691ef600580071ce6046474041958106195400786390d7a16c400f80190d6e36445f589b48227275400c801f003a000408386550106003c31c86bd032a1b0c08989e3001613842718529085610bc1f484790f7a16444a847bd800e0a243de81b293c7380c4dd8e06832b020c2818ca3136a3c42089c00b000e35d469b889b0512044c0ca49d585ca041c0418655001e18e435e800313c61954041800f0c721af4083800b139227524f1c9dd011202346e78c2f136a2824304836893c30dd41ac49dd811a398a4eac93107523c7a4e8c00b0b22034a3acc2d30eb21bb24e4c50310c5215e32a885685cb0b944e486550106003c4d78ef918f63bd44e889d3868e40024e8c2e50f85273e8208542939714a44cd90be9393020c1728ec7138f31bc4dac00713910b9632a8083001e26d44e386390d7a0b924e4c27304ee07e45578ab685cb27241a38595137231e42a98763011e0b924e4c6b71e05271e4da86550106003c31c86bd12b6270e48a89bb8b2226e628184e287070efc30f83c706b20e0a4dbc27703f90b9623f82e502ed26d604189b38caa26be0079074885b089c21649ad93b20972494c2fb125126a617b82fb1f35269639c87ea934304240838f3e8ffb3be435f87fc932f042477b49958362051a4c9cbf1059a073c27d896e931f112c3a4867c931b041c7a6498b820e3d2a4c4c00b0c0126160838f4690b32164390497d820e3c8a4bdc1071e3925de0838e4292e7041c75e4971820e39924b7c72d146125b60838f2090271654409496b86b2015a08cca150231259e04680891ba525967ac86bd1ead258635e873f0dd925760838d6092b7041c75f495984ea2dc24abc1071e2525460838f14929f1cfc390494d8b2e11d24a4c083129107ee1a5827904b904665528caf046a046410f81fb056e0e6c5ad83d69293001c1354237972a08dc0fd8a8d03f1215e393872110ae42fa4a2c1071af925061358818927f1dc449ec3990f4124ee55582750c0924de17381fc9263002c497ca13053a0aba135c2f7059a09ac103492d8dde1b9c19789ac92570d1c68b49299d7a0bdc79049278ef6249616986ee9247165c409c3470e51020e38380831026245c0838eb50c861adc776491782123baa484ceb502163baa45fc2270255204e04188131212007c31d86430f06245416d88bf03de089c41b4915820e3aea484c8130106191c42447958c761e52409c909003e1c14409490990261adc04186470eb9204e047800b1026020c484490f83c2187c1e381df079a18942938c029213190c3fe4757821235aa1eac34707a9020e08480828e330a4406440838eae1c6404182f70c8e041c786808f0006007447fce0f11f7267406048f9803a383a3f1c0191559123e0838e5e8107020c3ab87190fc6191c045877e8107020c38c875711f1020e24787570e321f8c32387570e3232fc157828d0942041c0418f0c91f3191c7a947e38c8e1f8a247c7190e0e1d5c3238f66890f121c2474299800e03d459e88b911f20a2c14c80ad03520f5a0aec28d02b91d5e00f87050ead23e607a800b1fee036425481cc91df190c31d8ea491cf11e485148e38a9e42fa3abc4bb0ead237e25484a70c5522ee2a884a9217d1e1e51490a28eaf1c64083864302123cf238cc7190d6e1e1c3ab86470752228e0838f068e33191c32187870e0e3dac00588a30002007440987189147190c32387870b62041c788478791aa1e1c28184c68f0f190c3ab88d5011e2e2439c87869027164c31688ba8f5f1c74060479d8a0615ba3abc64703fe041c3ab879d011e02343d7479d8eae041c409879d0d6e07fc32387ae8f3b204c3ab81ff0c86191c3ce48139146237c47185030006007408387570c8e37dc3238c87055e2824146833909420b4440984e091c7041c32186470eae228c78848df8eae041c32387071e16228e2c98a608eaf041c321864711aa023c04680890eae228a46cc06f1bb9235600f8002898f000426383f0917f18b445ec00b0cc122ee5c9847682bb12840ae468f852a1a3a45cc00b000e08f461848b7820e37da451c06f1b9d1a3e14d868e9137138429488c9217d225619d887c91270234001487f820e3c2a43dc27510d30bdc433c99d04bd11362a4844d08552196397853b039d218e5c383ee90c30bdc809485f8ef61baa42dc63d1f1d21663938857873e))) (q (ReplayFast.packedGroup 6 0x1c3bf82330a760bec5af89950672098c0908295053631141398e6c846734447b68233055a09b41a9827285ab02fc1ea8083001e41d432b877e846f13b417282370cba0f540078083017e0b54839865b12e213ec04180bf07aa344435f896314da1e241a986ef05c60f5c211c29510350b5616a82e5838602fc1ea8083001e41d432b86b71f2202fc3618914846f070c05f83d50106003c11b82e505ab070c1ea86b705a90b96007808307aa02fc11b907312e23e4c3298fce85ab3e447e8853b05f62d7c4ca833902423a5a11bcad720ea195c7c741c385ee16c400f801d07aa020c47d8c11136a383205fc3e705ca256c45e83e505ca0f9c05f8951117a14e40e1897d15260b941f38083001e002c00389850ca6108c11b81990dc2262a0e1c2e507ce02fc4a48950817f0b941f383a912fa007c45e85390106003c4b2850309fa262c4098a93131a0bec29c8003059a073c16a873d1416051c381883f017e14240e14965963a22f211bc11917e608da45ec3d505ca0f9c0838f3885cb259404183e7117a007c172496581060f541f388bd003a007c4b283e511792596003887f127625160838dfc85430c0c15082208f4b1e943d38760917b22f404183e7128a11b4172c2e51091251645e83e7010625144e1898705a625944b9853714ea1e4405384e105921d8439684fb10bd25960078813033220dc2168782928b11b445ec3d507ce24fc04188bd10fe0b9608382e4927f041c75a48bd87aa0f9c1d488bd172124c60838f32917b0f9c1ea88bd12ae249a45ec3d50106003c32b8813117a248a493c1071e6d248e0838f34846f08dc08c8dc692331a9c33443e58a720f9427048ff8ca608da451c6bd0e7e1b9a41dc83b059d108e329842290af088c10d483b924e1d8a409c6bd13f11ff64218231159e2932172c9b504ee0b923f0cc93136a3c2a3bfccd5136a3d421f2c3e5076916a612581b287cf164c04784e307ce11d2247c49b20210f5626e80e0874f1e443af411f8a76047a1c3c4790aa509ee13d834b04c10656161810282e31af439f8856823f0bf453a411d84ca219a089c223188d038608f83a9023a1944070811f0cb206540b8811313520b441668339068e0b6c7ce89631f310656070811f023a196404183a9074d05c60418819134a05c208ec195003e16c408e415da04a282208ec19502ba044c070811f13421ce42d487eb044608944a281970ada04742f88b06832b047c0ae82f701c20e1c00e819511fd0e1e04180e10b6205c65ec89b50efd05760b883870106044c070811f001e05744d482cd05a20b6c1a38f9920e63e720aec171003e0e1c04180e1023e003c498815d05f60b3416882db19220d1c74f90731d45057649880e102263474750815d055d05c604180e102e20e9e66c89b51ea505c608f8083022603841c383a705f6002c49881711cde32fc04581b1055e0a3448c43a79ee634744da43878106044c070811f134220645ec82fb136a24c43bf848f003e0b440018339010a28243f0414385a60b3208fc0e10226265c08f875d02861964328883b0fea089c2d4414381c2047c3ae8113132e020c0078639028620ec17c87c320060b341a382db0ff9050e041800f01c218e408f875d003e044c4cb87c3117a248c3fe411f81c2020c4e340e18286044c070811f0ca20e1c1d4801f074e0f522d4d003067209841328d12874f0be480182cd074e0ce41a382db044e098c77d86dd1dfd0f5600f8783044e0e9e801833913b209821c3c1430752044c0a180e1023e194400f8efd044e25cc0838c91130e394c0f682db04ca3c04130825f072a0a5c4f5878913c1047e08f814306d30be41d39002823f050c08983a900160a644b940e18286047c08983a910923b344098ecf011e164c5309003137211dc72283391d96124c36e80e082870da408f811307aa24fc31986510286228c29d8965070e25dc2d48fa292ef2bec4b885a91f3d25c64b1896d86722d7a4b2c08312f621944b28b88914719440a1801f0b6225b20a1c8a31eb2050c7aa49638dba098a49fc36907aa044c08f893f12c60bec29d8afb001625c414c8a7512f925c60058083001e18e435f82991711258e4bb896c927f020c00788a31eb214ec1c386391eb61afc4ba8f5687ab0da408f81131d823b6c41b83d50c66194476b8813127e3b6448a8edc927f140c492c2db150924563c4801f0106164c271898709f624921eacec101061fe476c893f106e164c76d83d51db91fe600f870486d324544c987f906d2255e17d853b14e90da61b4801f022624c444989708ff30da400f87f91262224c4b147f98cb20da43fc801f0106003c31c86bf1262041c45bc9dd00050da6089811f1326255c498836916be0ce450488b7139700743ea4915823e24544c9c65912ef002c14c49158cb2020c42487f9122a24c449f897712b602344e8496b8a7622b2357c6b30d5d259629d82fb1325258e0838e66927f003c83947f9803e22f239ac789127e31c216ec7890ddd05c6089808307be002c00389b505ba185c3128119084605c216ec9b504ee0efc1e887d284e709cc58741718aae2c320b7c2f92025050e29d82fb17e221945af81cf059a13f419d873509ca0b740b8816f0ff229544b18142823f047c0cac083001e18e41ef8007136a09dc08381948f7b06c448c411f8ca2) (q (ReplayFast.packedGroup 6 0x1b0c04986250c2e0f340ee81df077e15543d68305079a0f4412b81e303be2bf44798aad0fee0bdc6458c09002a1e020b0c0550d86024c0b0890100aa185c3128555061b0f743ee416183c6077450683cd077e0c12049c6250c52118c61d846080ab2c3c31286170ab6078c0ee8a0d133a0c344488411081e124c06d800b06420f340f181dd03be0f440f0888d0f66012c029805511da23dc12780030fee2e8c049816115be3002448c3210a820bdc672432198fa0be462f430d83c6077450683cd077e0c3419081e303c222cc4828053081d0c860f181dd141a0f341df830d0c2e077c46b87ad11322244206849301b6002c1908ba3000600645838541140e319246bcc0b13ca31ba44ccc570a8232a2448c1e303ba077c0f088911116235c472804b02c2000a448c1e303ba077c0278053000622440b08898961f26740f181dd141a0f341df8c6b060a2c3c02b833906ae324c58b8b2396be344258bcc6b19aa0bdc361808f079a0f4452a8ced1876095c0248002961f26745878c6b03c607745068cd505ee2d546848b17101a3442587c00f07ba2afc5874b1798d62b640cc8cbd098a34324cecbcd03ba078c5068bd70c2e18a417b8b17133a12ac06f499d83c60774506899d17ad2c8630b81e303ba18a425580da962f078c0ee803f133a0362588c3391a2d2c3e30b861f07ba169a585cc11003632f2583c1e303be005400b8c250fee3322580c4a1119d2ab65808aad19b92b7666a8add17ad2c06112822919852bf631283cd0c520f44231825711612b961e683c70c722c245724aef8d8e0f74329906c95cb190455b4adf83ba077c0c44a0783be078428d8a0687f70fec27b4add886e337256dd07507052aae292840491fb19648398382915f11143f34051802e078c0f088fd115e01440f749db802a000a4dec18706720b3a485c6250c3e149c0ef81e1025e00c448743838c2e0e0a480c1dd03c226f448088e9027e242a4dec9db15ca04ec4de49db827a04e44ed49e58a72150468e49118c2e18a425681dd15962444577813913c9013656d8aab19d901260f181e10092229402388f08093078c0f0804d0092222a339c72f0ce52b6e5558cf7086e2f6a475c1dd11d626fa05ec1e303be309a05cc1e303ba02f405c4acb893612846224ac7893a103255fc61703ba077c30f8189030e0d5c2d24abd87be2ae6314861f19e12ade1758676955b08ac1148cb095572d8c5f384351a112aa62c1833900ad2a9e00580d2954b2a6c5198c4d0c552a6e28f85230c552a562f88556952311fc1f840ed8b0603b2546c21f057208822bec5770afa13d2544c2c302092a0e53e8fcd0b2e3cc253ec5930b223ce2423c64703f11a6631686988e7b211c39e4a7b8b2605d2538c3050612195c10e4a47948e31fa537c659023129a628a8a268acf0c8c2b34a678f1231c43b985ed0b8a169a52fc53705f22a545cc41ad825a04cc2e881ac94b7194431c4767802e1d9a52cce5f0b2e3a8a526ca4d14a7164c2cb8fba949b3cbc2c88f26948b291478a85911e1929162cb9086947b00d48584a3b94763e742cb8f1a947716442c98f22946f171c2d54a318c3216aa516c6190b49051e29d81468f971e4478940dd81b21f2c06e421b807a086a514c6c1001613d400286490bc5289e36084f6857b0e6c15e83d6819f02bc26780cf05812886360851909e9284e21b840c940b17142b885e90c55178e2f190a09403022423f847493f316443af45e3880a178c27b49f7a14210042b88aa693eb11245cb867c93e7061c2f7818c93c70adc4f149f185a60b3a4c2c013130927be174911c93d706840b349e984ee219a347c6570d1d0c8636383208dc3190c3704119807204624c7c651131d21164228eb28b7b00e42de45ad804616b2092c3cb02490c660848318838718f40e142a18cae0a82451c63d114526d632389b483ef0f740fb48bb807e22ea153c037054d22d601488b484ab1b0412a456d8ca215b203ec02301ea00dc03e49e7804630d24f1c18f07420a8a4f0c65518f5276619682ea93ab06bc0c749c7828a252416649c3893a282a4d2c03d0022264e31a8912931b00e44ef498b87b63fb24c2c2f712fb09dc4bdc64712ef050c0fe49718d7e2596321814a8ee31e243b8483f8c8641ca38ac657007a0a745098715107d258e11381ec927700b449d495b889e1a0a11dc653046200f450982a1047e08ea389c03d0e252546132825d867209724a4c2d3029204ca47fc64111fd24be020892e9263194c1208692846f00f43298236924f01b46d1480d95aa20345af492387b641b248ac041117b007c330438f8a060b6c36c84e1071e0b321d2c529074920fe118829d0542291a409c0191b291f861ed81988eff00fc4ef43d58082401a0e1c6bd175d02fe05f83d507ce070c2478972817f02fc1ea83e703861f043c140bf8106003c56b80be82271abc08943d587ce070c1ea893e8e071e2435046e18f1209f435042e58f1227aa16ac3390241044e2068113040908de509829d024208c412f8353047e29120e1c1c307ca11b40e14233898e000a0e1c237038602fc1ea82d5124e25c41194237838602fc1ea8083046e0b560e180bf07aa020c43f87e104db09dc3564237801e2b5c58f89310e722e42119c1c307aa249c57d8922838716c41f281c3046e0b5405f83d50106) (ReplayFast.packedGroup 6 0x315c2d3859300ae096c25880b882c3035c0598c2b013231dc32481a7070a11e43818c8102c2146463784ab894229fa0b0c56301af05841c240b387b2026463b86490166099402681e303ba283462f83cd078e0f441df827d04ee230c5fe8c5b01ae250c60940d798be320404c8c770c920f641c284790c2e0f3431483d1026e12cc0cc8bb5049e194463e8c6b0956126c3c88a4081670134640838508f2026463b81e303be18a41e880b317fa230c34e80d70d761e440cc8c7c8ac7026463b8649070a11e440741a7870a11e4312861703ba18a45d18563017a069c0478c568ac702245fe4509805607ae0f181df03d512ce31c86c1157e0e0a1c2c385190212cc2848563174611d2284c50918560e1464084b303c607745d280da8ac7015c1e383bf00162b7c1ac4509870a023464084750967160c2cb859118ae31bc0858ade870b013461581d38942434a0b5c1e303be18a430f87f709222aca04cc09914222ff205dc4a108e502661e383bf013230ac02680bb06b202240838abf140e06dc63240bb8c2e187c02b85ab020e05aa04cc7d50132078c0f0801d002a02ec63241c18212281a05dcbcd116a128c63540998176079404c81e303c21f5400e801518ca2f3450b88b518be02dc30b81e30c520f441df82a309660a44455414d830e039e19c89f0817702ec36583cd078e0baa04cc0b701761b2c30b83cd03c6077c1e3862907a20efc0f080e5179a0094073812f0016041c08482eb00f2315c6378a1503e60f9c62f8c65116a31ac25982a309460a4452b809912a9045e00d800281cf02ec08b84fb01ca2f340738085016e185c1e681e3078e18a41e883bf03c21a2445a851b18d612b4055849d1006057c0a6809b0fa505366378bb90c2e07740e981df0c3e078449a88db12fe14cc2b1814d0f9a2b142848823038216141c883851302260c4b4876d0b49200e63784ed18ad1a2627d86888fa711c42c18ade82c311e463281e303be11fc5d48bfc8177268c0b080bb0d133194190c47f202902ee0b086cb01762ff20f5c0af157a18120b5c1dd03be061a0b0c03302c219344db4161806619dc0f081df0262146c84b800b18b60b6c0b081eb03de099400d860517f9058662d83d9079a078c1df81e1044601e45e68bb50456317c63986530c7e087c56d8308817718940ef861f03c204c40158527021219da028c0510ca20f6c5848625079a02ec3a7816b00a219440b0842b001600142b6816d009a0f340ef83d1077e18fc341835b10061f4a0b5c0510ca20584215800b000a0f6c0b586c715c905ae02883db0ca22c240b0842b0016242a05dc0510ca20f6c584804d0d862b6405d8aa3121d058602883db0ca218ec029405180a227ec026816a809f078c0ee81e1113a013c44440538c4a185c83a816080a3078c0f0805101020c840298bcd17ae2f9c39c8bd280a70c84028868900a6316c00b80031746022c02b835718ad02ee32a86170c52153c258842480a7014455683cd077e0c1402988f3079a0efc1828aad07b602ec66e82fb19ca10e43618655199e1c76322863880a7078c0f080528177078c0ee82f71122267c45280bb14351a26556804d079a078c1df81e1187230ac18282f700a722c4452805311e10c860288321000a105613b8846864301441ed804d006200441908267022e28f2190c1e303c2014404084150d1209441908bda8d130c8461f441583c6077c3fb8c0d0643020c57c4251802a1f52028c3cd03c60f440f0825704a200ec013807a809b0f340f181dd07a20784506804d006e2fa402886890642105460f468980a2013401b81e303ba28341e683d10d120f74363871d17561df4128471d809a01dc344c1e3009a00dc0f08321116a22640f181dd141a078445a8689006e1c7406c489998ca31bc0708299157e315a344cccf19b203841f38abf19150c86026803716410146026803700a22c8202ac1e303c200a422c807a80a3078c026803703c2113c607404d83c60774506899d009a0f6c01f80d9051a01540288689040a2ed41048ad906411a26864805082c307dc2ab405183c6077c0288cb10fee1a9c6044051879a0efc18283db0ca22c246708c5f03ba0f1c0f081e505b60bac028868905f633943618c3b15ae153c6678083121501560f181dd133a283402a81611962005c0018ba3011e015c1ab8c8a82c3078c0ee8a0d133a013401f80d900aa0582448c3cd03c607741df81e105ee0c14478899f114a04ec0298a1d082622c2353c08913b50586556828d0409024e044800280ab18a41e886bb079a095c0f181df0fee18a430f82770c8e1a740fc8035092101364ce81e303ba28341e681df078e0f441df8b0f00aa1b0c049804d18be058412b8c13086e08a445389470d4e316c3fb827717fa026450146a7933a2c3c1e883bf079a0f1c0268161182610dc0f180550d86024c0ee8a0d04ae317c11486290d7628d420686a707ed058644c87dd00a9013644c80550d862c3c4ce81e303ba28341e683d102c210d40268c3b199e2b641278cb7044a224244cc00d1641224621a81e303ba28343618c3b1122333a026c99d161e05840f181dd141a0f341e8825715ba0134448c1e303ba238410284931189013602683cd07a2095c55680350c9a2be20b0c0550d86024c4ce81e303ba28341e683bf02c2224418289009123)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f4c1138bd6815702640ee81e10cc5027e04f813f027a418a04fc09903ba078447b8139134d025e3288aa2812b126c512405587b21c7a023c0470c8a026a023c3cd077e0154182809b07b202643128617012a0e0c02690750caa155402383a9187102560e0809a8103001c1fd405581360f6432b81c115b5013e2a7819a808f2b2c30b8629096202640f088eb122204fc02340498c2e187c0e085a6808f04ec481402181360084009848d034d011604d81c1013d0086010801301360f341e38045008e006c00a8bd300aa2b9c0058525156d011e022809b01320f340f183c707a20efc0f08c05002e2f1c0e088b515ce2ecc58584fb1639011604d863f00260f641e681dd03be0f1c1e883bf03c207040228bb30092011c04d826709f602645f88c2480930efc1e6809b03820f1c1e8804517660264222849118210116022809b0382004c027801517c602643128617079a0efc184855717de14ec17d8048809f026c0e0863f07b207740ef81e1008f193c05c40458136078c0f0845904960202010c1eb008e008404d80990c4a185c1e681e303ba077c1df81e10382013c18485570089013e04d81c10c9a0f6404c86250c2e0f340f181dd03be0efc0f0804f15b6195c32a83050aaa0116022804902761ec404a888a809f004c0f081df212e041c16981dd137901260f181df12be025445940458132078c0ee81df03c204fc3d980951119008604d81eb0c9a0f6404c81e303c2008460888b50382011432c804100920bec2598c24809307ac0108c1103c2026c0f188b5008a010432c83bf079a070432683d9009212cc1844049802607ac60d80211822078404d81e3116a011402780410cb2087c0f98048809f19641df83cd078e0f4404d81c1176619341ec809903be078484b88fd15b630844328c248093026c0f5864d0286231a022cbc701320f341e883bf18120c1412b82f70091008604d81eb0c9a079400983df0132189430b83cd03be0f1c1e883bf080e07045d985550a7229e40278045142a008460483050fb60bdc4af810d12ee1a5c581404f983602645e3804b886e0ed2023c1eb012e011c04d82670c9a004c1ec809903ba077c0f0804b009e2f9c0e0852517c62fac4328bef01562f7c32a80b995b6041c0a69096815702643128617080e14e42aa837a809f026c0e081e10136078c45a86250c2e15541bd81e10136078c45a80810172285400980bd0ced012e04d81e303c22f1c0e088b50155011e0ee81e1009e011c02588e881570efc1e683c707a22ecc04c86250c2e155460885390959025e04d81eb0c9a0f6404c83cd078e0f441df80ab012e07045d985390a763044612865515b6027e0838abe812f004c04d86250c52005404b83f3013e106c23181c1142a004c0ef81e1025e04c40058bab017b07cc04d864d002602642848539017a3362284c09b0c9a004c04c80bd19a9106e294809b013218941e681e303be078445a81c1025e04c45f1810705d214ec1c1875317de1b0c5c2409f813619341ec8625079a18a41df83050612285432b846303820104259409783c607740ef809f111e025c499409f83c6077404f8095113d02ae0f5841b01560dea20dc1eb095a02ae04d864d07b2189430b83cd078e0f441df81c10156155c20d84190967107c56d44ad81320f340f181dd077e078445088ed008e2f1c50a830518120bdc4e041eb8026026c04c83cd03c60f1c1e883bf03c212b400d8017178e070445a81eb1766124458544ad8026026c04c83cd03c60f1c1e883bf03c2301c00a8bd3038222d465f8b0b03d6124621783b486f7078c0ee81df1142025449c41eb83c607840408ba100f505ce08480e08173078c0f08007001601ea04dc61f0c52026c05c8490818b041c03640bd85ee25da05cc09b00562ae4302409b8172308c05e8c8f013202e40268c3f03c606c40ee809b113e187460681df12660254648409b813202f405c804d187e323c0d8861d181a02240b9809b094203120b9c173013102f605e8013003e007400c81a7180a2f1c13b8099142a302417b897a834f078c0ef80ae817b078c0ef837b012607ac04980b9079a07740ef83c707a20efc25687ad017a069a256c1dd03be1eb455f4173836205cc554816087f3190c381437b817201340af850917ee000a0f5cba9180105ae2cb83c882c306c40ba40b9817205841e681dd03be0f1c1e883bf02d62e8c0448189017a042c0d3c0bf176505ae0b080b903be07840d380030026007c0f58c05020e19dc097837b02d5069e0db80b982c2026405c8ccf1622185c0ee81df0c3e015c52781868173340c0b080990c2e078c0ee8629141a30fc05c828d096212840d38ced07f2042c5058cf287f3078c0ee8a0d187e2b7c1c2c5831911069e0f181dd141a30fc250808d0cb2010485f8a7f19e6153c42e8cfe8173078c0ee8a0d187e02346818161079a0efc05c86590082417c18481a7157e274467941a7811a042c2a78adf217e160c4cd40b983c607745068c3f011a340c0b086170c5212b4676849d017233cc08583f915bd02e630b861f09ba16442d280b882c3185c1e3861f077e035e1ac85ab00ad02ce0099050813302cc003838508f2026463b810918de02fc6328649155502ce1c28479013231dc06b8649101e058406b80b31856026463b86170c52187c28c8c6f157e) (q (ReplayFast.packedGroup 6 0x1c0c54943838c7e10ac21483fb0c7e0e0a38fc42b152a10a22c3c04107cb18fc40143798d8e1242040c6490a321b041fe808121410ae62fa8a5083af428431783ea83ab075c0ea8a7a85531c1c0084143807631543e684288253007c00c83df0026000415c85a71142362c2c388a507ca0f74008803d1ac6353c0a18191034204a46ba81b10eea364c36284f70b0605d20a1c01f0572229400c8d6305a6050c4488d928287006400f82b90b0e004c45285a707ca0f74008803d06f20aa4175832d025e0cbc6a78d6302860f7c4508d8b0cae1b1439385290e3e35d44558a931b1d22ae00c801f114e084c6ca42a98a3a18ac15443e5803e0ae400c801307be169c4508d8b1b1a0f946b1414385da050a454c37905d5050e0a188a58032007c15c8587002622946ba88a900220f741f38d8c9153007c15c80190b0e22946ba8d6307ce3634454852900260f7c2d388a11b1600f46a787751b261b1427c85830002127423b48a98572006400f803d1a9e004c1ef85a71142225c6c548a7836200041a3859702f11dd60d88774914b007c15c80190b0e004c1ef85a71142362c0d08409025a05244528bbf1ac60d6c2c083270e3e364c2a082fb02891c7e32b86c50e3e139c39348a5803e0ae400c8d8d003e0ae42d3840909f6007c15c80190026169c1ef88a11b162c746b1458787be0424083858691430f6c020801114d604242c342a1807a0a8244fc65715d91c7e36284f90a9a1c7a44ec5e90b550e761c9839d030d22662f183a1030d0f561ed83d491230bec16642b984ee004c0ef824b082a0ae4008488f893a02342868404911b023400180130689051e17d81469117001c00288898caa153c428c4f909ea20a685f8c830bd617142b5805685170dbc14548238bd6132402b43838be20e0a40ec63f005215b457387bf032e15c42e685f107f6015a04dc4450ca218fc2a786c508561094002800b115e026c27c481787b6296a408c64f129d01261ec845900522b9c02483ce8e97123409b45218d7e1d2c2908b2890072b0c57484450f9b17c43e644e98cb213a23edc03113dd0ae631882b88fab09dc20a82b984c2097c0fe8aaf0572178a3e9c2f916a9095e1988256875f0ebc3ef47cd8066100485084c906f505364fd816d099205323d9c3d9200d17562ea812e8f631ec42198b9a8f632a1c799476d80fe01e426c845e8ce710e4339471f807a068438f84e70ed30624528818c8e7b00ac0d084b5131629440c4471f8056068420486850c551c7621c86a48e0714a45e483ee8d9f312c2d18357024e0632344c26104be0d441a586888d2f0f141e582ea8d1f3d9c16d8fc8819f00140674689852a014a2aec51b0ab9014602884f88cef146c625466398ba04ba315c5f7025d033e0d080ce85531b0415445c385762c6a162c2c5064a014a1b6c4d900c6040a105c0390415093e198824e833b170c1b6819c8c5319243608b2e8c4b18fc45790170d0200141998ab11585187e1ee85ed0b4918761ac83950181181e360851d07d517961b6860689af0b1433c84d68acb15941f0908a88ab11543f3419f8bca067a2c0c3350b02416a033c0670afd185e2c083350e9d1816362854d09f1178e1b7839500a516f6005800503de0fbc1698b04862b146418a45b5899e2a222d3c019003a34e22c3cd8d1b120f9c6ba45679b3e0b6c6c345639d9a0b6c78045619da63b6c29b8ed48aaf000c234840c8a1b11e423945098a96015a259c31b0ac21b3c39e44ad9e7a16447a5429387c20a4c286881d102d124608480330a360082243c6590336320c2f58056813717ac2e2850f03e6015c04d8ae2883708e411e805287f713241f4c45108010f5e2f8840109920e0a1e8c4f50b6a13e2109c3dd0425035e31f8401090a035a1e6c00103dd0f1e21983e8877f023424e8a7e8043008427a4009801218e21d8c36f00a5008601085e2870700844fb437b80422a6a15ec02105790c760108aa4862b008451442af80422812145c0210acd0a060108a4684e70084139427f8042121a133c02111fd092e01089b48417008434741f38042237a0f5c0210515078e010827e83c3008414041df8042082a0eec021169107060108c4e834f00844f3414d80420c7209fc02113ad04f60108ab482770084157413980422042032c02100c90436010831481af008446e40b980422302055c0211151027e01083b0813700844284099804220a202bc0210c55014e01083d680a3008431690bf0bd6320c27a820d0b0d01362c88474809304442de4045962a1de2010c0450041011e32890448043185c1e3861f077e035c04d81c1009213ec0288021008e16c46494047808e02644f284e1112e013462440498132011c312861700a2156c024805300ae0ce4026809f13ca225c055409f813201440238b2280a71b1c2784051813600cc04d83c7077e012402b835900a611140284053878e0efc024805706b2078404d81e3116a011c1e6830907b20f4404f864d082a095c32c804120be052c02990bf04b627f43b488d08157011c04c8c51185e25ac624409f877e011c1e6830903c2026c0f188b50c4a185c1e882590156196404f40ab83c2026c0f188b5079a0f4412c83bf008e0c24312861709d2027e05c809f0382155a04fc09f015502f61ec871c8093012404d409f813e026205ccaad17ce) (ReplayFast.packedGroup 6 0xc6c3c286da86cf1b6436a83670f091e9e3d387a90da91f1624e86d08ad31f14477808d0ffe23542b447c5810618c43e281f51215243e4ff826510d10e7e041839e9217190c31d8dc2920b00ac4f547c58ffe1c4c2c487c4920700bc24283fe82070f6c859407180e20cc4081862120b502a60548b8a92030cb403248ff8ae61552417c3bd105d23f620d8c7e91e7192c25c48f1819e29aa476cec712823c32475c72f0dfd22e632c8142916b126c100489588861514215483185ee0bec7ac482f85860372416c08f1cb115de2218830854f15dc153482b86622d82041c64501051d3611087330e160ef41844111822222d2245c48b07fd1c262dc88948d2308845468691069a2392383ceb3098a1eda041c7090e0e020c416470982121c2438388f28e131c244158707010620ba384c70911d620ac38380830212202c16d808b036222e400b801b1b4e38a43a680c0917318b44c4482b8e0e020c41e4707820e1c1c04187b70e0e020c41587e905b6020c316900113120ce400d8a091bf51c1e478870690571c244758083020e20ac5808f1690571c24475829101060814430863b0c8e20ac1138ec28e0f020c383870911d6041c425cb011e490a061108733159e0a023a6c28d052a0a6c06180e30dc622e402947098e26212c04187090c8e3d3a384c84b01061c1c38487131f011c26389884b01061c2400588ed0e99212e47e884b0e1123f6084884b11e7020c3238f5e9097212c479864311fe020c26281071e5523ce479884b81061c1c00588fd11da020c42548ff810620d247ec6471eb923ce041870711e63b7c04187070e263e0426286431f5d23de00b8d6691e71c24478c00b11db18b414c47098212020c41e87131f06131438448eb8106191c3218e6b1d1a400416d8339130e2824474c01b1ba9239614d80528dcf0bdc37341a7834e03d4371482b810620ac04187071f5a18b4005810705323ca22bfc59307910b7e0838f08826704cc098810706f9048e01a864d02460b7c2bf90a08c5718ac09a439f8c620aca04ec73f0f161c9c1cf809c8eb70b6c44543498eb60d243c248e384c60d340e043918b8a15ac1c8473d80662d1a160c033020e068439e81890c2617e41608425008e41a245dc47f0fc522c61718670914310cc1e388999796103a445c22b002e07ba39ec1070e79208e1de88989023022c0b0480594ce09c20d3c297034d118649484608d9f168c36741018c42040218ec02b0639050e223814283ab023c0ea4487811e25321c8c041090d07161c881c48607041c18147d5820e22823cdc8c10e490aa631882a8870700ac1c1478b8d7a2042314c5190c511dde32387d48b4f007c2d34751804e29ba2f5c5eb146d046601381188e9318f44b047358d8a222a392c5c71045136e32984da8e1f195445d443d802e10f20d3c037034d09ce15682728be71c9c2f987228e1b002c00382398ca208e2373c2fb1f110abe45882ae8d770bdc78e45e78576252c15141c58bce07122a4c54900ad0d3e3c5834e8d2f0bdc6f9466d8f121ba21adc69706b516fe2df87ab0e4a1e122b0c5610cda3e4c29c8f9a8cdb14ec2a08f8c8bc70be477b44d38af204ca230ceb105f23af21fcc9cf10090ec62d0805686ef0e8c1ca877285bb239473e42c58be624f215ec7770bda1dca138c2dd057a1afc32187890dce0cbc1bb827100a60d4c3b982c504c50e4e1ec83db09a21182162c3a300c90af635f86430f121b9c34d866d001a0b7419783b1057a1ddc3b985ed073e1c3a15ec36f07260af41628a7087631afc32187890dce19b41d883dd07b615642ba8cb30e1a1dc21d8c3f90c861e2434d84d30d7e1b9c1d888e311461d2439a85c700ad0ec6336863507f2190c3c4869b09a61afc37382dd065e0ec430886bb0e561d421d8c6430f121a6c35f86e705ba0cbc35c83b10bda1dcc2f1825e87631dc4638879b076119b632187890d361afc37388e30cda41b2472ce5907ce39e2471c3f90c861e2434d84d310711aee30886ba91c315946d482271b2d237e32a854f084923762cf805691b717a4518855a8607166c28b84f286030c0c18080528c5718ac27a43d3804a0f4a46bc03f0caa238a468c4a116ca32223dec08b0f79231e36284f8918b10d43f248c3803e3b0400e8de71167191c49d4885910a0f7476a88b315823b744618eb107b23b441478a911bcd230e45983dd09da3b52459c3dd1daa0f6476888b307ce3ac2459c8851166024c6f348b387ba0f6445984fb08120b4c17489871d8122161ec8ed10c62007400f8de712763b023a1c03701ea037233ec3db0082189607080108b7b0f0c13c86888af7010432c821c89af19340d9848d02ca0a2426b869c8707068405642b58ca2111431f867d131e1d0c2bd86248293006402e81490b7908e6222838282af1e2444241018072115c15a8157020208e455046cf87ba1b3c1ab87df0022063c06a83a114c923063088a2c869f0d3c3b946a3801a18d41c986a28f2f003c4f946bb8f2e1d441e586ba8acb36247b082291e9d12f625e85b90ac922ce5cf8ed48daf0b6c36b48b18c2618842aa40d7805e035a16ec6bf0c860b723b8c6bf0ee122ae28c8a2680a318bc02848a58c7e1242450c1a11331200e27c84f70a961f36289805689971b04324849081b7132c26c80da8eeb020c31783fb8866))) (q (ReplayFast.packedGroup 6 0x285e801833904c201b413289ff1b0128567888a118a062fc47574a0788c225e2501c9fd14063cac7848f17140b13147594a0392f63c6c7868f3d01c20b6c3b3806d1af927f61ed8b0893ef08945ee49f3844a081a4f8c52504e127be27d8270806b00d451f414d829a058a4f5c6451171279e1ec8c7a92c314dc4b04759908213ec3ac8b5693cb0f6c4f049d787b61bf22bdc57b09d20a34176885d14ea10ee249843a8d0f088c2bd84e9051a0bb4343441584461052465c459045d04ce1ec8198806b00d42928133119527463968964939f0be44f4461392ea1be4309411d823a07b24e0c2db0ecd26f621a8840936f0f742e5c109056516ae2e585aa936b1b1461d49ab8a362b9a4b2c40f17f6081a278c3dd03e9095618a84f104aa225439290be928f153c2a585450c9214642e4899900ad23ce1ee88f28f331b044b241f383e610a2391c54f0c0d1b6627d86d884cf010401882668d73111439e4215842a217230bcaa10c2e1a0a195c6c5128d0a2e31e881684a7193c109863b0d861e2439f8253100a070c34186b905160dbc19587230f32014a3f4c9ab151e35d4012897509c23c2427d87e5085e1fa485049ab8a723aba4afc537103d22863218f1111423c3452289b89143288c041862f114211a404186310c5e288c4508003093a11fc00c8e571bee310c6ba43c78a06138c1e384671445115e04183ef11a600fc1c28e5688a7115c22947bb85fa3aba2f2c479185906760ce87bb0bc924864af8e229007126c36641f38a8a07ca3d1c2f71ad11c8624e8e648db310bc42046138a061b6220cc05103ed104e39087a30e550ffe6cd8dbb044e363204fc6490a32095404f83fc86bf00bc05a420d8066146c30983ff088e00cc106851b0212152c1ff84050882104c20c862f10060d7c02b46138066146c08484050c5e13d22b5c109072101460418050884b184c21244d1800e020c200444388861efc01d8c6d0c5a15aa106c50f0886263c1fe83ff000a08321f9c3f3021613d40ec863312410fce08589a709a20fcc22188dd09e5075e019851b03ad269e2e385cd09e519be26a866e934700ec21347cd8a361f32278c5190d8213c24cfc0830c711f3608484f28ae315c43e6492d8c5a18cc24846298f4e1efa289c51b0a250d7e2e5835e8b931924360892d0ba6172431445138052111c0ec448b80ae2674245863f08c5122e0178513091526762898a329333110485083fd000a26624cdc44100762bcc636862d133313245784551808201522a4c5510a91176e2ed813488a7114c02b498f800e020c8504081888a02024c4c445045d260e015898a92ff1944584497b8ca2084a4b4c6c70b322d4237ac48308a600a425f46eb92be164405286490a6e386c5798d3b111608ac169866b0e5a1bd4375877b0ebd257e4af8963806a1dda4b0c4e1153a2e624afce211c122bec6f349558c9a0de24a7c64506f1253636284908723196427a839109f1251e32b88d30a9e0e4427a4943888e08ba485c01d003234d2470c01f0032358a0d4c1a9071115964708565121608ac7c249419da2359c1148ee286bf04d41af812e927b007400c8d32927313ec4e348f9803e23e2232c6411275109630885e908ca109249ac935003600546c449359c16005c69e4911803e00646c6490b844a15921afc32d06bd17562ea86628f7308945ab42e785ce014a198c223046106065d68181103d04c6195833102611cee1da8a9d16391a5e7c585911f051a4e047808d1b9d03ee01d83ee81bb014c0e0803701f603721c8c04107210eb62a08a92873f020c3178911081d0e36322838d073e0eb400f873b1c3213146f443ad873e0e34318862d0c5e1df43dc8e090b4e0eb401b8dd110c237921d6c63100261ffa1cfc38d002618c40418801071a004c32280830c621ee400b83cf1a790e361cf873b121625e4485839f0e760b6c31d83ad0c8a1a4c1c68e188d270bb41cf873b121618ec1d6864505b618b43ad81ef1a7a088c349439f8c861a5c001839f126a3884389808d1bb924d617b8df0873f18ec1d686970c860e7c710890b126704744b149118a522f24420439f8d2e190c1cf8d450e2637740468ae112151a5e48589790c760eb44858933044e08ac111891105b618bc31682ed126a175c27d85030d2e0fac70e4935843e13a401c8d3e92670edc48546978d2e0bdc17d8e1b1c3a153c71146979bda379c6f582f90a9e1a5a488c90b05b618ec1d6843309d6210427d893303de020c317822712223872499c90b12f2242c31d83ad0866210427d84eb05b60bb40f780830c5e18b4111822b043e00e46a0891189ea14a4549490b8c760eb4318862d0c5e1df432187b91c26242c21984eb0eea383a485c6310c5a18bc3be863b075a1ee44858d390f4e3832485c6430c6218b4317877d1c26020c21c815109d613ec70784f50a522a3c706854f1bca0cdc70a48ef810618c4447c027079d20061e781288fff020c00843ef81060fba3d4c21f0442106e14d841a8f4f020c03647858a52181a39dc6430c8a38b236dc03f177d182e24e90108a0b00cc28d888e886314a444b43ad8ad20eb44bc82db059e0e043228e2b183a30648158b5705560d7418889ab10010fbe2a78050875b18c4317862d0c761df470843678a0a10c41f7431b8f4e11ec59f88072122182c1b3873b075a) (q (ReplayFast.packedGroup 6 0xed411382070cd61be405243b5845e10bc79983b51d71262679c8a5f1e8d2526324814313ee29ba465c9891196029429b89f70d0235ea465c9f711963612455c42f045d2276223803b14e11a065178ae688b310a417e845913fa0bf42148459146e132c17e44598d02227450888ab0e7a10bc22c87e51af522ae1128017021200cc39e851b085e01744a481ee913b2a4c4fb88cb1af91a0640e844513121cf479e89c11af917ae7f48e5e8103111431f83150a32020457485eb07f910a608b84291e2a0ad62c884031d5d06fe34081bf056a2d02214c1171e2a0bf42148f0f05f2227478887cb8f9623aa44ecf0d07b2192425c45c98a32288445585c9113910a621482fc95271b0445244298c7e3c341ec842920da257c6fb80890a3600cc89d88af08f230b4785495f891a267413e8a0901d21a82214c63f07b212e208bc2fd12be045c2148f450a7e3d2411380bd05b628cc702801b03dd10a617e895f022e10a429f80bd152628cc54a85af14be3cd254aca791c012a4e17e864512be14fc0a18a929467191454a47ff9afe27047a1442992be0bf45198a9b01790f5e01483d90076315422384290ffe0f5a54dc6c7142128ce29f82fc822f257c17e8a330c7e0f64584906d1e920b6c54d87671b061d2c08b8e04953702247028a95891a06aa519c2fd12be28cc1ec8b09152a2a4c57384fb09c22fc429b8eb4952b2074549c5af13ee3602519ca07146635f422c81651bfe29e600d809294670f6458489c11e79281e31f837892bf0bf478983c11e1e251c7868a071e1602f435f8f1105f2257a503ca071e1d21264248a3180da35d2503c64505f2050c5aa8d74928f1b1c05e44eb928e09521e0cf1307823c34519881d1aea11140b286a71bed0f0631f81f685fb0f0417e8f2d1e123c5c5188a791e5e3cb42758d79140e1bdc79244eb844a13aa518c2fd1e5a3c5c7848a3114f329e47944a319e2e3c9c1ee8f2d1e120be4518863915231b04546cf2b15132bec7594a318c7a28c253cc22709d72f3c75942fd87820bf42758f1314f23cdc543c01f08da3af253dc339107529e600f8f4d0b2202fc5008e050056224c4c58e6489d70f0417e84dd09d61a5651d84031d6113ae1e082fd09d61a52517c4fb15811a5634a848f014a14ec75a46f78a6e029234ac48f1e7113ae34a83c105fa1bdc517859114020f6c05f89f714de00ec538842f214611e427589df1c0113ae1138d13179e19a413286b309d6190c34e4a7192a210aa275c01f09d63aea537cd7f044e2f3c6b04a2f946a3d1a50bc47f01121e1a37bc6f7140e164450089f702ba34da503c56d12a314a405246f7817e0be44f9806d1b091a561e082fd09ba3c1c5228a0102ba37da1b5c9b91e210bf617e8f1306d63cfa29ec433003e155c569450787ba29946218e0486d73c841b584959e8a1ce475e436b9e420f7483686c11e92131475e42fd85fa3c6c1b3cf0706ce1b0450b436787ba18e432182f085eb0bd4783433d87ba310c5328df885eb0f7483686c105e3281c78f406985b640ac5ab82ab05e20bd4034869506d60cf436b86f70ec101a617a82f105b640ac5ab82ab003e0d9c51789bd0da214f437c8507092a01a436b42fd85fa2542533cbcf1d6d254630982f9201e20364068eb88c270be447d8df7036f02240db42fd8c26254417e8f31116a3ada17eceb705fa2b544f9828d1afa03040cb84930d9a37fa4a8c61307ba007c31d86390d820be4104828d01820b2c16d80931c050b2e16589512055184e78686131e161eee45a8eae8c271eec30990131cad184e08483dd007e00444ef861294cb11fc1838bed1779296e72e8d7b188637f252bc5030465293e1098f1a8c27004c0498df683e700fc0f9842a8783184c1e08f371e263cb400f8a4f1e8a296c52b8f3e94b71b1c1ee8433073e18e2527cf13003e293c52bc23309f6140c528c2711e91293e1098f3e947b18f40fb43c18c260f0478c8a3d1e323c5c78e843301e63ac251ec2131453123c78d43c1878228cc514848f0b5e3cd2519c48f1e1528a626e86738d7e409440243c187823c2479383dd14510f063398a33147a0f047988f3b1e7a089c2198bac8783007c0fb83c1149e10cc1cf4a4f85f223ec00180891c010f0679983c11e69291e7998f3514830b6c2db4a3d907e0f7451bcf3b146b089c5ee4a339e1e0eb678583ad1d5d19ce33982131e4d28c64bc8f2a8ce719cc1098a1d11233cf416d88911d6d287613884fb177a11e423f86e11bfd28462d78f3c8ce7084c786461387b6184c3398a11143928b60368d8294230f6c5088f07142a20fc78f4a1187b628447848a298b5e20fc7954a2793be37ea508ca11144e089c00f83db107e07bc16d89c51d75289e1ed883f1e86140c5f88eb894230f6c508883f1e2119ce1ed8673143b3c4c7908ebd098a20fc7a446738ce63c2478b8f270e0e07da50dcc431bf519ce3098672940739847008c431afd19ce1ed8673107e280c50bcf1f142b2bec7584a0387b620fc33989fd8b5e3d0c2e08eba8ce70f6c7838f0d1e1e1b1c31c86431d5e3c4417e872f0ce635d401d80510a521c02309c9fd1406184c7898f2d1e92140c1ed8bbd08f211fc702863b035641b2309ca0313fa184c7958f090b5e3c5a309ca15142e3c7c16d861312f1285e05f85af142d06ae13e81ab1411) (ReplayFast.packedGroup 6 0x31ea108c0e701f6045c17a82108bdb26e478f42f59e2e0bd41b58f188baf264440d436b904e3ac219ec49b14fd0bd67918f1d05ea26ec78f42f587b61af4836421181ce3c7408b84251e35083e2a786c50422002c0b840fb822e1b0c05e80fb01ce3c1c107811705ea3c7c78b85031e0e0b6c2eb42f59e2e279478c84330d4a09c207dc0e7022e1b0c78d80bd01ce3c1c10781171e2e07dc1ee8c7b1e3e1b0c07d8f190866020c129cac71cb210cc1d5833d087a35da07dc08301f6153c6bb871d09e9083e0738f1d022e3c1c107801f149e094c52b8f1e841f0bd478b40e78bda0dac3da80e70d761dfc35d82270e723aec800820f06720994524820481cf1ed407387070c8a050c2c487928e0f039c1b585ed0f6a1fa435d8f15113a35d43838b548d773c3c7a182db059a1aec75c47e981ce1d2408b47b581ce0f6408b86490f69155e26e8f0b1e2a29142ab478b9e663d1c2c885578936138c53f846f09f6000423c83fd085e155a3bfcf0b0fd23c42335cf39104e3afa0ddc48d2275017600b80031126022402e805b0cd219ac0dd8b73109d17b61b585ed1e1a3cec113820705ee3ada3a4c6c3017916ae08486c50066146c30a84f50c5615342d545ed81ce045c2dbc6c5017915a601f8054892b13ac2a786c511a613d42878c590bda104a1f7c03710f10dae1b580e7022e0bd41f78133092a15a456084fb0b6e40042628339141216444048479060e378a2dbc0a5158216446508ca51e6a126c299846f097a10322b4cf4b20020ce45048a791c0d125640e84951e9627046c243ef86d6045c07382f51e2a12544ce43d1807e08e21b5c0e7022e0dac4da813307dd0e9673383d11b090dae31f894d1e190bd631f83d920e9039e07382f5074a15a41b5877f1e110dae1b5801f1312007c40b89fc8ad30e942b488a11e1115a608b86bd05ea039c1d287490f1616442b485b7014a14a411386bd040e0bb4395878f05921d922b4c5911402007c36582331c0213ec2b48a7b1411205e2c8801f017e280440b88930e72378c4c18e42902f38040158893131639823c5cf47044e271475f474989ba3c54522864309c613ec41d8a01067228246fb436b89ba29141b543a581ce0bd408b83a51e121d243bfca051e551d263a48f2e88533c942148eb2874b039c17a8117102e0e94508877f0f151f865048dfc8f17164400f88ca8eff0f6c2c8801f017e2804001808d1372398c3bf8e02874b0e943a4cac1014a13ec29488a30f161dec3c789f8874b1f8439f86bd003e3ce411984fb0e920b4c1d248cb942a26e44654a1593723cd2508c01f13fb295c7a5481789ba291440b49ab877e395a40bc817133b3c2c491c8271d5d205e49186bd06d50bd608b82f51e12205c450cf29044e081c414c2f71d65205e2128f268fdf286c72d47939ac213146c047758f0a26c21e8cc431c0d0bd608b82f507a23c3479d87750a7a3cc23bacf3b07b627845208f3c87a3039c08b83dd0d8a31ec31c8083071e0f4400f8a470eea15a426287ee87a33c2c4508f0e85eb0f4417a842587ba2f921e8c63b07b6278440b86c507de3c321c7c54f0d8a234c1e884f51052316401d84248423153c04e88d281cf045c108838f01cd1bae12681a689df006c51340e78dd6039c794822709de3cac1db801b0cea37ea277c6eb01ce3ca4216801b002e37ec6bc827d02ae16b441c40e78d8618ec40b8f250936039c7959001067213bc08940e789ba1b0c3c4880501ce070a2b7c58900da35fa1c7c38f022e084437587930ade007c4c4c989133a140c3e08f34933b0eac523498994ae3d0a2b7c27109f615ba3c9c6c307b618e463d879d1e861ce43c9438f822e08441c786ea874b26c41d282cc92930234044806f0d250e3e361863b102e094c36c838f003e232e2368eba8fff093403c46d9871e3cd2129c2710db2094a375cf090dd600746fb88fb0e0f0bdc75746eb84660d9e27d850304e23c42108c21106ce3c9c7868f3b087f007c21643ef9e7a131475b43678422045c1b383ef03ee10fc79482271e4a020c1ee87b705b61f941028437052235e40f78e5b00263fa221fc11704220d9c1f783dd18f610fc3e08a46887f1fe47a143ef822e08441b381f70e0e1b0c2a7808309ea13ec469858307de00fc07d83dd18f61ffc0a88c891a990d9e7848f0f07ba1b0c31c845705fb1f047854211822e084c793821105eb3cc431d849b0d9a044c178c43f1bfd08463618922822f0bf408b8f2104220bc478d82f51e4628ec1b388cb113a1baa465cf1d1e3e3c1c37bc75b1aed1bae37b8f1886cf3c1c7908f1d0c92138c27d8033045e10142178479091a0c1c37542f5822e0bf4790853f1e3e285478342f1822e0d9c7904211822e3c8417e82111aee20745738f1909f60bc42ff8f1a85e3045c17a4211822e3c8417e82111e360bc47918495091e3c6224ac445158213ec5388005115d0bc678383d90c7e41cc1784211822e3c1c10882fc88b314a42c187cc84233c841088f19076b22d475842118c7e005c2228003112602244168df9133a07ca08bc2fd022e0ed478984951e9a116479f85910422360c37ccaf715cd08461ec8211002e1be429288088df312340498e0488b32a4c7a482db0ece26ac6c144298a7202921dac11705fa10a422c83b509ba1b2405e43b5919625244c4822f085e)))) (q (q (ReplayFast.packedGroup 6 0x3ec0348133054205b448982cb14fa0bd66448e5c859713741ed89e1059624542568360854304cc0b6806901f6244c1508e5d011a1b0c25086cd08e61b646fe84790dc10a8607d8913003e25c448a88b682db01a40998f0b02da3c541ed89e113763c420b6c3db02661b0c8368f0f01f62c7c034836718f602fc02089131292226c0a8847f1aea186c6fb413380d204cc0b682a1091e3cb2150c0fb0542123c7a68591122639943908736854303ec150801f05ea3d14001808d046e399217ac3ab078e13ec52842a1803e14dc2ff897508da13ec1388eba82db04cc034848f1e2504ce034813302da3cdc79282a11e7229f4394833914021f82150cf371d6a14ec5f8897509f609c479a416d80d2137407d816d1e5a0a845268f2f05b2000404682f51cb50d8623b843b09c90bd614e823104460cc2150c971151905b6034816d01f624bc1508f4d123e3992150c361125e02fc02083db05420bd21b0c92f0692399a198c729067226b217ac5910e52013453f833908fe12845048dce85b329fc21d80a4859724544ee42a1811a02241c8416d81f625c415080fb122a01a407d8971125e27740b642a1922a3d220b6c01f00822724020878708fe007c05f8e030056262c2dd8eba826701a47848f0b02663c3c07d804107b602fc26e816d148a28044ef8df682db01047898c850eaa0d9c4b88f11125e395c046872f150a138c270889b10c60b642c5852d08f60f8c36a85bf0ccd04ce07d8f13125e395c0b681331e2905b631d804107b62c240b681290482113c30b416d86ce0104431406981f601a40b68f271e1a1c541a48e5e83e71b0c836800d14da108c0da805306021b4a0b6c06901f60f740b68f0903e6202c16580031126022472d8dfb007a0a8414e82310e8606aa0b6c0fb00d207cc17a86c507ba31ec31c871502d90bd678782fd0d8a0f7422b863885e3127444b84770a52160c46342cb8036005c6fd898d1af108462088b4b08ed07ce212806882db252446a40f382120caa034c0fb02da01a479f8f0d1e763c9c0f98f31086603cc75b41f39e4e007c49788931cbd01a60b680fb00d23cb47a281f31e6e10cc56389131cc907ce79680fb0d4a3c4a034c21102da03ec0f9806915120f7479587b7097101a607d816d042207cc1b08109003e01a448982cb00721ec442084fb075a1b042dd82f10e0d0b2e489801f05961b0417a85bb06622d14721439193be373a165c3dd0c7222f43218713072101a67998f4700d200e43d880f31d7101a67998c9d1932007c1ee81ff0bda18e43608f4305b601a4165829d13be39844e58e008bdb1c4c37b43ad89ee236c27a436182da084408480fb03e624bc020801f06c21b0417a83ad0b772bec45b43ad9c863aec250838985b608521b0c04107ba18e4532838d04fa282430d868b071107ce7848f0f1e2a07cc1d6421182da03ec1088f131e5a3d1436383dd0c720d8479b8433158e1c4c73243618106007c2f680028693023446a42118d8e0f740b680fb107e18e438982111e123ca47958e5b011a1cbc16d867920020b3454286d71e4a0e042dd8361093a0d2423b439f9e862bec75c43919e6a2d14731421187ba20fc36386390e26020c1c8871d073e29941c680110046084238ecf0f1e162d1472b439187ba20fc3638639010601041c885290d7629944ef838c8def224c73046bb9e1e3c4419b8eae8cf3020c1c88eb30a520cda1cfc03904231ec41cf88411e663cd421e8d7a835720bc385416d81f606ac0b682111e7e3c9c7a086bb1e61084610886791e5a0f74548906c8cf305b40d5821101f61bdc1ee906d0d823d2416d801f01f62d5c11182310cf11bde00f83dd20da1b0417a86f7007a1aec383c8931cb91bde19886bb8936217436686d1051a136c0608d368663007c79a82db042a12845ab83311cb90bc66b087c51c8505b60d580fb02da3c9c7a08f3f125e397c250885d0d9a0bc20b6c0fb042205b43528f2c8bdb01041ed80890bd91a9600f892f0cf3224c73245ed93be38122c6c24112b505b60d5821102da16322e7c78514e9163679780fb008224bc72d82131e560b6c2bd84a104820854145c0171af1084e360828a82db084407d81ab07b641b4360863b04260bd42bd8a75044614a4689816d04ca10bc33c88e70d39084e1ed906d0d82007c02082ed05f6087c1098eba85eb3d2c57d8ebe84270b6c2c641ab84220bd42e782131e4e3cf4798863b01f60b6c11b8e5f093a06ac0be86cd20da21c46ff800d16b60d3417545cf842228f450e8f2685eb03ec1098f2707b618ec83682371cbe06ae04684a10d9a11cc6ff84790355084607d8f091e263c341098f1504223c2c24d885d0da20a3426d8d74842303ec78482131e2a3c4c0f9c92f1cae04ce250885d13960a340608df6822f015c22481f281f7045c0738f0701f6084417a813313ce3c7c2e78001011a022472c8df90bda3c642368eb08bdb00bc78e898b0106050c37b45cf9e46105e2c8804d08f200cc57b841682673c8c099863f017a17b40448df9005e123413e8a09082e1a842e780e88bdb164402684e308f213ec40442f58422039c08b8f1b04a719144a6421181ce03ec7918f07022e3c5c10882530b2217b478b89e51e320ecc75842538cba3c5c78d86c505ea3c7c3528f190866206412946a59e3620641c742f587ba) (q (ReplayFast.packedGroup 6 0x35e2108c4911e51052e219863311320eaa080c99b0171020602886530c9e194404081011e4228a478c410180a2193c32880810296084410a81011e9a3cfc5438f2d0d0216246c141018202085632786511e6e3ce45418f3105f20854792868113e635ea10ac635017e404c4f98a0114b50846328864f0422085479f88271d79085632786510202084631a86331e6e3cc417c89f305a235ec19c88832026009429d8e5d127e3fa2040c0510ca2193c3298081042905b62488f16810305b402882110c6618b424884dd0c9e194c32e863301020a2c796849b0d9a26847028a0904fa0304368861d1296360c1e2850705450a2e0848633093626c4294853109f2160c23b858905ea0be414542f58d9a18d431984f509f213ec2c18bbd191211f41d282f90f220e9c16684b30dfd0206328864f1e6e020479242b585222172145c08911f637ea0b6c16d00a1084602886510c9e194c10882159e320ed4790421180a205b4319862d06d212443278f2d0ca2193c79b849b09ba18cc4d089b10da214a46c18b2b0a0e160c6448e6481030be40b789f3021202020b6c64f0ca205b478541ab89223c220b6c7bb1e25052e20e8f128273310c6ff40fb89360842040c6350c66299452d4069803e0a2a028c0fb00d2020410a891302da04e415a805107b2052c014864503560d145418c888357397472f88271c8505b609c82b5042a020403483d91e1a3c3c63d877e8273014415a80fb00d2020410a81ab02720f643228143029705b41b38d4d0eb6052a09cc051056a03ec0348215035604e215ac0690b6e020210ac051042a03ec03485870092244c15a82f505420f041cf833c878335f420d8e5e873f02341cf42b5933a3c32150c66b1e810856034863f129a02020a5cc7b1cc5020602880fb010208543fe814a842b0144040821500d203ec0d582b507820a841b38e64878301041e042a186ce0a8215acf151e260ad47864391887639721b3c08d15c2361448f8d7c82db3d1c730891f1e7504e65228c891cad04ce4b9805481030854028806901f602044898133005204e40b68f371cca1c840468477111a160c317861482db00a41b384ef02da06761a2862f06e905b634682011c8504e67898f0b1cae3abc17d8419062611e45a7413381f601a402882151226020409981391e6e3d143908a131b0504e61b3819d02d904ce7898f0b1cae3abc046849d05f60e4420c4081842a014403480fb0356020422184ad08520b6c0998138895b020421483d70339110e78a8f131e1e3c4475782fb0f9508560288443095a08540a5443b891e397a17aca8305e90856256806901f6012425c843b097212b4221806901f6014410a42cb8e6641e418442158c7e012454984ef042a00141a282cb1cc5085610a84ef9d6a2bec79a42158a0a399c7318d4d0d1a0b6c00b8214897312b422180690c7e3c2c2828e56895b03ec1188843047e2b3c18444578f860152221c0690b0e03ea20ecf0b091e3c3220ccf131e163abc7878f110a82207a1e0c44718aa27ec38f85f11516110a150ce671c86255c72f41ab808208c4389829d028606aa0a5c2a102950e7e6a68e431cbe005c23642a18202399475e89c31e7d040624d81011361052e79b8a831e62100c75a4101840214dc75b405180a21d24034405180a20f04034853f01f60e7c1508913029600e4080841905b6222c6c18afb1ac1052e1ec853f1226106416d841d1d7a3cfc0a58f36883b1804166801b002e0bb417d8de30d221072150c53f046e0a82165c6031cc90a86024863f0542001421d82cb1cbe258472e42a18092106421d82db0c7e012415082cb811a0b2c4468f30887739946c1841b811a2b82150c2a11a9910667a48f3d1e6a182c731439f928e01a20b6c9dd02d904061cf8f4480a301a43a480fb00d20f0429f892f083201041ec805108ae10ec21482db0836222c6c18143088e020c38f89df0201106e16d804110ca1804166801b002e0bb46f18d6109d2417c1a6841a887701041ec8e61087602340a18003002e35fa22bc8911e7d014629f892f083201041ec81f700a214a421482db0876222c09c833707ae358221dc0830f8e1bda214c9dd07ae05b220ecd8112ba277c16d8d370036180220cc041037e2bd457484cd078f17c425843c180d21d2403480fb1e260f041e38f0b12263abc72b849d04010f1e7878f130a7e3c440208eaf0d76219429484191e190f061e08068875b123420e43918c921494286880e81571b0c28d83eb0c2a15342a385990156114c48143758a3617f21b3c1090b91075e217852903ad020604084ea85970b2c00980028597000c00b89611af504ce0998f128543005c300419d95f60b6c6b0888b1d7105b65708d8082971c84505413987ae360a099c01700821802034c0fb00d2137409c8133149a3cbc21489131cb602341b04133827204cc03480fb0e2a396c046814b1e4a3acc38a89c31cb5052e36183db0082052c041800309de3c2209cc06909ba0a8408a8139003e05b420380fb1226000c04680891cce1a4c2c88a090c3a0ce41ba837302fa1a348008b7f033a2602150c0fb026604e40b681f30e2a007c24d8003011a288c730413982da01a407d81391e2a244c4d5413982da03ec09980690d86101c26e836703e63c3c3bf8c7b100a08cc536800d0d4604a4105813882db) (ReplayFast.packedGroup 6 0x369c6a0856f07fe04aa2b7c3d90c7e2b5c2abc15d1b7d14f658085b1000214f42ab856f10c222fc779456f826e11e4540455780da3bac26289f11f91151e40e8137091a38ca29ec01f0a7914fe00f801b02ba38a229ec8611dc114c64ef827d091a059403180b08a5b005c00d8d35098a3512283c7af1acd14162c986f889df006c00f815d1c4d137e24687be868700ec2278651068512e632a84b380760a62256c44702c9115e1c880b08887170c058443f870e1efa21ec3db02fd0ffe0ff822507fd10ee3618655017910ce32a814288531afc402441d87b625fa20cc4fb0a0609c46ee43f98b5e0fe2205c6c3187507a616681e9040d0ff653680530382206a1e0ce6b003a37421dac4fb09be176a1cfc2711b850e462f3825e86cf007c00d8e2a85eb131472542d58a06177208ec22502390a86070806c81bb03740e0884c85173a7c2628e4c842b089409541aba1923bca02ec13901020144316821500ba126c0d5828b0b22123c1e0840d08de2b04511842f08f213ec1fe83b485173c8c32b848f1e9906ae02e82150272052c04080510c6a18b40d5828b05420d9c19e42a1880e0a82145c4071e8e0a2c05f878b1e510a2e19e808d0112162450141ab8102014402e84070936085409c862d1e1e288c2ab8f0880bb04e40a5808100a2017417a86f303563ce4541865b0e52322419c8121072106ae10a805100ba0bd409c814b0cb21a5202ec215029604e404080510c5a06ac02e86551e722a0c1458007017e2b0479284fb080a11e4183848d1bf90a2e6448e5d0c6a16246bd8a5b1fd200a45008f2480bb07fc316865b05aa3d341458591044e0e7c05f8ac11e5a13ec4c78af3085e360c21e805c873f3224732803f0c6a16240088d83004600a47028a011e590b5651a8f47023e3ae20d5c215027202040288f0f1e2a3c2c0d587d3023e212210ac13902960204028862d1e1a3cec7a08215080e126c1cf8f1b0cae3cfc3c88a1310ba35f414686ab0d6603046ff80890d9a11cc793847900521a641a2877b07220b543b0439f9e7618b43e08f27086e1f946be842f00520e7c20042158102052c79d8f0d00a23cc410a8655044e299c79f43c19e3a195c7a243a5891a1a7217ac3a51e6e1964790428b9e6619547a241ab9e16195478941398272052c02881ab05160bd441380bf000e0f0441b865712e618b44b043c1904e3aca17acf1b0cae10ea145c1ab0272052c028821505ea3c6432b8f37127e0bec14542f580a206ac0a582150272195432c8f21106e24a4145c53b16be0ce40b642159e36196479841ab8272002c0a580510356085417a849b0f821034217828b104e3acc268839f88f230b41b3c00108590bd61138739127e19545ee897285173c9c39c8456842b04e40a580811e76085479988270f050856040813902963cec05f8f290356014431686551e8a16246bf8af309f62fc43c141ab8272052c0408f0d1e1e02fc78481ab13e21dfa0d5c13902963c3405f8f0901023c3c02886330c5a195478987d31aea2bcc22384fb2006138c27083390b0614a413187791592268a09cc14b00a218d431681ab0516085417a8367093610dc09c87c1073e182c44683b4873f18d4316839f087e195c1e28e651a9a102c2ff802915390e7e31a839f1e2d04e621b8d7d02723c9c44680290bd50d9e78c83671e4a0f1472e808d15c20f021e2c03d00a90d9e1b383c19af618d415943b59e2e195c7964139886e126c5a286cd0271085614581ab00a218d431682f5044e04ac2c4842d0002007c00d8a5b042a1f94616842f08f22b3217ac1ab0296020479d8f33104e3ae2145c1ab1e16052c4918f0c8357020402886350c5a19640d582f51e3a0a2c72c808d09422b842398d7708f200ec3df8f171396277c6fc428b8cb200fc03680551aee0a2c78b42f58356014432a82f5146a162451642f5835602042b741ab80a2196432a80811e1e3c1c78987d3146104e66be81391cbd05b63198882829701440a586550cae0844319862d03563c6424d8a2302d906ae028814b0caa0844319862d03560bd429e849109ba089c31a8739085a10dc09588450036085217ac7391d69052e0848051010208440d583b502960bd4319862d0cb6124431a8f25086e0e7e1598d7882970bd4084814a85eb137432c83c5073d052e319862d02963c6417a863314ca37f431a8432876b084421481ab84220144319862d076a3c2c3e081aa8423020402886330c5a084404080510c6a0f0432b86551e66126c78e86cd1c0210343d8810908310f0626e86351e8a0f0478e8659083a3cca21fcd770fda396221dc9a1116a1f0a21bc4370fc910ce4c68d7a878b0a2c6bb803b103218d43198a6516ee37e217ec3c500a2020417e8433087e1954316842d0876000408480fa88770de4792443380a202041e282fd0853089c0ff8461040d0f1602880810c6618b41e28210883b126c3668e01116a1b443ec898d1afd10666218e610522432475c43c5878a3ccc26e863509361b3470086d11afe1fac6218e61011a03ea1e2c6550cb23c741e0c80d1e890bf617e892d1e110bf678782fd076b18cc31686550cb23c4c783861303550eae23c842f09a10e9632b86551e310e7e319862d0cb205b21b3c6330c5a0bd63ad843904561d6479a428b8c6618b43ad843904561d6478f42158fde))) (q (ReplayFast.packedGroup 6 0x3521d5c0bf1dbe0d0c6b341c3893630b41d5840c82db25ac7d840d5820e04e2035c0650a0e0d5c3ef8175051a0ec40b681c307b218fc02a8ad701aa2c4c0c7858308a62a640358dbe88a7126c413848f11ea37ca0e1c1c300ca141c1d886ad04ca1f7c146817508b62a646de84531b4d116e0b685070fbe0a3454c81c300ca0ec4147863b08b61e7449a80931a79116e2e1864f0b4505b60e180650a0e0ec43ef828d08b614c454c816d0b5e36d222dc0650a0e0ec435682650fbe0a340ba845b0b822a6423e8da688b7070c032850707621ab413287df051a0a3c54c845b05b61e7449a81f088b736ac6da8d45007e194450b41c380ca070c28343b18fbe0a7c1ab83fd004a00dc12681550b6601e422e845b01a2061c0c781a5076116ce012824d0b65070e3ef829f0f120ff415e82e30385170e0358dc88b832a646d845a38936044a08bc6510a96045a2abc8ab0819141e03285a30b16155c36388a500ca162c00985a30aae0f747f48017003e141c49a4557802e006c00f85bf07b218fc2cc8ad70aae35022dfce290a8e369a2dbcdb1188638ca2d1c13900ca162c00980170b460f6431f85b7067616fc56b88271ae116fe1ec8fe88b6f004c1e880170a0a35a44b5816c8b4704e42c585a30b2616da2ddc01b003e37a22dbc0011fdd168e2c580170036007c00980650b423fa41ed85471c4d1686009898b1b4916661ec87ec8b1716c409c456f9306351a2a3c037069a00ac07a80dd02aa1ffa298c03f07c902ae23f8ad080cb02ac09c810700c90dde00f801b1c5101960558139070a0ddc032801b003e02ac09c8dd50a620ebc6ed453d8bf60812298c63f07b21f7c56b828d1bbe2b546e6440b86f236c21fbca071c6505b631f83d915ae36da032c0ab0272224c205806507ee0ebc2368e4e80cb102c4498065015604e40b68003011205d420cc28f1bb105b6055813907b218fc0b6800301122b5c1478dde82db18fc29b82f920061c0419c816d13a1102e2058893015604e420c8531075e224c032843b1d4d14c61d78e948833102c44980ab02721bcc17c83570fbe0a344bc84190dba3a9220cc2270405102e03288930c7e0f6405581390832102c328853105ee41d483989791d5514c6328863f07b241d4729440b88163a6220cc5fb00d50fde3ef8175051a0fdc74e40659126019444980ab02721f7c14690c91c910196055813900ca1f7c0ba828d21923932032c0ab027208cc27d8419005606842048623065a1f7c356882300c9106611980030112106215cc1a10571140627d823289ff0a3c09c42b98b462f043d682b9096913be01584b51626137c2c183a109c6240427d862289bf10245c784b488fb0f6c036897f1b7a114e16d902a870b0d5c3ef84b5162616840e841578d5e055a1bbc0ab06ee04e218dc47d06350bd61ab87df13c61ab215ec7890d7e0d5c3ef82bd0ee60bd43d042c598e20b143b8437783fe0d5c3ef86ad056e0a8c1d08385031d0bd635f878906ed05d63678bc0815702ac08481750156020c04782f50b62007c22984991d1239342628e9f0a4a179440744718b263fba229cb01117e21843fa42f588a616c400b801b003e02ac0ba808308e2089c17a89c5015605d400f801b002e020c2388227061a2f7472942f59d0e27c417a44719d2a3a2c6ed84df1ab1114e2d8801b01562c0443087cf122e114c186c083136505d60558109015605d418685b1003e006c00b84711d1237643a58d5688e30cec41284708933126c4674471810611c4729430d96022184186445382ba265a186c083001e05bc56b899682eb02ac0ba830d0b62006c229870d1baa1ebc7244453802e114a238c64f135d114e7498d550a0a3a1a186c215015605d4186870d1602218441e430d8b62006c1868b010a8e36c2186cb011f5505d605f834901c23a4a055c1750156023c07d413f9ab616bc6ae40ab815602e60478ae0815702e40ba85b1003e006c0558d551aa60d0469940ab803e02e40ba80ab020214f2055c13f0036007c74a8e871bae02ac74c85c11c9504fe00f86c7027e0c3429e413f914a3a1a086c2db1ca102e60ba86c7061e05d409f8c91003e02e420383dd03fe24d402189de8173324400b813f02ea1b1c22984710922192405c8db5098a35a205cc6c70922192428d810d017212142964471802e007c6d487391acd114e00f80170d8e22944bd8da48683146c086848501710c3e3228490861b1b1c04b413f811605d4363802512d2324400f830d027e12741a0851b0c2a160c2ce847108a60c3a1a0c861117e3b8a09fc17519220c3400f86c7068204fc363849900da1ce47d644999dbe3b9c01d888886831b1c09f834087ff277c6f4430d803e05bc43086c7114a0c34773434180da13ba080c51b0201067e250871882eb16c4009801f0036005c1ff81751d1237646ab83d90a6105d61ff85b102ea067a19dc5371159067e00b801b1a661ebc6a5417587fe16c400d801f002600042b7817507b2164c2988bf517f212f42628dcc82eb006c00f80010b2630f4620858b1d1a0b6c800847509c611dc1668341067612dc28084ff09320bdc43e819f02e9162e61e8c410d9612f22b7c3ff0b62007c29e89f100da0bd617a8e96897b11d423b84e3096e12642dc84bd081e14ac845453d80da3a1a1ffc5b1002e006c00f8b010a7a) (q (ReplayFast.packedGroup 6 0x19542bb4071858601c20d2c4e7055d01960f28064822f023446840ed821218aa027c04f01da3b747ad81170422023c57080771b45045e36d87351f520bec16682db1f4e181c142811681db013c07682110b2e069446b8493148506960d286c10c7a0d1c2cb8651007e290c24990bf022e145441d41a5868e165c0d287291eb106961a3859720021ca47d240ed8ca200fc08580ed0d820a1442881178a8a045a076c6db0e6a194401f80ed1d8206b47ac40ed81da1c1476c40ed837e03b42a281170b36042c0d28609031903b6328803f01d906fe36d87350ca200fc7d281ad85f629d429480eda17e10ac64184a908960c0c02b404f819e03b40df804f11263aa2027c0410cb222541c48211144a124c4fd804f03362bc4223854b0e9a1a2c02b82950536014c5ad882b021200cc18c81ac87130104107c10b00a903b606781bf041e153c1d88529008219641c480410cb203b47278efd08ba12844f6885c81db102c250808d01da11da1c4c38907633dec75483491f810e261d8844908a63bec1c48efc88a7224c20544498892128472744498942102e42a8ea687633b2442a8f78841f010432c819b190612c43088b0d0926083c108808f144a3dec46a8fc0841f042c03641bf819e224c73f416b8c7e194418a81be819f1ae41d88651019e08440b58e851cd20d1c2cb87291d06083c8008e8082d71944212808f02d63e2c46a8f5a82d7165c229834702d6102a067c10b08fa153c36288c70ada222427a85830b3e14441d6844911be124c26480cf12ce11da23ec8931c8e3a147348e8305f629d4166852905b6181c740440b9db6128442e86cd051a03046f343b18b0e0ec42d88210876319441ee906d02160cac32f80410ca218bc360840b13ea16341ee810b00220ec42a5859f0ede17e486684f288bb29d477e445b811e3b742cb8a6088a7322473c409f8082196404f43b18216015c2cd83b088171d3c5b7823f09d10a16085828487ef042c0d2891c876306943b443ad80ae042c2cd84f30ba21da2142c59b14d106fe5618ae90a32152c4cc84b0813f2bd4574854b050a2a2c25884cd013e06fa0e6c47f0aa504c604c8065039a0eb4098801313150eb6032836700ca0eb41d7c0931c1d0eb60e6809913050e7e1ed89de86cf224c737417f87b623e40bf8910839b01947b381cd0f823d7a0e6c0651ece01941ec8099086e36340148fe9026339bc14890c91d8d02661d88065020e04e404c80bf02620734761830d12d63d8a0e6c1070272164c00083668263026405f83b1000201940988f5d0357209c7614131800e020c08380db853e04e204cc06501323d9c18683691ee50266032875d05ee0ec404c8f5f11f623e204cc3b10002070a03dc4a715e101ae1ee810903e9019603d81ab002e006c00f809900d6019406d83dd0262253c1cf41318212036e00b801b003e0ebc3fa80db098a3f5a088c08302222bca06dc01f13e23ed203dc1ab002e007c04c806500f605d4083873901b5019e171806680f706ac00b801f0026019403d83dd0d8e04c47f481cd129e359a0e6c3dd00263fa400b801f098a07342d087751b5507361ee801113163fa418a83751b6904c6084807b8356005c00d801f0026000404c806b00ca04c403d80db9ad61664770407b93160eb426283f7006e3fa42cc82a91c523edc1a680f501ba0eec0aa852100f62d0c22f81cd01b50fde6d38dbd0c92149419dc5e5080904c600b801b003e1ce441e87cf02621d5a0d5c58b035605d608381748357162c19d809900d61f7c14681aa87df04242d8817502710e7e1cf8e2a875f38f47da83ef1b750eb62db83d91f550e7e6218da88133026406a839f011e0bdc0f48002873f026406a83af013201ac047839f07590ebe04c80d500d602641d682270b26023c05f80830016001c0d38477092613942948edf061a109c773842f1232080a1d6c0bf1dc60eae2c9808f06cf020c00381a6853f164c0d3c4e3157611d2098c27d075902660988099044e0cec00083668133019404c859900d6069c00d80171a861ebc6b641a7834e0894001808f0a7a04e20d3c13100ca02642cc806b08da35b2098c065013216641ec81310026006c00b8011007e34fc3d188fa82630cec032809900d6166402a803f053d026604c8001026201ac0d3839f844e0d9e7f782050b260a341d541a7803e0d9c3d78ee28263019404c80170036007c2d0806d1c4e1ebc76f409980d60264098833b08da3b8a098c33b013201940358fad1306024c7154099867601940358099097611b4119813909f6140c3ef828d15320e7c3ef8357012637bc0d088e30262069a04cc06500d602644c1806d012616246a1409980ca01ac1d78099053f16246d9409980560f9c09c83570fbe1ab40d088e3053e069c04c8155212d0ebe03580931c690eae3ef81388677000c1d7808f027105b62a98abb09d901ae032806b08a6000400f801b002e05b41d581c306750eae041800f15ae007c084853f1f710cee083808306761c34205854707ed0cee08485be82db01ac0b6833b104a035219dc16d08a601ac041800f15ae035400b801f06763b9c2828d7082db114c03583ab01aa005c041800f15ae05b4386850512d636da0b6c01f0002020c0078ad70b2605b43288aa68757114c03580d5002e0eac38685051ad1114e03583b18b62) (ReplayFast.packedGroup 6 0x8e611c81291cd6005c6a94239953e39a20cac195002e006c69941959a9e00546e840cf80822e0c04fc0171aa101ce03b8073013e01bc067819509ae0a5477380191ae10656067809100e6027c4a9806f09ba0f6c097804102521122097c8c31da1033e039809f00de004c0c0864d019e04bc63080e7014e11e44bb82f908c2121c78240a78c9a029a067c06f019e06064858de9002a359a097cd65002a379a039c09f00e6261403740a78212146c63080e706fa3ffc091812e80e7027c039864d014e146c57940a780e6027c053895300de033c092cda3002a3892053c09f00e6254c05380cf82120602053c06f014e368400a8e22814f01bc00983db05f644c4067810b014e0042067cd77002a37e2053c31500de029c49080151b3e367419b851b18c214a41f940a78c9a01bc0098651019d01ce04f83db014e01cc01d82391f161d440ca8124847300ec03783db003a11f40928e2480e701bc1ed823904ce01cc7c54267803204a46d14239846a36bc00a8e30846b006411c40a780ee029a0efc3db08f906560418b76824b00ec11a81250cb232bc60a821e814f027c03780a7032a36b40948da0832b01bc1ed801500323e240398e2e814f0bec89881df014e01bc11c810907aa365a053c0a71b2e06546bc40a780de04a46bb8289014d08e600e81291a75077e0378015003208e408481df07aa3c5a0efc1df0342010413a83910fed08e670c87910cb2099c4798e2b11d638b20cac04103bd029e0dc838309aa06540d9409f80de027c05382391d9e3b341d8803b074e052c1ffc34720050ec626e83b11d9e004c6b180151bca08340b58479090e052a1d8c3db1d8628ac00e803b08b508e600b84dd047207a42898d7083d30be40f442398036005c00f83db1ace20f401d83fe814f004c1d88ec11d9e3b3432c804108ba08e476484eb014e3b2a22ec04109ba0f6c7618a2b003a116e3ae8b771bc90ec600f8017076235cc76e89eb1dd10ec600f80170036117400983b100762efc0a589eb08b50ec669a816b076111767688d671bd21a141d84459944a052a224c83d07fd027e430809e874f042c1c4c01307b600420b5c51b041a102416185f707e5027e037845d07120e9c7ad8f7f0cb2027c0b58f7b1efa322422c8336874f01bc00983a71eb201045df83b19912165c0a543a780260bec898814b177e010418a8f570f2223ac35c8f54871301bc22e8389076201bc00b801b095a0e9a1d8c06f002e006c1d383db00e6368a1d3c3b10cb238921c4c06f0036005c0098389074e124401d8448892301bc00b83db00e636821d3c2fb2262052c5df804100760c542b382cc87130e9c17d91310296144c1c48d3a88bb0f6c24884a708ba3d6c7b28129003a11f470b44a7808200ec24acb7d1e9d12461ed801f002e006c1eb845d1c6236bc23ec10916ed11760098449977e229c0a543d7808200ec54f43b187ae35221d3c5131a8d0bf600d8e2e855f007400c801f07b6361c2618e08852b09d417c88668507009c3bb40e7892218cc067406f87ee01bc07381750b620bf20cfc08d033d039e073872301ce01bc44982830c5a194414a8e75055e39da1c7c0891ba10abe3c882f90d8229d429486ff0e5a0b44166834705a60174374810b0ef613e42c183a6852b01bc14a873906d23a9a0b5c16b09d50a5672a8e530c0e0be42948a7485071174073c0e70caa1944037889305060a5473a8e731cee0be4258429580de089c0f782db17ba3aaa141cea71ce216bc752410d85060db2073c295071e224c03782af021a039c722410d844e07bc39c810c855f01bc72780e785ee039a14ac06f11260a54157438f850a0e3c03788931ca639447228e5505f20b6c53a87670a5215b46a5438f91260a5403742af9ca639442d78e44852b0bdc001808911f60da46ef40e780de07fc0018207011e039c085829500761a7c6a78b551ce1088608482ae843b042414a4217892a0e3a0c0c0410f6503ce23f8473042e0fb2074c0410cb2088410e82ed04460602067c1430a3608341d88c4d133214241f9406f80de03cc03780e9019e196422440cf80de03a406789710cb21b1c44980bd0cb2010423e8529094e1b1c0fb84cd0cc20cdc73a44cd810639cc7468a6511b1033e03780e912e2033a264c2fb1329033e067806f0cb201044498e710cc23a9223ec6c70ad503a603780f300de033c44980e8814f1cbc3c880a70d0e14a43328bac81d31964074847c89631e44475447d8f3211f222ec6c108b911f6020865908fa39dc3308eac88fb010432c847d1cea1984755447d8082196425380410cb211f416582208953277c6ea44a79c8a1984728447d851a2174249819b0a52215222ec3db0a15114e477875081d323cc15680410cb20f6c32382770c722ccc34d869d0ba603a454b878c83bf00b45df406f912601bc0018089105a374c01681df177d112e32a83db15d9112636383db0ef901be0378893000610ae0ba882c80df11f432a86c500de224c05e8e7880df11f42a788930006181c362865507b602246e9806f0c7110961118bac8817023441640cf819e0fde0188776819f19744bd80ce813b193c04e43b18c320fda1c2c10707090c0e317895e8203042408041f38ca607ca161c1070c450abe362855c852b1b1444442858c9e1092108c5a7126906fe0838b12835b))))) (q (q (q (ReplayFast.packedGroup 6 0x13c0bf8029088e074c23c84be82ff3a740988e7c80ef05fc03b819787b6065a0bfc04f054205fc03b8343125e164c01d82990caa084c2c9808f0076101c271847708ea16e424984b703aa1394294855f0bbe109c2178221043a3d8c121c4031d85088667c8f611f7e16bc845421d8abe089c39c86690f560fe484542139f12100c768417f80ee0f6c0cb817e8397007418b419b803a11fc5ba419784962baa0bfc17f009e0a820bfc077009e3d7c49781cb14a63eec1a390011f6e013c39489e51f7101de03b821300ee065c0cd84b902fe087474782f9004e25f210ec17f004e1054095419b80ee066c109c04f07b6009c01d86248337065c03b804f1f06013c1ed89cf1f721954576819b1f75065e229807681d3195414c407781d201dc0cb83e7009e12ec7a98f7512563b1a106c9a90bc63b520cbc07701d2065c027815f097629147ba834711d903a6027807714a603a410684b9191239e474783ff1d2108360278fbb1f06066e4958ee081d301dc0278a5301d2065e32c84b281d3013c7dd8e89068e0f2477040b38942289203bc07707ce03a402780b282ff2c0473c40e980ee019401d820c80ef013c03b8f5f032e39ba03bc07700ca013c074817f039503a6074804f01c21954047803b07b62c7c3c3847f033503a601d804f07b63a24449801b061a03a2055c01d0155065e02780e1011e00ec1ed84a108e611fc5bb8e0e82ff013c070803b07b639f425086cd16ee387203bc04f00ee15b40cb803b0ca2113c38f8621078d03a65bb8e2880ef00ec03b80e907ce023c46a804f01c239bc0bf889281d3013c059806501d208362c9808f02be013c14c84770cb2128416e40e9809e3e0c7dc8e891f6a3b847db865901d20bec14687bc83973e0c0328f5e80ef013c03b806502be19cc73a8b011ee502ce7af8b011cd501de0af803b009e01dc14c85930cb2322416e407782be013c4b88f5305ba0d247c1406f803e0074704404f80de00fc10e806f007e0f6c106804f039601bc01f83db00ee084c05982211d9a158c4c3422183960884027407784863b342c480771ae1090e17b806f007e0f6c47d80b305ee000c0448e3f12663852110c07700de00fc1ed84c105ee02cc00180891c2a27cc6a3404f80de00fc1ed820d0442099c11086b90cba072c7c482af12f6013a110c1cb00de085c037803f04423e847ac8f8900de00fc1ed82431f4a1b0408489df14ca388a121c75b00ee36820e5c3690486072c35c81cb12f601dc133865d013e013a133c65100de00fc14e82cb1085072e1b481ca84ab022470541cb80de085c0e58ed704aa3b44037803f07b6042403b89df1aca22ec6f3425580de00fc11041cb85f6072c12a902720ad0956037892f05f60b4419c8a0905f60b3403b82550ace29540448e2115f6382212ac6c10c86181c28e8529039f0bec166896f039d090e1ed806f007e083210bc6590ff9072e0e5806f007e24bc10b82218212015210bc2fb1f163e1410b88eb1f0e0bec2e741cb83960be40ba806f10ce00fc1ed827700ba023c0598002839701bc497817503960f7c110812f0b623ac2110c3df00de24bc0ba8b5f067201dc82b809f0b15072e037892f0442072c768422180de24bc0e582fb05a20ce4130826304ee1b747a78afb1f0d085e3c88f8a8397144c01981cb042d0836084900683bf090c81c407b807e01ea0cdcb770719040602086590202066a0a4cf65003a385a022c3390089039e11584390291026e773801f1d9901ce73a801f1d1d01be0ef80e700e6026c32a806f07b60884576821083bf083404d4101990642dc58640e780e6026c106806f00260424110832b11a616740738101025e01940ef8a2a8203004c08081df84ea115a080c0cf10c2027a04dc073013601bc00981df0202085e363810912d219dc28d861516da03b43318545194e0f0c82d41df80e6026c0e5c1090681060e4e681cb1655026e084806d013506067a7801b1c31026e03783db0212026c0c0823903061bf40ef418380de08e40c1887b1c91060e00c887b1a95060604d88b3013601cc363806f07b6060c0c08861014d026e039810900de0f6c108809b0dfa027a0aec8f71455026e04d821100ca05747b1409b8422007c00c81291b0e05746c9407380e6026c106c03b0439026e03986c50caa042404d83db20da085a04dc07302120cac04d806f041a029c1d4818081371b1432a83db013609544cf821684ab19542a7825501361b1408588d309ea167c28783ad0826110446f879f10b20eec3a942359eca005c6d7420d82121b142a783eb0a22234c037801307b606842cf83ad01ce23c405784d911bd039e362854f07d6144413f40a7846a365c00a8e18813f2a7c24a407380e6144c039809f00de254c326801302123184053851b01ce28fc09185d480e701dc04f807300de08340ef823904ce0a5474742678472006414a8d5c847324f46ea80151aa50836037810907b601040948d53002a12a20efcd51003239e204fc09f0a2601bc04f803b00e6077c09f416b9cd2007c73c413f8782007c474409f80e601bc00981950212027c067851b041a05ac45784790296172411c8017027d08e62438e76819f033c6a7801f1aa5033e00b80191cd5027e03781950026033c11c809f177e196444a820d0632121414380570a961f3204fc09f1cd1) (q (ReplayFast.packedGroup 6 0x379a109c1b5008a01a404f8101083a013c070865101660f6c4e489df040706dc71041b580d202cc7c481b5000a002c1108ed0836b01a408080b3009e06d434b8212836b011404f80b3083a3e1c16d86510532020450c86ac827729ac69d4069820201a409d80b300ee010400f865105321804040886305a613ec4498a39042e010432882030112377c6ee81b51bc1080e16c825c836b1e442bd859114e21d7c33d885e827701dc02780e1083a08dc3aa801f00820f6c44989df04ba02246ee4069820201a405980170ca2010433081b505320204449892f04f6108c748813b1d1d06d611b841d11263a320a1ca6b1c5d01a608080451b5a19440348041016601141ed86611b5618f48398daf0b2215ec1118c8906620a746a94069808202cc02283db042229ac034896b1acd04060228101013e02cc02781b50286038411f804f01c20f6c07789df036e387a077c4390456224c3f181cb143e222c334847b06c61ad413487f30f9203bc02d4143836a04047c48f85008a027c02783db0eb6224c7c38e79143e0994419826104be0ce414b81431f161a5c39441b5808a040404f80b31b2e01140da803f112635420dac045036a34ec044847f0642013427d85031b4609c46cf41b5809e03841cf4101816606d403b804f01c201144978203003e01041ed8893020214a427280a513be0974044846b0fc6376a12ec0410cb21e1c23f825c840702cc0da80770082013c0708045125e0f6c0808529014a277c101808d011234ca101c0410cb21e1c23f8202836b01140da8211125e02cc14380410cb20a6402e88931d16287c08082650a521ab40528e90850f01144978d53011a06d410880410cb202cc3308dab020212ac6448daf0b060b1212ecddd12e2378211fc00501ce3e841108ed6836b0104059865907b60a640da42039a8a25c46a441b594d60172059c0b9009e06d411f80b30a6239ba059c8930166013c05c81b504063dcc11f8ec705ee0f6c32a863f20ea3dd40228d8d002600541e88b53115e383c24285cd2262152402e80470f360b0211fc04f017201146c680b31ee208a410382f71d8d080e02780450172363405981b504061c3411f88931cde00fc43c83ae847f06d402780b9008a36340598203088a00540b28e0e84070be45aa8f708167013c05c80b31ea5045e17682bf04ba0b42059c1b5022e02e40278045125e19640208d8d07b60054707826700aa017404180b3146618e20dac0b9009e06d4737803f008a3d7c48880e107b6000c04489df1c1d06d6027804501723d7c4888892822f013c05c892f06cd03ce11786c88173013c05c811701e606d4101870d0ad2243c7264203808a013c2988d56836b02e40228215009e21846b541178172162405c81b5009e01146d38d5701c2045c022804f0112260c6a041b5811a013c0228215022f23546d340b9817203cc027811716f20f9208bc41b022d02e602780b91f060a1c73e8117009e038457080891306387205cc04f050e2de4079823f036a02e4211827b040508fe027828716f2045c00b80f3052a0a8414380f3009e02e4211892f04f63a8409dc13b0af60a6c11f8052854303cc328804f12263a8a14ac651009e08dc20e86611d3d0a1e0228349050d045e0798045009e366c02083e5052903ce0798589009e01146dd87391ad503ce02780f31f2e045c02780451b361d6c4f28f9881e70104165808f00ba099c165808d054203cc08b865512250b2e57082a1809e011402081170caa0a5413389131aae12840208045009e01745128dc119220c3400d839f1a81045e02783db022e0234047808916f201741508a6b1c390a8602783db125e29ac0a6411795c2045a079c041009e005c1ed8e8901c203cc4ef8dd8822f01140278d9b022e013c02282171126355a08bc04f008a36fc020865900360a846a0805d073e1d5c10b874d16be355c1468116852b013c0228d9b1b4e038414a42af81122352150c04f07b6006c5358d40852b0a5402784a113ae1b346a04287809e369c7c18f5f0cb2106c14340b980ba023c022804f0172244400142958cb2013c4898d5681730174022804f1b4e02e47af428792263a22135c10700b9099e083805484430bec29d893909c1080e472813a82c70234062c1e900050116062804500521dda062c04f0542058a022c045018a01720b1c0c502c6011402e882913d107560e0826282c703140b1804f03aa0384022803b07b63c6c5bb8df9011211fc0268f230272065c05d8e5883ab058c02280c51e2d05fe2c88a0082c71e9c0b140f3811203ca0b1c659008a1d440628050829b02340448dd882870b9483940778cb22452022c04500ee191421f404582fe065c027817f00ee111c0b18479011e057c0ea804f088e05340b18479040619340a18633088e058c23c8433005200ec23a847304d6160c24984a11ca6109c17c90030a520112101c0bb1cf905fe03b817f044200a440e8447011e00ec02783db04ce3fa404184d1086611e4239848709263dd47ec8f9d1fbe109c11382f9040614a4354426780522074223808f0076013c1ed821d1ea63e5c7f484d1131e0c3423c84fb1f3611cc23a89250926160c7cc82c5084d088645c80830b3102ce73780b31ee9087609880651ee105fe03b89eb02fe023c0af804f03aa11e431441d583a6296423a417f903a) (ReplayFast.packedGroup 6 0x7ee10090031d81076e142811701123842098c49b040204c20b1c49b01ae02741ee8407007a0a74489871500220304319865302c602540a581271446160c47a8e1082c7058c70b41a58d8a084a06bc0d7013a076c0848001034a07ec1788e6a83f7004c1ee8fe90022084401e81fb1d85069624d81a483b7035c04e8113800203ba06bc09d07de027424d811301ae3d9422c811301ae027408581db047e39aa0edc09d0216044c06b849b07ba045c12a8c431b123b0c0ed81fb8f5e3d3a0edc29d03f608ec0ed40d7813a035c2d8814a81af0274085849b0d8a146c46684f480431b14017810b0042143c06b88c70b3e122c0a7c48507d1035e2a6814f01ad044e24d81130349076e21b8f608227044c001849b011a076a0f9c08d071d044e04e81130357050c0a541138a6a04c44d880030a82044a098c0931bc9044e0448e14818f3d6c17b8ece813b031c04e81131cde097473781311ea608740b78f730c9e18ec0d541319cde031c25181f302610a561a682878416098c1a988fc83e7288c0f98f7084bb128c5118f710262193c31d8f75118a36340d58f531262136c176820b04f644c402e41ab8522168a098c2951d8d044e04e849b1416126c0638e451126000420683e308e5027604e80c70936044c14a8a231ee2193c4898f5305ee23ec47c83ae82273b1c04ec827018e0a1c04e87151d82126c1f38a2300ba3b243ef864f051a1e54089409d818e0a1c767849b0b22288c4dc84111d923b2c294864f0d7a1cfc04e885911020662063c0c702623d7c24d88cf05bd04c606381ab04ba04c414a82968263020c0078b1f15ae04c214bc853011e070a12ec083000e1cec0d58083001e097458f80991d8106ae24d810700ba291452140c7818e06ac7af40c7852e031c1508e6f054a0f6415a8f71086e283c6c642b59cde18fc44642a590c23d4a150c827018d0a5e0638297104e1c541d48f52845308a44e240c79d860a5c0638e450537191444640c7818e1b0c61d829a82633dc40988f528537166476484371ac5031e0638ec71d9e0efc7224299805e12340b2827d08860302063cec71d9e031c02e808f0679031e24d8ecf0b2223d429a8de4810b02140634297850e209c14ac8b51ee50a1e763825d891e3b3211fc08d05e1084e00c84350e06103a0edce45040239d20d2cec304023d8a0b1c47f15a63dea093c4f709f2049c288813a81932754064414f88a215c20a1c08f01dd04ee0d2855b0bea062208bc6c508ee054c208410f8706032c0df40f3811e052a077c3750066146c317833a81d30b0c19688a8818f039406340e78a3644ea062c4a3056901a60208069012f01640598145008203a2034c097018a010401f8069011a39e40738e7e818b025c0628069011e022402e80f30112005c1ed8a6b01de387a079c3db14d63862062c0c500d2023c02e8089011a016404b83db14d603cc38a8dda81e7005c07740c580d2023c02e8089011a016432a804507b6085c14e82311086045c3854097808a01a40468097008200fc6a8409780d2023c02e8089008a0f6c09d8069011e0174044808d00b201141ed8a6b0e2a34ca034c06907ae000a034c0590caa02cc02283db0532000c02e8a6b0421016602c8069088a0014032804f01e6025a034c005008a01a4062803f021e2b8404681339d4e1ce4729410f9b8a1ce46b840c580d2001402c80b3018a023c08782671e89043e80782f7026503165708065008a043c6e54069800a011417c816300d200fc807869f179e393a034c059029e0314002c005008a01a46d08017028600fc4498e82828701641f28143000a01a47d0801700b202cc1ed875b1f4a224c32485251d0600cc407803f08f2438c2a9805c828700140228da100d301040a1400580d200fc0208005002e02cc11f8069007e010400280170006259c1c2840a836b023c08e414380b202cc32c8299028901a602c814f00b2050c059400580b202cc0228069000a010401f8d511aca02340da8afb1b46367c2c88649034d06d657d89f11b3d043e019810e80d30164034814f811e0516133805c828700cc133811d00b901a60348002823b164c14c862d034d01a60348058821f164453f81a7092618b4109410190721a72034c01300020f7c05980450712020c0d385930b0a257417d853b15f62fc4166810f02890166059840700d2050c002800b007e040408e825d044a019402c89c51e090476059801f008a0be411984fb023a0be4032814f200603141668207068e023404482d30d3e02042048d32829f08846b94101828600fc03480450202053c4498e8e829f00fc02289f70369050e03480650166013c1ed8407028603841b4825d00b2277c0db8e4080b3007c11984fd044a16444f9820505e60bdc17787b913fe029416b82c9054a1d943d285e10a8620843eb84af029e076c02c425d803e013c0708065008a372c2c88893140215bc6ae421392a242fa0a1c0690426011408083db0006023c044814300b9084e03489f70425085e5358dd4842701a403280b3008a36bc08f8d66836b058c6a941018002005c0628dac80d30114034809f02021944059804f07b606d40708213000a00fc11982170c7a41cc11fc8931d0a3a0c4ab8e46842f140c7d282211db1084e0da80690202084c02780e10ca202cc1ed89df142e38942c88e230806))) (q (ReplayFast.packedGroup 6 0x32629d84c8817b003c0418b1f00b102ae05e80ab039a3d740648f6707ba04a44c68e0d139639b2094ce6d0252224a0e6c0ab0192253c7b340c98156032473640ab87b601042a881cd13be37444b88e6b009e39bc0558e72839b02cc064c1a30fbe0d5c146808d191212842c180c883472c0402e414789423a4a05ec1470aa229e40a380bd034607320e8c385030907360e582991bad072e046800305320a5a0d1c3d9007226341338e331bae0616580813882c727c474b4147817a29e40a383db008201b44ef81631baa0844449416387b601044ef807712e20d246ee4147828e058c0c28e871c4e0e14425418587ce04e41c281cc82c73a4c719815f070a324479841478072058c7438fab1c4e277c1a686351dbe0e1409c81b1028e0a1c7d84163804a06140b183e702720e143ef83570242088471c4163830a068c6f58eed070a04e4370847902c5068e28181a307ce2fc409c83850fbe0d5c0908e3883470b6c00f80390c0218d44c68dea830b0d2474941638aa63baa090c2b3041629dc0d1879703a102f605e809112d21b1c027812102c619dc019851b0c2a13d4331859d0afa156a0b1c16301790486090816380361b1c0278a6511263a1a090c657128d02f60b186570d8e02f4090412799123552090c6570242072c01c804f024d058e3638163061e072c02788d51dbd058e363830f02c6013c1ee818513be389c0e6c3491bad06160e582190309072e027808d011e05d472e4185809e098c19c88d516be3ec20b1c04f024200e40b18dd702fb0a5c4494163809e0ae409c808f024f23545708da4824307dc1c683dd13bd027638a803c810f083c2d5403d80ea042404e8127010e01d414e825f04ca0f74378801304c60ce411b804f007a048410e8d8b1ed23d7421c89df03963832093c4f100e9021e062807507ba021a090c71306f201d206cc01f05f9027603a810902c601d41ee86f1009e00f43fe86330242277c1e98127030a036203ac92f053a01d411e80c1013a0ddc10d409d853a07ec03a823d04be099409083390e2a00f404e900102fa3f6a0afc01f02bd05f610e82d100020bec0e18916810f1bc4009821a80eb01d414e89130c66097c132812106a61c5438980c107fa05f40e6823f017e021c7b18e2f003608b411d8fc2810f08fc00381cd053a030403a812106721f7c38a87130272027424c808720023f4211fc1cd053a01d44c9825f04ca048419c8715007a1bc412c8013047e0874062423f9eda08b47e841cd853a030403a825f04ca048419c803d091e0a7c0e680bf1eba08fc71341cd853a1f7c09c80c11326097c1328121067200f43788013043a3d740e68e0c853f01d414e87df02720eac1e242978036005c69f40879c1a021c14f4259853a04841a983fd02fa244c319871304770b8c33642318036005c6a0415f802e369a04ec9f100eb24bc04e823d00ea08ec14b8231068e057c11883470436007c7dc8b5f107908c67e68fbb058a126c32b88c50462370451182411fb1086e14e821a80eb0a5c164834700ea057e32b82ca80eb0b2414b834702be027411e829d007a0b5c3fe865302420dc4800835907760ef4158839704b2283403a822f16be3f6a16bc2c9052e0d1c0af809d047a0a7401e82d70ca604841b8900106b20eec1de82b1072e09645068075045e3bd216bc3470597243442142c9813a1c54162cfcd09363f7c1008ef8856b03847af426b891a241a04ec92f013a08ec05f82b504d6164476f84030e2a3ec2135c23b012a09aa15ac09d047602fc7d982a58936282c77442a1811e069a04ec09d04760a84152859104d60d1c16782db056a100c38a8083000e3f44292838708090ad604180071dda14942028479090d0a9611d810715063bc420187151fa90a8624c829784d608ea04ec23b013a041c7628a8308061c547b6425d8b22069a11fc01b0439058e4c986f102c6244a10dc12104be0ce413281ed0446243410d423d813a3d9a11dc92f03f71c544d28013053a00f4090825f067209940fd821d85a20bb442b81ec81b30a742108a0d099e03620fdc09d1eda2d7c76241db839216920c1c02510562d6c11e8aa10ce215e43b6417d86660ca410d4163853a00f4329812106e20d641dd83bd05620e5c443413181c6016a082c0f5004601e206cc03d01b216d40828b19043503a64098f6481af146c0748ffe818b0274084809d01ae031409883ef0936101c0b1817d144605d402e83ef0262058c0ed818303f6126c1ef821d047621841428f5484771ebc0b5421d861620c44df81b111f605aa0fdc3df027e218403741db82c60f7c1ee8e4511863b240b7809b0f2a2b5a0b1c01307be0f747f4816282630fbc00e849b07ba04a401c8b7714462bbc70840c78b620172062c09d021202741ee80d70262076c24d80130002031c0fd80c504fa03042f3850d0161031600083df018a04fa0fdc01307ba2002063c01907be0f740a48d9505663d6c06388fa83b7004c1ef8fe90252058e108809f0f5e2382098c09d0212126c09880d7013a076c0b188931cd223ec51182f91ce20a1473a416383b6126c1ee898d1126058a062c49b08e60bc423f8e09018a38520edc1f30005058e3688d4e8263126c06b809d02c6288c0fd813103b6024c70a41fb94120ce413e81fb043a0a147aa88691d91087676688691eb1) (q (ReplayFast.packedGroup 6 0x140c0a28149046505167b280bf087a03a4119413f8912148c4074085827e051414884a1008a3654042811b1c2d05160468416827f031404684171edd04861a58a4a82371914017848d141209f4202835f0d4217441b9878c82270dec22a805681db03b412980c5009e00147a8810186d23db2076c0c5009e3d740028f51011a013c26e8003003a383413e8869008102f62a08a8e80e739bc0278049818a39b2020cec7009e3b1201cc8271c89001600280c5004301240208021000a03b409f803901ca007c74480731d22000419e4073803e3a2424d813f202202f403940ed81da044c02040ed8042010400280ed07b200e400081c3201903b6010803904ce0124020801b1bb2000400284711b9d012601089b700820084002804901da007c08d8377000212747f784730b06293423c84b5020206e41a583510c6a096c47e411b893a000453f801f054901260028021008203b402480bd000a008402080ed0092007c24e811b04fa0304504828d0672055c8008fb682370014020801f093a2824147833900ba15fc8088ee6817b195c14a404986ee006c00f848f1c5e29b40af4041828a031c0c88893017a0084002804902423a8c01c849b0d9a376401182a90082136c146885d02e23a82020ce9d023611e4020827d0b59048605f81930306136c105834b0241060e32b8039080e060c344826503da088c63f825b0241064e0c98653048224c401282ed00720ac430082d105a60ce413084df0dca20ac1844193817e00e420381010c6a060c344826503da088c10f82b106110126063819111260014024849b0d9a1062024c191017e00140108893018e1f7c02482bd041629dc0c981a280931ab4132902b05b601220c8c005017a224c74488271c91057e2118657060200e43d44145936e0082080c107056503b600280210052064205ec021007216c40a2404184fa0402010c00501da008400b8041032a033c05e81a88083008400980ed02be042c0e682110342035c020827d120907360af80210227044c00241918c8a0d120afc0050322008400f815f138605720c8c64507b2008400281d703222c7c0e641d78042004c076848d02ca0f64083826b034229ac020836d015d073600b801b0462123c6a34191802e006c0008231067a3522034c1d708190086449802101da00140c88775039a01a40fd88c51d1107ee23680031c9210d43688469214501a66a9880300d234ca0e6c1a9039a27bc4de41cd820e3a2435687df06ae000c27781cb811237520d5c50104e106a66ab88271a95064600280210936155a0c5c49d011a225c0a9847682fb10c4303414d9362054c7f740219126053407680050e0a356c20380030112377424d89b1086e1b447528e8d0c7e00842c78eaa817b042c1ee80bd20190536002889302fa062c00190010c4e05320c5c005112605f416d81ff104e0b34800838103e207bc155835d0622000c247808905fe1fec3f8826882fb012474f40ed818e03b40ca8299019d03b6063800501da05f41088017003e1dd433a8daa82fb03b40d5800481db00140638017003e03b40ae89c31b4d03b614c8017003608c44e18d3481cb0f7426040e187ba29ca03bcd4b116a3572024c46d1ca1001603b800501c239b40248f6f136e247c7b34077800a03840248e6d01da3d9c64481d30b0611e403b8f5d08fe0392076c00501c20124736891f1edd03960348e0c81c301140248069008a038400280b303e60b62070c005009239dc70b82511b29028e2c180e5010a030c23381af014606440c5409780560b0c4ec840880ef00cc0764005800a0f742e5817c800b0014024807702fa00e47498e9b0b22025c083826705663a1c31a8a011bae16f472589571d32082c14040979d2600942c8805d011e025c1ec80e1141d05f6002804900ee35540be80691bad019e0158525045e102403382c282fb005c049409787ce3a1a03bc097136e01da076c51b0c2a18bc20240d78d82147407640bd834200ac18a80d6812f025c024800500ee00e448f8c8911262a0c00f80bc82e316f410540e18106069a05ec2671f55025e024800500ee3f3401c8893003e02f47d94077800a05f402480698056108c13e8a09120a06a40b3404187960d6a002c049012e01a400280b30cb20f6c0208c7b00b1010603b8041009e03841ed817f13be3772002c0770cb20f6c0ff8ead18f60012034c0690166072c02081cd00b225440b841cd80820f6c2c38e8d05b616441b2805d042e02241b041cb8b0e3a4204bc349012e02cc02280490836247c6d740978082025a034c1ff00d1068e35f834e80b7039402d40ab803e006c71340498156003c041804903462c7c7b6810910fe3b144b58f668347001c027867d03460ad4735810716023c220d1c0b30e1a1964041800f163e41cc0d18e751ce639c44328e44834702cc00580bd84ce068a024c0ab0092042405e81cb039a007c7d58b0101a907360078083163e261c16d81cd057a324409c41cd8d1e02fc7d741cb9d2602fc7434129803e005c6d24049815604a40418379017a002c02481fb1d25012602480bd01061bd441c81cb0036073413e83a4839b25145808e328397002c64881cc82c724fc1d58916825302ac05e800f00160a6414b81cb1aaa058c74a8653161204a20b1c75b02c507ee1d581cd84ce04e2094c6611d2d) (ReplayFast.packedGroup 6 0x3b4c08483dd16be2bec44983391f2239ec13086070d8214740fa82650a52366450f885b039d06a60f2803d116a3b440d1849b1412030419c828d05a21ac437d89b08347200c6f3419583ca00f40ca419d88fe0fd45de84fb0335065626e81e50ac2138427d819512ae2d7c57d83391412066c037846c83373e441388f94832b123c769419185a6261a0c2c04d1acd060e1fb804d1ec503e60d0802b07a6035a065c0cb01f223740c4418186e61cc203ec2070446082403e828d085e1f420b8c771073231c20b5c02702e2192c0b540cf87361b7a016c02d0492192c0f180cf03fa0914173416b83c224dc0b54153893611bc0a989b082e3091c1704061977e018405640cf805a033a0b5c64700a607840ef415d817e24220a0c1bf0faa06bc0a0415783720e0c337825e826702240cd412b811e2952093c1c7037d048e07a8382822702340e5410183fe08148648940819f078c0fc4099817e1f0a026c04d129e01340328963007200cc1ec80cf007e026400840cf8202013403289630072033c01983d91ed202647f48ec50452362a080c963019e0134032803900660f4431f83d915ae0402079c0330a3e3132073c5530e2e13b2067c04d00ca258c06240818c9a2232033c09d02461022026c963009a146c084804f00660f64079806700723fa418780cf01ce120c0ec847908c615cc3e6858302e1019e079804d0996146c084804f00660f640408fe9061e033c0ec852d085e1f9403340818066013418780cf01e6044c265804f024e29e40404127833a0da4099411384a60132079c04d009e18fc4a680f3018a0402079c04d009e18fc4a6851b0e7a10bc57384cb01e614a42c4840f0f4636dc53a818281e7146c40484790e7a114408489a70f9a044c2c1859f01e611d2026c9630099020671b84c51bd5019e2c4842d1b6501360ae8081009a049c4a1890708f208bc2178181090e0174083859900cd049e0ae8081009a02cc117842f0fca36c44878eea80cf074c3f28e92809b241c23c822f085e19240958943024e08bc217890708f21f944a18553009a0fd402e808d020e099c03385991bad049e019816b020e1664093412b8256055c2c8890708f2154c1fa805d08de099c033849b02c737ac4878d3e82af241c23c80330aa601341fa805d011a041c13380671316051e699890f1b9904ae095890708f21924019855300ba099c0338157052e024c71d412b8066241c23c864902d6041c133806703a6262c6f081950125049e0e987e51d3502060ae81270066068c02283d901023fa4083805d025602547e484c502c504ae3b58fdc8103049c0ae81a3008a06140a380810322089c095828a8347068c262890f1b79068e77a89c11ad5051e0a38e930346434c1138479026e3f1a0c2cea3011a12840958473044e11e409b8fd8824f0574093804500660f640c286810352164464481ab104e131474b41ab9ca2393c72582db044e0f3419e4185824e00cc1ec818503533fa4041810702d506160938045035a395414d8ef0824f00cc0c281270326262c0d4882705ee13144f98db48353162408d81a88327041c1d5805c824f164464481ab104e138c27d8193115e049a0c9c739032506ae72889c11a9506160d581cd104e060c29887390309073678189c11ae506ae0d581ad90c2131475641ab9caa08546b941a99ad234d40d3c0890679068e0958e928327064c6448d588327089400b8215076e3a92093c5910b12049a0c8cfd7098a3bca0c2cfe1098a3bfa040c13708f218fc0198487068a020408385990515060e7e989c11b71060605987e51f9905ae0b6805c80f71c3c01f8655035a01ec02b415f807e099a089c033022505760af823d006605740af859102d6241c135847902e303141838e0c82d7191408d859102e2209c0b58e0c82e337940b5c089034d057e0198039007e099c52280b300ba00e44c58083054105760ae80c51edd05763228f75007200cc01f826700ba291415041578e7635cc3538df4806b2dc43ed8035057e095a0a4c35100a5036e1ec80da828b1afc11d413f809e3b7a02dc01500b50416002816a81db23840ae406f80de0602067c6c10605032601b810480b3079402c40b983ca02e204fc913000900d61748034813b00ac161408580e63d4a010c1e5004101d604e8004807b00f4002407380ea0012024cc55058100e60428073010a012404f8085007203247358045019e06aa064c03913e2027e0428049013e02147398e6b0a0602fc00280390d6e395c5c682f4813f051404281f3000601140ca4039813e021401c409f810a39b404f80851cee0214722895713ca39d204fc0851cee164404f80c9023607ca064c085082e39da04fc0851cd626e4739408581da031404280b31ecd02160428005018a3d4402280c9013e224a064c085000a04fc0628f510292017421d8f5901923b020a4c005010a03147a8813f0066041c760822108763d6209fc005010a247c7ad410d8236382205dc645027d0216062810d017602140c280e993ca0af205dc08d008a02ec44984ab01d102ee042808d120e11e405d4085818a0214086c8611d89036e5358165091a0684057810d0371021606d8045011a02141088002810b07440424145808a0a6206dc08d010a00cc32280db0066001408382f50b06069a042c0c5010a247c7b78f7d1eca)))) (q (q (ReplayFast.packedGroup 6 0x9ca016c0431cfa30dc01a8e79008e00b403b80950a0639ec2ff89750a6614ac2638c2d0f820c6a016c0471d0a09c427d80431cfa00b45c68170805b019c024803502d600b44b382390005019e0238e8504e213ec0218e7d006a39e408282328093012473d8035028e39e2024c0471d0a09c427d80351cf2011420e814b1aa1011e01a8e7901f602ea01ac067008e012403b8943006a02ee010803880cf010c73e8e7b104e391a024c6cb012a39e40338047888a18fc0218e7d00662b3472384790aa63964024814f008e02ec4b68e82809301140a88d50808f111401987e70a4618fc56680f30ca2053c2a480470e4a0122033c6cb012a39e40228e7f029a13ec6a880431cfa1d6c01c80e71cb2019c0a8cdd312ce276a0a6c6cb012a39e40228d510d9601dc73f814d0caa01dc0218e7d07b62b043ad8e8500721b0c829414d9cfe010c73e8e8310ca391a04ac077008a35440218e7d0a06053404a814a829b0c846e94095808a354404a805908ca00e204ac077012a3a141ed87dd00ee010c73e85030297054473f41479cfe010c73e83b31c8d03ee0218e7d0b2203ec5008dd281f702544ac8076812b010c4dd8e7c806f223c0024009875200240448dcc801302fc07d806d03fe000401b8e4b14ae123c04a80771ca6002472740fb8002051c07d403785ee0b3416882d3006d051e1fb8039046613ec0c8840881f70fdc01c8089028d021e1fb803880ef0fdc728800507523a02021c043009e39ec74188b51c8d010e08480fb009e010c03b814b010e39e20a5c04f1cf603ec0d28d5081f703ec141803881f7094c73c82851cfe013c73d801f0d8a0fea03bc0fb000a2554027807701f60014743814b01f601dc0278d55000a0f74577889f1d2a3a6421c87e302a211fc27d8dd704e206cc2128e9680ef03ec00283dd113e03ec002895500ee054c745814d086e354a0a9c0fb000a194c32081f680ef03ec00281090d8e054c0b4821300ed054e36380fb0f8204240a682131ab10536002814b806204241ee83ce81f7042409c814b009e03ec73d414b885604e61fb8065007104ae4b18f5a803b389400e8f8a81d30514035c3f700ca00e43aa80d5009a0384052817500d601740958d8a814b03541fb80650eaa01340708f67014a3dac4dc859302720a3c0db8e0c814b01941fb8f67007229b432180e90852075405282bc81d309c427d83f706ae13b402e40d587ee03a40a580d481d30fdc03280391316004c026898301d2095400140e987ee019401c898b0026260c0598a570006023c044813901d2384a0a5c3f700ca02cc0b9830d030625ac0268ec2828b01940a0c3f70189046e0268e9081df013477440e187ee3d740328fb2818f031c4b180c71da204bc769804f1daa22cc13b8de708fe2b445b88ed8818f008476040bb863a06fc2f784b4806f0ce40a04021806e01ec38a80208013066439f85d70c861af43278009141209f4060894b05461cc41b986eb00a501ee0f280690166011401b89e501c210ec32280330176046c03d80c7002e259c449825d1d0903860f280690166011401b89e507b62a7c07087dd028a03bc0a588931cf20b5473f414b91263a02077c045153e03ba0a2c03700d219541ed80e120ea1f741868045153e279401f8983071a03bc0a28f870eb63e120a2c655026503be0f28567130d0386034804503ca02cc01b89e501de042c07081451cf2247c7c5414583ca02cc2818145064238920a2c1e5137602ca070c0e11d01042e504827d07221b8c1c1861c81df2a7c0f289e507b600fc0778f871f160b6c1b2805d14d6024c70c40ef83ca02cc0b989830e0a3e9c0bf8e2081c3247c7d340c79aa2247c6d140a58e820512034c03700d2079405280c71f0219141298f8d006605b402e828f14f2386a063c03700d202943aa80c701c23e345de84fb0a06066a070c0a5003e0382063c47908fe386c50486e10295029605286c306ea30ec322849b03ca22340858437018e017414783570fbe0a34358878f18ea1dcc2c187891fde0004044898705b63882063c3d9011e126473e8d9b038607d2052c0a503ca031c0978ed1034616c427f40c78936282c7c1801f03ca03bc063414b8c123e42085ced714163e5a052c6c303ca05d40a5808f0212053204aca2308d22b4a034c037014a01a47ca82531f1a191456084fb006606ec12e80891c3501a624d80691dba282c1298f9c80d319140f28069111a025402e82531cfa041c29a85991c3a1a9c6cd40a583ca02947ca8f81003e03847c683e700ba164400f89b91582261c0ce84fb05a6102470d40e18d8a261c16982db1f22181c28e864301c21c4437640a58936029476e8f8b14163e741428a231f45029624d81e500d2025402e80ef050a1b14085815308f2065403780930149065613e81b881df3e0c00f82af0da2224c70e8d9b1cfa039613e8122814b387c5118e1880d3126c19e859115820294000808908de14ac4c3840d0b720b6c149403780b2079401e80ef1f2600dc7c4849b1db6209c7cd8069136100de0f2803d003e126c40186d11126388c6d08e83006e03947cd88271db503be0f2803d032a03bc7698afb1f22132c32485251f1a15844ab81cf0d7e3e52077c8b503523b6416d89870002123c0778ed48353132c117856114b906560ca81e5007a06a47c08f8d003e) (q (ReplayFast.packedGroup 6 0x1d40978c6718c63b0c41e8eb300ca164c7748347200212f2030c061009a031c031c24b00e9018612580c5009a008202fc173122d015e0028e1880a70014037403799a2164c46788ad09da154c1e48811093e125c2978708806b00dc06a8034806f00dc029806b007900d601b803480a700dc0a28035800a09b401a807b1c1100d6044803500de000a023c8930059010e0998d44806f1ab40218277006d010e3168647013d00de03983dd006d00f603d83f71ea100d61ec864512c600dc01a804d007a0164034403d809a00f41ec864512c600dc01c815f1ea100f602683d90c8a258c01b803d13e201c201ec04707b219144b18037006a253c021803d1f35010e1ec864512c600dc021804707b219144b18037104e01e416d8017130d011e322896307b200dc007c407001d010e446802c807b2bec76a403587b219144b18037087600d409c8069007100d601a843b07b219144b180370fba01344f8817b1f223d447c7875b1b3100d61ec864512c600dc3ee894f018a01944f8803302f601c401a873b00f21d6c76b4037963e00f201acf97086e366a011c4d70f023872002c023000a00ac06d40238a6a00161478023013a00142e68194800b008c04e803500860d441a587d5000a0684015810704fa0e0c07b805301820b8c06885271182062201ac00500461f5401581a1006a027418f81070102149c1748073021500d601187d5013a00140d08107001a01445bb812100be0d4401a80810a4e0b8c02340358c1e17143b44023800a041c01a800d00a22ddc0118155070a048401b805e806b09f401a4043800a12d40df85c503b500d62c088b3006a01f400281a10056041c1c181b90d5a11e402180c1141209ec14683950cde0aec0298983019a0344127832d02b2277c0c48409072618d431880670b0613ec341805700c22ef42b286e710d50186271823c80af03b444283f10201010e30c85cd123500d600281a10056041c03989a5055a09d40118166800b00ac0d08107177e010c28b8511000a032c0578035039209fa01ac02b0342041c5df80430a2e144400280cb015e02b40df81890e4a096c06f400584fa025401c8035000a010c28e85110a2e146c27d802b177e013c0d08107070606e4011807f00c2038c03184790faa015c2cf8605096a062409d836f035e13e417586330c5e0cbc0608683051a025c1028bbd044e3eb41898e8a812f00b404680c2812b00d40d0802b04ea0184423403784de052201ac27d02ad00161ee8107000a00dc01a8289077a241203fc38309aa06e2021c02b116601fc02181a1013a035c13e80228103186430885a50ed1017e0d0802b020e12d40df85ef0b4a18642e285c7013a02bc02f891a80ff102404e832d07ba29ac07c809720de0dbc0874023820e0e0c02f80228087025c08381a108120ee41b7804280fb0684083839d060a0c9c19187d480f33594442817a80e301fc7c880451b3e00847ab807900fe3e440278f9900423d5c0228d9f00e200b4250807c80ff01fc7c3840700e200b403480811ead01fe2038071005a12845118f9f118a01a46cf8aff1ead01f6038802d011a11dc4678a7f1e3e3e9c1ab87df0bb20a340518e2080f3006400a8f8709ae3882038c0711f0e01e4101407180e201a44b18f5680f322cc0108f5680e300fc0108f571db201c44598e2080e3013c7cc83db00e23e942018593083e3c7a038c089009e3e6432a80d30b22112c7d34051801a310a011c023001a0042021c18d14c6061a006c631127600341ee804307b60126010800e808f014c07e826f0705003e0628f50801b008c024805100e20f74006863707b618d400787270be603c4081815b03ba088c252400f80460124006800f06460c9c192807f09a601440248047004601c40068327064a01fc03c80ff05da0f641ed86310c6a117c33f8209051a0b1a038c00d07b20f6c19983350e8e1d143b6404787ba18dc1ed863500e2011c39385f30aaa23fc153407186660cd4064405186d20f6431a80711d9a026c03280bb0b6203d404a805080e30f74021830b07b61564024807100fa3db417b900f00ca21d47e780cf049a0554064407d8a720bdc43a407187ba0f641ed8fcb1f723dcc17b88d500fa0234750404980e20394024409584fa0e0a024c3dd009202d4021830b07b6156401c809510ea0f6c06781e901ba039c29b8003011a392a073c3dd02de393206ec1e907ba0f6c2a0853b11263a4a067c3dd07b202ec0678ea106923ee2067c3d907b614e47d883491d3102ee1ee83db1dde394c78283bf1ded02561ee83db05f20bdc1068eef1ca60efc782407187ba012405a804306160f6431a8051022a025401c808f00e221dc17c82f7041a0f9c7734095801a03d404a871a816b04e405a80bb012a1d0a05dc0b502720ee406e40b5827202d41aa8126816b04e40f5812280cf0f7431b86350b4a187c2f4872a809303041ee80430046025409c80490242019c1c8838280cf0f74007863707b618d415b825b00a60e6c1d083a300cd025601181c104f20604130404984fa09841c5837306de02d4056847900720f7408a863500920142038c3dd07b22354529404987ba003c1ec812d026a01c427d8049177a294a033c0cf0e56063c2ba8cb2809321cc43681e710dd011e19383250191010e3188635023201ca01ac0310c8e) (ReplayFast.packedGroup 6 0x18dc6fa8df10b2200d2014cd4909361f942c883e108dd008e00f800b1126019402c80450caa008c01f89c913ca010a011cd3302fe357a00cc00f002a008c462800d0032002c1fb803900d6295c018803313ca00a2019ce1302fe3df2014c015001601ac01183f70052385c70a811f1bc900a600c80928047003c00a88c5001a0fdc01c803f0062383c044847f004610bc21c8f7111922dea011c01907d9007629c8b1d05ee13ec014400d8016013400e83f7002e003400e84bb07ee00e40138d8b003200142d88f0a803b003400e801500160ea4775401d8066002c011801f003a16444498ac1140226e427d8dd71c6e1af40b18035808e00dc318898710760b4c19c86ef04c609841bf81c08067002c01180650065008e00a800b07ee008c0358f6e80470fdc0bf8e0c803b002c0748023003a255c019c1b71c75008e7ea817f1c71007600580e91de216445008dea801b0fdc7ae800d1e4a001405580931c4d003600a808f1f56002c070859119de33ac1fb8f5d0046121c5608a7f1b4a16e425b8025115a157c2ef908b100e413440a8033067e16c4006801b003a03ac7438161007900ce0bb876319561204050902103e1008e1fb800f1eb90036055800d025100860028210802b008c020817d005a00840208023093a005401a83f71dca1b3464880171be1008600a80350042007c77240238046002c01a803306d2394a019c023002a01dc26580350042013c0198e48809f008c00a807707ba066401a8e4e809300146f4402387ba011c0118021002a00d40078d6e80471dd40204015804201041fb82db0092013c3628055002a017402b8052802b0124005804d0042023c4e9802315c20052029c00b009a00841fb80050422014c0f740578016013401a83dd008e3922029c0210016089401a8184809f008416d804f0092002c02680351dcd013e5d3800a80931fe401040418016013401a802107ee013c020801f000606dc047805d000a37aa020c035027d00f60268ede806b0ea40054015801600840328e31002a36ba010c3f7018a0082019c01f005f10b4005402d809a002a010c00b07ee13741d48040802f001402e4015804e0054013800b07ee00e400f8139000a017400b8c911ca9005e3d7800a802b002c09c8e911dd2001479781b1033d003e2c4800b87ee01d4005844d0029002e005805b07ee0084042400b801e005c016836b001500b62c98fef0015005e005808f06d5003e00b807b12c6003c0054017802e02241fb80530005005e03d8071002e015c4b180350219005e03386ad1376005a00ac00b080e0122005c03d001600fc01680691602018402e803d001600fc016806f1911002e01e801500c201cc02e802f0976002a017c06100e60174034803d006606d200ac03d005e0052039c03d0042099c00a406f80d2164401a801680d30184059803c80c300f44b1806080970b4c025406784fa09dc704405b809e01a2003c00713150156003818a80a3001c21e404b800e0ed2023c00703e900de00388b0805f001c02a4029800e271a013c00700a100760038fe88023001c0084017800e00a47c580371c4a11fc044801d005e3d6c0138017009e3e541ee8473093a016a01bc01d005e3d6c0148f8b002e013c7ca806f005a127451185a91f4500be00380291f16005c0278f951dba29e4712806f005a023424e8201022e3ea2014c007003a005c0278f9507ba0a6c014805a803b019c76e8017009e3e546d188c51f16011c7d180bd0b563ea200bc01d02560074025801714f2389200bc01d1f3a00bc00b401d9f163e7401b8e2501120072025cf9500963e72037c00700a223146d1401d87be0074001406d8272046a035c1450149018e05b803880c3079400a405b9fd200b200bc017000a3c8a00bc007002e00cc01680611b46016c0314061805a022c0278f9d006600ec08e405b8456287c132805b1c4a0594246842f00c1016e115804f1f3a016c2178645070e1002017c007005e262c7ca804b9dba19140258da300521cea025c04b00c7011c7d14017802e249a023c04700c63e74791863f006605b2031c04f1f2a011c0a18f22808f011c0314067800a019a023c81d008e019e71281250125018e7ca80051c4a02246168479026e276c6d1404780c6011c7c54063800e01b46d180630c9a18fc3248f5b1f461d6c0384063800a3c8c0278f9d005e05b2023c04f1f3a00de00283e71e4500c60038982802b001c043898b0062002c0438007131600946c3802b1c1200fc23f80150ca204ca00ac7e31ea9002e7688045001600fc01680151e2e00dc0538c90806f024401f80151e2e013c7c18037005900560238005014d002e00383db00f6401c7a74007800e005405f800b00c6019c03d87771e9d019e003877703260056084801500170ea40054015802a019c034c3f70091008e00d8780802b019c0418173017201a404288191f06008c035806f1c3a00546cd87bf022202a409e406f82e602e403480671f06135c042406b832e366c00a84d71c3901a61fb804d1ebd019e125807280c304c4058405f87ee0172005c3f700ce01840058069011e017c7618edf016601642c9865501a5017e03380bf00bd01a6033806902e60572034c0611069019e030806700d2023c41a406980ce023c04c40678006019c05f801f0eb9019e0308003020e))) (q (q (ReplayFast.packedGroup 4 0xc0f78225003100161fb800f001a00b402f8011000e00144498076800f008c007800d0caa0014005802900ca0024016803f000e3f142c880d3011200c47164007801e00340038013008a00b4005802900120b6c4bc81ef05ee08946b3400f805a017c014800b104e01940048ee9067a022402440058016008c015800d001e193c39f863d000a0bdc29c8964800b00b402f8005001600ac006802900ca002407781a71bd1003e015800d001e017c0148009005a009400e80051dc616ec017400f8052003c0148009005a0fdc6d48d79004200ba015c9e5004500a6005804d07ee008c0048f09002a002c1fb80091ebe00e40028141001a00fc32a825500d6034c2c88f648047002c0268023002a002c1fb80091ebe3d8c0358f650b22090a011c00b06d2002c02680091e5a002c026800501b200240498e2e8033023408980511aa500461ed8013004200ec00840178012270c774400980320fdc0048039018a00341ed8047002a002c1fb8019001200e4062800d000e36340158d3900d605fc6ca4009802e002200ec01d0015005e46a83f7011e005a004c0090046005400583a91ad5008e022800d00160ea400a88031bd9007e022800c8013002c00f806507ee224c011800d07ce000c23682af0466295c02e84fb00520024005806502f6) (ReplayFast.packedGroup 2 0x4c000800b00ca0014001800907ee00340038234801b007c00d800b00ca0014004800d1c62009c00b806c801b004c00080050006001e2ca834709c60b3c02584e4800b002c0268015001200140054003802a002c0168009000600161d48ee08007001c007800d001600a4004802d07ee017c008800505b6)) (q (ReplayFast.packedGroup 1 0xfdc0008cb9196a0014031800300d6023c2c9855308ee22b42768f65096e16e42ef855f068e1834168876502f206f417b81c48003000c2d8800b009a) (ReplayFast.packedGroup 0 0x16013400a80090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42009 : (runProg 6 (evenMask 217) (s42009,get4 s42009 0) p42009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h25 h37 h50 h51 h55 h57 h69 h74 h75 h85 h89 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u37 Z2693 37) 49) 55)
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have good : Claims4 f s42009 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z941,Z5312,Z941,Z941⟩,⟨Z1761,Z6042,Z1761,Z1761⟩,⟨(R u48 Z2461 48),Z6940,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z192,Z4632,Z192,Z192⟩,⟨(R u118 Z1134 118),Z5531,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z1950 u54 54),(R Z6290 u75 75),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2677,Z7104,Z2677,Z2677⟩⟩,⟨⟨Z403,Z4992,Z403,Z403⟩,⟨Z1395,Z5695,Z1395,Z1395⟩,⟨Z2142,Z6564,Z2142,Z2142⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7395 u75 75),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z654,Z5167,Z654,Z654⟩,⟨(R u32 Z1573 32),Z5831,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2287 112),Z6790,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3180 u54 54),Z7588,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3724,(R Z61 u10 10),(R Z61 u10 10)⟩,⟨(R Z988 u81 81),Z5360,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1810,Z6090,Z1810,Z1810⟩,⟨(R u112 Z2481 112),Z6968,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z267,Z4778,Z267,Z267⟩,⟨Z1191,Z5574,Z1191,Z1191⟩,⟨(R u55 (R u37 Z1993 37) 55),Z6337,(R u55 (R u37 Z1993 37) 55),(R u55 (R u37 Z1993 37) 55)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7156,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R u74 Z500 74),Z5055,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1432 32),Z5718,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2178 74),Z6650,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3046,Z7421,Z3046,Z3046⟩⟩,⟨⟨(R u74 Z702 74),Z5197,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1606 96),Z5862,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2337,Z6816,Z2337,Z2337⟩,⟨(R Z3262 u119 119),Z7621,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,Z5396,Z1025,Z1025⟩,⟨Z1845,Z6131,Z1845,Z1845⟩,⟨(R u113 Z2552 113),Z7036,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z320,Z4867,Z320,Z320⟩,⟨(R u96 Z1241 96),Z5614,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),Z6376,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2927 113),(R Z7307 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5071,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u25 Z1478 25),Z5749,(R u25 Z1478 25),(R u25 Z1478 25)⟩,⟨Z2209,Z6724,Z2209,Z2209⟩,⟨Z3082,Z7473,Z3082,Z3082⟩⟩,⟨⟨Z747,Z5252,Z747,Z747⟩,⟨(R u96 Z1647 96),Z5942,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2363 48),Z6868,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3392,Z7758,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z173,Z4124,Z173,Z173⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5499,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1866,(R Z6244 u75 75),Z1866,Z1866⟩,⟨Z2646,Z7076,Z2646,Z2646⟩⟩,⟨⟨(R Z352 u69 69),Z4921,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1348,Z5661,Z1348,Z1348⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6438,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2985,(R Z7355 u75 75),Z2985,Z2985⟩⟩,⟨⟨Z620,Z5133,Z620,Z620⟩,⟨(R u32 Z1523 32),Z5786,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2248 48),(R Z6764 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7525,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5278,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1723,Z5996,Z1723,Z1723⟩,⟨(R u48 Z2407 48),Z6900,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3460,Z7841,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5330,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6050,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2468 48),Z6946,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4734,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u118 Z1140 118),Z5548,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1967 118),Z6296,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2771 118),Z7130,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5007,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5700,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R Z2158 u10 10),Z6578,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3029,Z7401,Z3029,Z3029⟩⟩,⟨⟨(R Z666 u69 69),Z5178,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1578 32),Z5836,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2305,Z6796,Z2305,Z2305⟩,⟨(R u118 Z3189 118),Z7595,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z999,Z5369,Z999,Z999⟩,⟨Z1814,Z6100,Z1814,Z1814⟩,⟨(R u112 Z2485 112),Z6994,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z289,Z4812,Z289,Z289⟩,⟨(R u32 Z1210 32),Z5579,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2021,Z6342,Z2021,Z2021⟩,⟨(R u55 Z2807 55),Z7162,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R u74 Z504 74),Z5059,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1446 96),Z5730,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2189,Z6672,Z2189,Z2189⟩,⟨Z3050,Z7447,Z3050,Z3050⟩⟩,⟨⟨(R u74 Z714 74),Z5203,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1628 32),Z5866,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2344,Z6842,Z2344,Z2344⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7632,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z153,Z3863,Z153,Z153⟩,⟨Z1030,Z5410,Z1030,Z1030⟩,⟨Z1850,Z6142,Z1850,Z1850⟩,⟨(R u113 Z2556 113),(R Z7058 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u135 135),Z4880,(R (R Z326 u3 3) u135 135),(R (R Z326 u3 3) u135 135)⟩,⟨(R u25 Z1255 25),Z5629,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u112 Z2058 112),Z6394,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2942 u89 89),(R Z7314 u75 75),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z565,Z5083,Z565,Z565⟩,⟨(R Z1490 u21 21),Z5760,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2223,Z6730,Z2223,Z2223⟩,⟨Z3092,Z7486,Z3092,Z3092⟩⟩,⟨⟨Z765,Z5259,Z765,Z765⟩,⟨(R u96 Z1651 96),Z5956,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2377 112),Z6881,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3397,Z7779,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z177,Z4236,Z177,Z177⟩,⟨(R (R Z1119 u21 21) u54 54),Z5506,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u37 Z1875 37),(R Z6256 u75 75),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7082,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z366,Z4927,Z366,Z366⟩,⟨(R u74 Z1353 74),Z5669,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2112,Z6448,Z2112,Z2112⟩,⟨Z2994,(R Z7361 u75 75),Z2994,Z2994⟩⟩,⟨⟨Z628,Z5140,Z628,Z628⟩,⟨(R u32 Z1533 32),Z5797,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2255 48),(R Z6770 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3138,Z7533,Z3138,Z3138⟩⟩,⟨⟨Z897,Z5288,Z897,Z897⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6008,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2428 112),(R Z6922 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3656,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z971,Z5339,Z971,Z971⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6066,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2473 112),Z6953,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z247,Z4756,Z247,Z247⟩,⟨(R u55 Z1167 55),Z5561,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z1972 u101 101),Z6312,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u118 Z2777 118),Z7136,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u74 Z489 74),Z5030,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u32 Z1418 32),Z5704,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2166 74),Z6594,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3033,Z7408,Z3033,Z3033⟩⟩,⟨⟨Z671,Z5185,Z671,Z671⟩,⟨(R u32 Z1582 32),Z5849,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u37 Z2312 37),Z6803,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨(R u55 Z3222 55),Z7602,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3826,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1015,Z5374,Z1015,Z1015⟩,⟨Z1820,Z6112,Z1820,Z1820⟩,⟨(R u113 Z2509 113),Z7000,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z296 u69 69),Z4839,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1218 32),Z5583,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2027 u101 101) u119 119),Z6350,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R Z7294 u75 75),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨(R u74 Z508 74),Z5063,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u96 Z1456 96),Z5741,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2197,Z6712,Z2197,Z2197⟩,⟨Z3055,Z7454,Z3055,Z3055⟩⟩,⟨⟨Z735,Z5225,Z735,Z735⟩,⟨(R u32 Z1634 32),Z5870,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2349 48),Z6849,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7739,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z158,Z3875,Z158,Z158⟩,⟨Z1037,Z5415,Z1037,Z1037⟩,⟨Z1856,Z6162,Z1856,Z1856⟩,⟨(R u113 Z2604 113),(R Z7065 u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z334,Z4902,Z334,Z334⟩,⟨(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153),Z5647,(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨(R u112 Z2067 112),Z6411,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2962,(R Z7322 u75 75),Z2962,Z2962⟩⟩,⟨⟨Z590,Z5100,Z590,Z590⟩,⟨(R u85 Z1506 85),Z5773,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2232,Z6735,Z2232,Z2232⟩,⟨Z3103,Z7492,Z3103,Z3103⟩⟩,⟨⟨(R Z775 u75 75),Z5264,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1655 96),Z5970,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2387 112),Z6887,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3434,Z7794,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z184,Z4440,Z184,Z184⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5520,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R (R u37 (R Z1893 u33 33) 37) u165 165),(R Z6268 u75 75),(R (R u37 (R Z1893 u33 33) 37) u165 165),(R (R u37 (R Z1893 u33 33) 37) u165 165)⟩,⟨Z2664,Z7089,Z2664,Z2664⟩⟩,⟨⟨Z378,Z4940,Z378,Z378⟩,⟨(R u25 Z1364 25),Z5682,(R u25 Z1364 25),(R u25 Z1364 25)⟩,⟨Z2130,Z6536,Z2130,Z2130⟩,⟨Z2998,(R Z7369 u75 75),Z2998,Z2998⟩⟩,⟨⟨Z638,Z5145,Z638,Z638⟩,⟨(R u96 Z1547 96),Z5815,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2269 112),(R Z6777 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3152 u117 117),Z7546,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R (R Z908 u17 17) u50 50) u146 146),Z5298,(R (R (R Z908 u17 17) u50 50) u146 146),(R (R (R Z908 u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1737 u33 33) u50 50) u162 162),Z6024,(R (R (R Z1737 u33 33) u50 50) u162 162),(R (R (R Z1737 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2432 112),(R Z6929 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3675,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z981,Z5353,Z981,Z981⟩,⟨Z1799,Z6077,Z1799,Z1799⟩,⟨(R u112 Z2477 112),Z6961,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z261,Z4772,Z261,Z261⟩,⟨Z1180,Z5565,Z1180,Z1180⟩,⟨(R u37 Z1988 37),Z6325,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z7143,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R u74 Z496 74),Z5047,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u32 Z1425 32),Z5713,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2170,Z6632,Z2170,Z2170⟩,⟨Z3042,Z7414,Z3042,Z3042⟩⟩,⟨⟨(R Z693 u10 10),Z5190,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1602 96),Z5856,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2327,Z6809,Z2327,Z2327⟩,⟨Z3250,Z7615,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1021,Z5381,Z1021,Z1021⟩,⟨Z1834,Z6118,Z1834,Z1834⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z7007,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨Z308,Z4857,Z308,Z308⟩,⟨(R u96 Z1232 96),Z5594,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2038 48),Z6363,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2879 118),(R Z7301 u75 75),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z518,Z5067,Z518,Z518⟩,⟨Z1466,Z5745,Z1466,Z1466⟩,⟨Z2204,Z6717,Z2204,Z2204⟩,⟨Z3075,Z7460,Z3075,Z3075⟩⟩,⟨⟨Z739,Z5242,Z739,Z739⟩,⟨(R u96 Z1643 96),(R Z5891 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2359 48),Z6855,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3333,Z7752,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u132 132),Z3879,(R (R Z162 u3 3) u132 132),(R (R Z162 u3 3) u132 132)⟩,⟨Z1041,Z5459,Z1041,Z1041⟩,⟨Z1860,(R Z6236 u75 75),Z1860,Z1860⟩,⟨(R u113 Z2617 113),Z7069,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z347 u69 69),Z4910,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u25 Z1314 25),Z5651,(R u25 Z1314 25),(R u25 Z1314 25)⟩,⟨(R u112 Z2074 112),Z6422,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7329 u75 75),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u74 Z607 74),Z5116,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R Z1515 u89 89),Z5781,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R Z2239 u75 75),Z6742,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3109,Z7499,Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5269,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5980,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2403 48),Z6894,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3452,Z7822,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z188,Z4512,Z188,Z188⟩,⟨(R u85 Z1129 85),Z5526,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1924,(R Z6283 u75 75),Z1924,Z1924⟩,⟨Z2673,Z7097,Z2673,Z2673⟩⟩,⟨⟨Z383,Z4947,Z383,Z383⟩,⟨(R u25 Z1375 25),Z5689,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2135,Z6547,Z2135,Z2135⟩,⟨Z3009,(R Z7382 u75 75),Z3009,Z3009⟩⟩,⟨⟨(R (R Z644 u9 9) u141 141),Z5156,(R (R Z644 u9 9) u141 141),(R (R Z644 u9 9) u141 141)⟩,⟨(R u96 Z1557 96),Z5825,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2279 112),Z6783,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3157 u117 117),Z7555,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z932 u81 81),Z5306,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1753,Z6031,Z1753,Z1753⟩,⟨(R u112 Z2436 112),Z6933,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),Z3616,(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129)⟩,⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5317,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1762,Z6044,Z1762,Z1762⟩,⟨(R u48 Z2462 48),Z6943,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z193,Z4720,Z193,Z193⟩,⟨(R u118 Z1137 118),Z5537,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1962 118),(R Z6292 u75 75),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2678,Z7105,Z2678,Z2678⟩⟩,⟨⟨Z404,Z4994,Z404,Z404⟩,⟨Z1404,Z5696,Z1404,Z1404⟩,⟨Z2144,Z6566,Z2144,Z2144⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7396 u75 75),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z656,Z5171,Z656,Z656⟩,⟨(R u32 Z1574 32),Z5832,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2295,Z6791,Z2295,Z2295⟩,⟨Z3181,Z7590,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,Z5362,Z989,Z989⟩,⟨Z1811,Z6092,Z1811,Z1811⟩,⟨(R u112 Z2482 112),Z6969,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z269 u134 134),Z4779,(R Z269 u134 134),(R Z269 u134 134)⟩,⟨(R Z1199 u119 119),Z5576,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u55 Z1996 55),Z6338,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 Z2795 55),Z7157,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R u74 Z501 74),Z5056,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1440 96),Z5720,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2180 74),Z6652,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3047,Z7422,Z3047,Z3047⟩⟩,⟨⟨(R u74 Z703 74),Z5198,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1607 96),Z5863,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2340,Z6817,Z2340,Z2340⟩,⟨Z3264,Z7622,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3860,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1027,Z5404,Z1027,Z1027⟩,⟨Z1846,Z6132,Z1846,Z1846⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7053 u75 75),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R (R Z321 u3 3) u135 135),Z4869,(R (R Z321 u3 3) u135 135),(R (R Z321 u3 3) u135 135)⟩,⟨(R u96 Z1244 96),Z5615,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2047 48),Z6378,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2930 113),(R Z7310 u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z535 u9 9) u139 139),Z5072,(R (R Z535 u9 9) u139 139),(R (R Z535 u9 9) u139 139)⟩,⟨(R u25 Z1479 25),Z5750,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨Z2214,Z6725,Z2214,Z2214⟩,⟨Z3086,Z7476,Z3086,Z3086⟩⟩,⟨⟨Z748,Z5253,Z748,Z748⟩,⟨(R u96 Z1648 96),Z5943,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2364 48),Z6871,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3393,Z7766,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z174,Z4148,Z174,Z174⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5500,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1869,(R Z6253 u75 75),Z1869,Z1869⟩,⟨Z2647,Z7079,Z2647,Z2647⟩⟩,⟨⟨Z353,Z4924,Z353,Z353⟩,⟨(R u74 Z1349 74),Z5662,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6440,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2988,(R Z7356 u75 75),Z2988,Z2988⟩⟩,⟨⟨Z621,Z5137,Z621,Z621⟩,⟨(R u32 Z1530 32),Z5787,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2249 48),(R Z6765 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7529,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5280,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1725,Z6002,Z1725,Z1725⟩,⟨(R u48 Z2408 48),(R Z6917 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z967,Z5332,Z967,Z967⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z6052,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u48 Z2469 48),Z6949,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u1 Z205 1),Z4739,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u118 Z1141 118),Z5549,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1968,Z6298,Z1968,Z1968⟩,⟨(R u118 Z2774 118),Z7131,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u65 Z450 65),Z5015,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5701,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R Z2159 u10 10),Z6580,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3030,Z7402,Z3030,Z3030⟩⟩,⟨⟨(R Z668 u69 69),Z5182,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1579 32),Z5837,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u37 Z2306 37),Z6797,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3191,Z7596,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3762,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1005,Z5370,Z1005,Z1005⟩,⟨Z1815,(R Z6106 u75 75),Z1815,Z1815⟩,⟨(R u112 Z2487 112),Z6995,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z293,Z4818,Z293,Z293⟩,⟨(R u32 Z1212 32),Z5580,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2024 u101 101) u119 119),Z6344,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),Z7170,(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨(R u74 Z505 74),Z5060,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1450 96),Z5731,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2191,Z6704,Z2191,Z2191⟩,⟨Z3051,Z7450,Z3051,Z3051⟩⟩,⟨⟨(R u74 Z715 74),Z5211,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1629 32),Z5867,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2345 u101 101),Z6845,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7734,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z154,Z3864,Z154,Z154⟩,⟨Z1031,Z5411,Z1031,Z1031⟩,⟨Z1852,Z6144,Z1852,Z1852⟩,⟨(R u113 Z2557 113),(R Z7059 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z331,Z4882,Z331,Z331⟩,⟨(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u153 153),Z5631,(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u153 153),(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u153 153)⟩,⟨(R u112 Z2061 112),Z6396,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2946,(R Z7317 u75 75),Z2946,Z2946⟩⟩,⟨⟨(R Z586 u10 10),Z5086,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u85 Z1500 85),Z5764,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2226,(R Z6732 u75 75),Z2226,Z2226⟩,⟨Z3094,Z7487,Z3094,Z3094⟩⟩,⟨⟨(R Z772 u75 75),Z5260,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1652 96),Z5960,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2378 112),Z6883,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3399,Z7780,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z179,Z4268,Z179,Z179⟩,⟨(R (R Z1120 u21 21) u54 54),Z5507,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨(R u37 Z1880 37),(R Z6258 u75 75),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7085,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z374,Z4929,Z374,Z374⟩,⟨(R Z1355 u89 89),Z5671,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2115,Z6533,Z2115,Z2115⟩,⟨Z2995,(R Z7363 u75 75),Z2995,Z2995⟩⟩,⟨⟨Z632,Z5141,Z632,Z632⟩,⟨(R u32 Z1534 32),Z5799,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2259 48),(R Z6772 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3141,Z7536,Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5289,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R (R Z1734 u33 33) u162 162),Z6018,(R (R Z1734 u33 33) u162 162),(R (R Z1734 u33 33) u162 162)⟩,⟨(R u112 Z2429 112),(R Z6923 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3514⟩⟩⟩,⟨⟨⟨⟨Z35,Z3658,Z35,Z35⟩,⟨Z972,Z5347,Z972,Z972⟩,⟨Z1796,Z6068,Z1796,Z1796⟩,⟨(R u112 Z2474 112),Z6956,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z249,Z4757,Z249,Z249⟩,⟨(R Z1169 u21 21),Z5562,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1977,Z6314,Z1977,Z1977⟩,⟨(R u118 Z2778 118),Z7138,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u74 Z491 74),Z5035,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u32 Z1419 32),Z5706,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2167,Z6596,Z2167,Z2167⟩,⟨Z3034,Z7409,Z3034,Z3034⟩⟩,⟨⟨Z679,Z5186,Z679,Z679⟩,⟨(R u96 Z1599 96),Z5851,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u37 Z2313 37),Z6804,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨(R u55 Z3228 55),Z7603,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3827,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1017,Z5376,Z1017,Z1017⟩,⟨Z1821,Z6114,Z1821,Z1821⟩,⟨(R u113 Z2512 113),Z7002,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z297 u69 69),Z4843,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1219 32),Z5584,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2028 u119 119),Z6352,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2840,(R Z7297 u75 75),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z509 74),Z5064,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u96 Z1457 96),Z5742,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2200,Z6713,Z2200,Z2200⟩,⟨Z3056,Z7455,Z3056,Z3056⟩⟩,⟨⟨Z736,Z5227,Z736,Z736⟩,⟨(R u32 Z1636 32),Z5871,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2350 48),Z6850,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7740,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z159,Z3876,Z159,Z159⟩,⟨Z1038,Z5416,Z1038,Z1038⟩,⟨Z1857,Z6164,Z1857,Z1857⟩,⟨(R u113 Z2605 113),(R Z7066 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z336,Z4903,Z336,Z336⟩,⟨Z1307,Z5648,Z1307,Z1307⟩,⟨(R u112 Z2070 112),Z6412,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2965,(R Z7323 u75 75),Z2965,Z2965⟩⟩,⟨⟨(R Z591 u10 10),Z5101,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u85 Z1507 85),Z5775,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2236,Z6738,Z2236,Z2236⟩,⟨Z3104,Z7494,Z3104,Z3104⟩⟩,⟨⟨Z777,Z5265,Z777,Z777⟩,⟨(R u96 Z1656 96),Z5974,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2388 112),Z6888,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3436,Z7795,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z185,Z4452,Z185,Z185⟩,⟨(R u85 Z1126 85),Z5522,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R (R u37 (R Z1894 u33 33) 37) u53 53) u165 165),(R Z6270 u75 75),(R (R (R u37 (R Z1894 u33 33) 37) u53 53) u165 165),(R (R (R u37 (R Z1894 u33 33) 37) u53 53) u165 165)⟩,⟨Z2670,Z7092,Z2670,Z2670⟩⟩,⟨⟨Z379,Z4942,Z379,Z379⟩,⟨(R u25 Z1371 25),Z5683,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2131,Z6542,Z2131,Z2131⟩,⟨Z2999,(R Z7377 u75 75),Z2999,Z2999⟩⟩,⟨⟨(R (R Z639 u9 9) u141 141),Z5146,(R (R Z639 u9 9) u141 141),(R (R Z639 u9 9) u141 141)⟩,⟨(R u96 Z1548 96),Z5816,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2273 112),(R Z6778 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3153 u117 117),Z7550,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z920,Z5303,Z920,Z920⟩,⟨Z1749,Z6026,Z1749,Z1749⟩,⟨(R u112 Z2433 112),(R Z6930 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z983 u81 81),Z5355,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1800,Z6078,Z1800,Z1800⟩,⟨(R u112 Z2478 112),Z6962,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z262,Z4773,Z262,Z262⟩,⟨(R u85 Z1185 85),Z5569,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u55 (R u37 Z1989 37) 55),Z6326,(R u55 (R u37 Z1989 37) 55),(R u55 (R u37 Z1989 37) 55)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7144,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R u74 Z497 74),Z5048,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1426 32),Z5714,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2171 74),Z6644,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3043,Z7416,Z3043,Z3043⟩⟩,⟨⟨(R Z694 u10 10),Z5191,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1603 96),Z5857,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2328,Z6811,Z2328,Z2328⟩,⟨Z3253,Z7616,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1022,Z5391,Z1022,Z1022⟩,⟨Z1839,Z6120,Z1839,Z1839⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7008,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z309,Z4858,Z309,Z309⟩,⟨(R u96 Z1235 96),Z5597,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2039 48),Z6364,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2891 u119 119),(R Z7304 u75 75),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z519,Z5068,Z519,Z519⟩,⟨(R u25 Z1472 25),Z5746,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨Z2205,Z6718,Z2205,Z2205⟩,⟨Z3077,Z7468,Z3077,Z3077⟩⟩,⟨⟨Z740,Z5247,Z740,Z740⟩,⟨(R u96 Z1644 96),Z5895,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2360 48),Z6863,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3335,Z7753,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u132 132),Z3880,(R (R Z164 u3 3) u132 132),(R (R Z164 u3 3) u132 132)⟩,⟨(R u85 Z1070 85),Z5467,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1863,(R Z6238 u75 75),Z1863,Z1863⟩,⟨(R Z2626 u119 119),Z7072,(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨(R Z348 u69 69),Z4913,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u25 Z1316 25),Z5652,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u112 Z2076 112),Z6424,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7330 u75 75),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z611,Z5122,Z611,Z611⟩,⟨(R u32 Z1520 32),Z5782,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2240 u75 75),Z6745,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3115,Z7500,Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5271,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5990,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2404 48),Z6895,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3454,Z7830,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z189,Z4536,Z189,Z189⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5528,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u37 Z1925 37),(R Z6284 u75 75),(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z2674,Z7098,Z2674,Z2674⟩⟩,⟨⟨Z385,Z4950,Z385,Z385⟩,⟨(R u25 Z1376 25),Z5692,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2136,Z6548,Z2136,Z2136⟩,⟨Z3018,(R Z7385 u75 75),Z3018,Z3018⟩⟩,⟨⟨Z647,Z5158,Z647,Z647⟩,⟨(R u96 Z1558 96),Z5826,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2280 112),Z6784,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3158,Z7556,Z3158,Z3158⟩⟩,⟨⟨(R Z933 u81 81),Z5309,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1756,Z6032,Z1756,Z1756⟩,⟨(R u112 Z2437 112),Z6936,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5322,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1763,Z6046,Z1763,Z1763⟩,⟨(R u48 Z2465 48),Z6944,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u1 Z195 1),Z4728,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1138,Z5543,Z1138,Z1138⟩,⟨Z1963,Z6293,Z1963,Z1963⟩,⟨Z2679,Z7106,Z2679,Z2679⟩⟩,⟨⟨Z405,Z4996,Z405,Z405⟩,⟨(R (R Z1407 u75 75) u89 89),Z5697,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2150,Z6568,Z2150,Z2150⟩,⟨Z3026,(R Z7397 u75 75),Z3026,Z3026⟩⟩,⟨⟨Z660,Z5173,Z660,Z660⟩,⟨(R u32 Z1575 32),Z5833,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u37 Z2300 37),Z6792,(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨(R Z3182 u54 54),Z7591,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3759,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z992,Z5363,Z992,Z992⟩,⟨Z1812,Z6094,Z1812,Z1812⟩,⟨(R u112 Z2483 112),Z6970,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z287,Z4787,Z287,Z287⟩,⟨(R u32 Z1203 32),Z5577,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u55 Z1997 55),Z6339,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u55 Z2796 55),Z7160,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R u74 Z502 74),Z5057,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1444 96),Z5726,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2182 74),Z6664,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3048,Z7444,Z3048,Z3048⟩⟩,⟨⟨(R u74 Z704 74),Z5200,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1608 96),Z5864,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2342 u101 101),Z6839,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7630,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨Z1028,Z5405,Z1028,Z1028⟩,⟨Z1847,Z6134,Z1847,Z1847⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7054 u75 75),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R (R Z322 u3 3) u135 135),Z4878,(R (R Z322 u3 3) u135 135),(R (R Z322 u3 3) u135 135)⟩,⟨(R u96 Z1245 96),Z5616,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2048 48),Z6380,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2933 113),(R Z7311 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5077,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1482,Z5751,Z1482,Z1482⟩,⟨Z2217,Z6728,Z2217,Z2217⟩,⟨Z3087,Z7477,Z3087,Z3087⟩⟩,⟨⟨Z749,Z5257,Z749,Z749⟩,⟨(R u96 Z1649 96),Z5951,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2375 112),Z6872,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3394,Z7767,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z175,Z4172,Z175,Z175⟩,⟨Z1095,Z5504,Z1095,Z1095⟩,⟨Z1870,(R Z6254 u75 75),Z1870,Z1870⟩,⟨Z2648,Z7080,Z2648,Z2648⟩⟩,⟨⟨Z354,Z4925,Z354,Z354⟩,⟨(R u74 Z1350 74),Z5666,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6442,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2991,(R Z7359 u75 75),Z2991,Z2991⟩⟩,⟨⟨Z622,Z5138,Z622,Z622⟩,⟨(R u32 Z1531 32),Z5788,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2253 48),(R Z6766 u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7530,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z883,Z5286,Z883,Z883⟩,⟨Z1727,Z6004,Z1727,Z1727⟩,⟨(R u48 Z2410 48),(R Z6918 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3653,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z968,Z5336,Z968,Z968⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6062,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2471 48),Z6950,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4745,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1148,Z5550,Z1148,Z1148⟩,⟨(R u118 Z1969 118),Z6300,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2775 118),Z7134,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u74 Z486 74),Z5020,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1411 u75 75),Z5702,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2162 u10 10),Z6590,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3031,Z7404,Z3031,Z3031⟩⟩,⟨⟨(R Z669 u69 69),Z5183,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1580 32),Z5842,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u37 Z2310 37),Z6799,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3207,Z7598,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1010,Z5371,Z1010,Z1010⟩,⟨Z1817,(R Z6108 u75 75),Z1817,Z1817⟩,⟨(R u113 Z2506 113),Z6998,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z294 u69 69),Z4821,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1215 32),Z5581,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2025 u101 101),Z6346,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),Z7171,(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨(R u74 Z506 74),Z5061,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u96 Z1451 96),Z5733,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2192,Z6708,Z2192,Z2192⟩,⟨Z3052,Z7451,Z3052,Z3052⟩⟩,⟨⟨Z721,Z5217,Z721,Z721⟩,⟨(R u32 Z1632 32),Z5868,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2346 u101 101),Z6846,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7735,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z155,Z3873,Z155,Z155⟩,⟨Z1035,Z5413,Z1035,Z1035⟩,⟨Z1853,Z6148,Z1853,Z1853⟩,⟨(R u113 Z2558 113),(R Z7061 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z332,Z4888,Z332,Z332⟩,⟨(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153),Z5637,(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨(R u112 Z2064 112),Z6400,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2958,(R Z7318 u75 75),Z2958,Z2958⟩⟩,⟨⟨(R Z587 u10 10),Z5091,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u85 Z1501 85),Z5765,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2227,Z6733,Z2227,Z2227⟩,⟨Z3099,Z7488,Z3099,Z3099⟩⟩,⟨⟨(R Z773 u75 75),Z5262,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1653 96),(R Z5966 u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2385 112),(R Z6885 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3432,Z7781,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z180,Z4296,Z180,Z180⟩,⟨(R u85 Z1122 85),Z5508,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1886 37),(R Z6260 u75 75),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2659,Z7086,Z2659,Z2659⟩⟩,⟨⟨Z375,Z4931,Z375,Z375⟩,⟨Z1360,Z5679,Z1360,Z1360⟩,⟨Z2121,Z6534,Z2121,Z2121⟩,⟨Z2996,(R Z7367 u75 75),Z2996,Z2996⟩⟩,⟨⟨Z633,Z5143,Z633,Z633⟩,⟨(R u32 Z1535 32),Z5801,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),(R Z6773 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3147,Z7537,Z3147,Z3147⟩⟩,⟨⟨(R (R (R Z906 u17 17) u50 50) u146 146),Z5291,(R (R (R Z906 u17 17) u50 50) u146 146),(R (R (R Z906 u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1735 u33 33) u50 50) u162 162),Z6020,(R (R (R Z1735 u33 33) u50 50) u162 162),(R (R (R Z1735 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2430 112),(R Z6925 u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3672,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z979,Z5349,Z979,Z979⟩,⟨Z1797,Z6074,Z1797,Z1797⟩,⟨(R u112 Z2475 112),Z6957,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z258,Z4763,Z258,Z258⟩,⟨(R u85 Z1175 85),Z5563,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1978 37),Z6322,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R u118 Z2779 118),Z7139,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u74 Z492 74),Z5041,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u32 Z1420 32),Z5707,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2168,Z6598,Z2168,Z2168⟩,⟨Z3035,Z7410,Z3035,Z3035⟩⟩,⟨⟨Z680,Z5188,Z680,Z680⟩,⟨(R u96 Z1600 96),Z5852,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2314,Z6805,Z2314,Z2314⟩,⟨Z3234,Z7604,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1018,Z5378,Z1018,Z1018⟩,⟨Z1822,Z6116,Z1822,Z1822⟩,⟨(R u113 Z2513 113),Z7003,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z298 u69 69),Z4848,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1221 32),Z5585,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2029 u101 101) u119 119),Z6361,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨(R u55 Z2847 55),(R Z7298 u75 75),(R u55 Z2847 55),(R u55 Z2847 55)⟩⟩,⟨⟨(R u74 Z510 74),Z5065,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u96 Z1458 96),Z5743,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2202,(R Z6715 u75 75),Z2202,Z2202⟩,⟨Z3061,Z7458,Z3061,Z3061⟩⟩,⟨⟨Z737,Z5230,Z737,Z737⟩,⟨(R u32 Z1638 32),Z5872,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2351 48),Z6853,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3331,Z7748,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z160,Z3877,Z160,Z160⟩,⟨Z1039,Z5417,Z1039,Z1039⟩,⟨Z1858,Z6168,Z1858,Z1858⟩,⟨(R u113 Z2615 113),(R Z7067 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z343,Z4904,Z343,Z343⟩,⟨(R u25 Z1309 25),Z5649,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R u112 Z2071 112),Z6414,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7325 u75 75),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u74 Z605 74),Z5107,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1508,Z5776,Z1508,Z1508⟩,⟨(R Z2237 u75 75),Z6739,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3105,Z7495,Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5266,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1657 96),Z5976,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2389 112),Z6891,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3437,Z7796,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z186,Z4492,Z186,Z186⟩,⟨(R u85 Z1127 85),Z5524,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R (R u37 (R Z1896 u33 33) 37) u53 53) u165 165),(R Z6272 u75 75),(R (R (R u37 (R Z1896 u33 33) 37) u53 53) u165 165),(R (R (R u37 (R Z1896 u33 33) 37) u53 53) u165 165)⟩,⟨Z2671,Z7093,Z2671,Z2671⟩⟩,⟨⟨Z380,Z4944,Z380,Z380⟩,⟨(R u25 Z1373 25),Z5684,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨Z2133,Z6544,Z2133,Z2133⟩,⟨Z3005,(R Z7380 u75 75),Z3005,Z3005⟩⟩,⟨⟨(R (R Z640 u9 9) u141 141),Z5147,(R (R Z640 u9 9) u141 141),(R (R Z640 u9 9) u141 141)⟩,⟨(R u96 Z1549 96),Z5823,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2274 112),Z6779,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3155 u117 117),Z7551,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z921,Z5304,Z921,Z921⟩,⟨Z1750,Z6029,Z1750,Z1750⟩,⟨(R u112 Z2434 112),(R Z6931 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z985 u81 81),Z5357,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1808,Z6079,Z1808,Z1808⟩,⟨(R u112 Z2479 112),Z6964,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z263,Z4774,Z263,Z263⟩,⟨(R u85 Z1186 85),Z5571,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1990 37),Z6327,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7152,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R u74 Z498 74),Z5052,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1430 32),Z5715,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2172 74),Z6646,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3044,Z7417,Z3044,Z3044⟩⟩,⟨⟨Z695,Z5192,Z695,Z695⟩,⟨(R u96 Z1604 96),Z5859,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2333,Z6812,Z2333,Z2333⟩,⟨Z3260,Z7617,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,Z5393,Z1023,Z1023⟩,⟨Z1843,Z6129,Z1843,Z1843⟩,⟨(R u113 Z2550 113),Z7016,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z310,Z4860,Z310,Z310⟩,⟨(R u96 Z1236 96),Z5600,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2041 48),Z6366,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2921 113),(R Z7305 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z522,Z5069,Z522,Z522⟩,⟨(R u25 Z1473 25),Z5747,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨Z2206,Z6721,Z2206,Z2206⟩,⟨Z3078,Z7471,Z3078,Z3078⟩⟩,⟨⟨Z741,Z5248,Z741,Z741⟩,⟨(R u96 Z1645 96),Z5914,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2361 48),Z6866,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3337,Z7756,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u132 132),Z3881,(R (R Z165 u3 3) u132 132),(R (R Z165 u3 3) u132 132)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5470,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1864,(R Z6240 u75 75),Z1864,Z1864⟩,⟨Z2628,Z7073,Z2628,Z2628⟩⟩,⟨⟨(R Z349 u69 69),Z4915,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1333 u10 10),Z5657,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2083,Z6426,Z2083,Z2083⟩,⟨Z2982,(R Z7331 u75 75),Z2982,Z2982⟩⟩,⟨⟨(R Z616 u75 75),Z5127,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1521 32),Z5784,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2241 u75 75),Z6746,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3121,Z7522,Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5272,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5992,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2405 48),Z6898,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3455,Z7831,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z190,Z4588,Z190,Z190⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5529,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u37 Z1929 37),(R Z6286 u75 75),(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨Z2675,Z7100,Z2675,Z2675⟩⟩,⟨⟨Z391,Z4979,Z391,Z391⟩,⟨Z1380,Z5693,Z1380,Z1380⟩,⟨Z2138,Z6560,Z2138,Z2138⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7386 u75 75),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z648,Z5160,Z648,Z648⟩,⟨(R u96 Z1559 96),Z5827,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2281 112),Z6786,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3165,Z7565,Z3165,Z3165⟩⟩,⟨⟨(R Z934 u81 81),Z5310,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1759,(R Z6038 u75 75),Z1759,Z1759⟩,⟨(R u48 Z2456 48),Z6937,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5325,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1765,Z6048,Z1765,Z1765⟩,⟨(R u48 Z2466 48),Z6945,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R u1 Z199 1),Z4732,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u118 Z1139 118),Z5547,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1966 118),Z6294,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2680,Z7128,Z2680,Z2680⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5001,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1408 u89 89),Z5698,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2153,Z6576,Z2153,Z2153⟩,⟨Z3028,Z7398,Z3028,Z3028⟩⟩,⟨⟨(R Z665 u69 69),Z5177,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1576 32),Z5834,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2302,Z6793,Z2302,Z2302⟩,⟨(R Z3184 u54 54),Z7594,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z993,Z5368,Z993,Z993⟩,⟨Z1813,Z6096,Z1813,Z1813⟩,⟨(R u112 Z2484 112),Z6992,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z288,Z4789,Z288,Z288⟩,⟨(R u32 Z1209 32),Z5578,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2010,Z6340,Z2010,Z2010⟩,⟨(R u55 Z2797 55),Z7161,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R u74 Z503 74),Z5058,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1445 96),Z5727,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2183,Z6668,Z2183,Z2183⟩,⟨Z3049,Z7446,Z3049,Z3049⟩⟩,⟨⟨Z706,Z5202,Z706,Z706⟩,⟨(R u32 Z1627 32),Z5865,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2343 u101 101),Z6841,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7631,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z152,Z3862,Z152,Z152⟩,⟨Z1029,Z5409,Z1029,Z1029⟩,⟨Z1848,Z6136,Z1848,Z1848⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7055 u75 75),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R (R Z323 u3 3) u135 135),Z4879,(R (R Z323 u3 3) u135 135),(R (R Z323 u3 3) u135 135)⟩,⟨(R u96 Z1247 96),Z5624,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2050 48),Z6392,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2936 113),(R Z7313 u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5078,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u25 Z1485 25),Z5752,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨Z2218,Z6729,Z2218,Z2218⟩,⟨Z3088,Z7478,Z3088,Z3088⟩⟩,⟨⟨Z764,Z5258,Z764,Z764⟩,⟨(R u96 Z1650 96),Z5954,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2376 112),Z6873,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3395,Z7776,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z176,Z4212,Z176,Z176⟩,⟨(R Z1116 u21 21),Z5505,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u37 Z1873 37),(R Z6255 u75 75),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7081,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z357,Z4926,Z357,Z357⟩,⟨Z1351,Z5668,Z1351,Z1351⟩,⟨Z2110,Z6444,Z2110,Z2110⟩,⟨Z2993,(R Z7360 u75 75),Z2993,Z2993⟩⟩,⟨⟨Z627,Z5139,Z627,Z627⟩,⟨(R u32 Z1532 32),Z5791,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2254 48),(R Z6769 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3132,Z7532,Z3132,Z3132⟩⟩,⟨⟨Z894,Z5287,Z894,Z894⟩,⟨Z1730,Z6006,Z1730,Z1730⟩,⟨(R u48 Z2411 48),(R Z6919 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3654,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,Z5337,Z969,Z969⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6064,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2472 112),Z6952,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4751,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u55 Z1155 55),Z5560,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u118 Z1970 118),Z6310,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2776 118),Z7135,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u74 Z488 74),Z5022,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5703,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2164,Z6592,Z2164,Z2164⟩,⟨Z3032,Z7405,Z3032,Z3032⟩⟩,⟨⟨(R Z670 u69 69),Z5184,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1581 32),Z5846,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2311,Z6800,Z2311,Z2311⟩,⟨Z3211,Z7599,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1014,Z5372,Z1014,Z1014⟩,⟨Z1818,Z6110,Z1818,Z1818⟩,⟨(R u113 Z2508 113),Z6999,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z295 u69 69),Z4826,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1216 32),Z5582,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2026 u101 101) u119 119),Z6348,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R Z7293 u75 75),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨(R u74 Z507 74),Z5062,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u96 Z1452 96),Z5738,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2193,Z6710,Z2193,Z2193⟩,⟨Z3054,Z7452,Z3054,Z3054⟩⟩,⟨⟨Z724,Z5224,Z724,Z724⟩,⟨(R u32 Z1633 32),Z5869,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2347 u101 101),Z6847,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7738,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z156,Z3874,Z156,Z156⟩,⟨Z1036,Z5414,Z1036,Z1036⟩,⟨Z1854,Z6160,Z1854,Z1854⟩,⟨(R u113 Z2603 113),(R Z7062 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z333,Z4900,Z333,Z333⟩,⟨(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153),Z5644,(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨(R u112 Z2065 112),Z6410,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2959,(R Z7319 u75 75),Z2959,Z2959⟩⟩,⟨⟨(R Z588 u10 10),Z5097,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1502,Z5767,Z1502,Z1502⟩,⟨Z2229,Z6734,Z2229,Z2229⟩,⟨Z3101,Z7491,Z3101,Z3101⟩⟩,⟨⟨Z774,Z5263,Z774,Z774⟩,⟨(R u96 Z1654 96),(R Z5968 u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2386 112),Z6886,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3433,Z7785,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z183,Z4352,Z183,Z183⟩,⟨(R u85 Z1124 85),Z5518,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),(R Z6266 u75 75),(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165)⟩,⟨Z2661,Z7088,Z2661,Z2661⟩⟩,⟨⟨Z377,Z4932,Z377,Z377⟩,⟨(R u25 Z1362 25),Z5681,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2122,Z6535,Z2122,Z2122⟩,⟨Z2997,(R Z7368 u75 75),Z2997,Z2997⟩⟩,⟨⟨Z634,Z5144,Z634,Z634⟩,⟨(R u96 Z1546 96),Z5813,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),(R Z6776 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3150,Z7538,Z3150,Z3150⟩⟩,⟨⟨(R (R (R Z907 u17 17) u50 50) u146 146),Z5293,(R (R (R Z907 u17 17) u50 50) u146 146),(R (R (R Z907 u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1736 u33 33) u50 50) u162 162),Z6022,(R (R (R Z1736 u33 33) u50 50) u162 162),(R (R (R Z1736 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2431 112),(R Z6926 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3674,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,Z5350,Z980,Z980⟩,⟨Z1798,Z6076,Z1798,Z1798⟩,⟨(R u112 Z2476 112),Z6958,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z260,Z4767,Z260,Z260⟩,⟨(R u85 Z1177 85),Z5564,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1981 37),Z6324,(R u37 Z1981 37),(R u37 Z1981 37)⟩,⟨(R u118 Z2780 118),Z7142,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u74 Z495 74),Z5046,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u32 Z1424 32),Z5712,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2169 74),Z6600,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3041,Z7413,Z3041,Z3041⟩⟩,⟨⟨(R Z692 u10 10),Z5189,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1601 96),Z5855,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u37 Z2315 37),Z6808,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3249,Z7612,Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1019,Z5379,Z1019,Z1019⟩,⟨Z1828,Z6117,Z1828,Z1828⟩,⟨(R u113 Z2518 113),Z7006,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z4854,Z300,Z300⟩,⟨(R u96 Z1229 96),Z5586,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2032 48),Z6362,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2866 u54 54),(R Z7300 u75 75),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u74 Z511 74),Z5066,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1463,Z5744,Z1463,Z1463⟩,⟨Z2203,Z6716,Z2203,Z2203⟩,⟨Z3074,Z7459,Z3074,Z3074⟩⟩,⟨⟨Z738,Z5241,Z738,Z738⟩,⟨(R u32 Z1642 32),Z5879,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2352 48),Z6854,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3332,Z7751,Z3332,Z3332⟩⟩⟩,⟨⟨⟨Z161,Z3878,Z161,Z161⟩,⟨Z1040,Z5423,Z1040,Z1040⟩,⟨Z1859,(R Z6234 u75 75),Z1859,Z1859⟩,⟨(R u113 Z2616 113),Z7068,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z344,Z4909,Z344,Z344⟩,⟨(R u25 Z1312 25),Z5650,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u112 Z2073 112),Z6416,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7326 u75 75),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u74 Z606 74),Z5110,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u85 Z1512 85),Z5778,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R Z2238 u75 75),Z6741,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3108,Z7498,Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5267,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1658 96),Z5978,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2402 48),Z6892,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3439,Z7820,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z187,Z4496,Z187,Z187⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5525,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R (R (R u37 (R Z1897 u33 33) 37) u53 53) u165 165),(R Z6282 u75 75),(R (R (R u37 (R Z1897 u33 33) 37) u53 53) u165 165),(R (R (R u37 (R Z1897 u33 33) 37) u53 53) u165 165)⟩,⟨Z2672,Z7094,Z2672,Z2672⟩⟩,⟨⟨Z382,Z4946,Z382,Z382⟩,⟨(R u25 Z1374 25),Z5685,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2134,Z6546,Z2134,Z2134⟩,⟨Z3006,(R Z7381 u75 75),Z3006,Z3006⟩⟩,⟨⟨(R (R Z643 u9 9) u141 141),Z5152,(R (R Z643 u9 9) u141 141),(R (R Z643 u9 9) u141 141)⟩,⟨(R u96 Z1556 96),Z5824,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2275 112),Z6780,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3156 u117 117),Z7554,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z927,Z5305,Z927,Z927⟩,⟨Z1751,Z6030,Z1751,Z1751⟩,⟨(R u112 Z2435 112),Z6932,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z986 u81 81),Z5359,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1809,Z6080,Z1809,Z1809⟩,⟨(R u112 Z2480 112),Z6965,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z265,Z4775,Z265,Z265⟩,⟨(R u85 Z1188 85),Z5573,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1992 37),Z6328,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7155,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R u74 Z499 74),Z5053,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1431 32),Z5716,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2177 74),Z6648,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3045,Z7420,Z3045,Z3045⟩⟩,⟨⟨(R Z697 u10 10),Z5196,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1605 96),Z5861,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2334,Z6815,Z2334,Z2334⟩,⟨(R Z3261 u119 119),Z7620,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1024,Z5394,Z1024,Z1024⟩,⟨Z1844,Z6130,Z1844,Z1844⟩,⟨(R u113 Z2551 113),Z7025,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z315,Z4863,Z315,Z315⟩,⟨(R u96 Z1238 96),Z5603,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2044 48),Z6374,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2924 113),(R Z7306 u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z531,Z5070,Z531,Z531⟩,⟨Z1476,Z5748,Z1476,Z1476⟩,⟨Z2208,Z6722,Z2208,Z2208⟩,⟨Z3080,Z7472,Z3080,Z3080⟩⟩,⟨⟨Z742,Z5250,Z742,Z742⟩,⟨(R u96 Z1646 96),Z5930,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2362 48),Z6867,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3339,Z7757,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z172,Z3886,Z172,Z172⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5483,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1865,(R Z6242 u75 75),Z1865,Z1865⟩,⟨Z2645,Z7075,Z2645,Z2645⟩⟩,⟨⟨(R Z350 u69 69),Z4916,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u74 Z1347 74),Z5658,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2084,Z6428,Z2084,Z2084⟩,⟨Z2984,(R Z7353 u75 75),Z2984,Z2984⟩⟩,⟨⟨Z618,Z5132,Z618,Z618⟩,⟨(R u32 Z1522 32),Z5785,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2243 48),Z6747,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7524,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5276,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1712,Z5994,Z1712,Z1712⟩,⟨(R u48 Z2406 48),Z6899,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3456,Z7832,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z191,Z4596,Z191,Z191⟩,⟨Z1133,Z5530,Z1133,Z1133⟩,⟨(R u37 Z1931 37),(R Z6288 u75 75),(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2676,Z7101,Z2676,Z2676⟩⟩,⟨⟨Z392,Z4985,Z392,Z392⟩,⟨Z1385,Z5694,Z1385,Z1385⟩,⟨Z2139,Z6562,Z2139,Z2139⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7387 u75 75),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z650,Z5166,Z650,Z650⟩,⟨(R u96 Z1560 96),Z5830,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2286 112),Z6787,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3179 u54 54),Z7566,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z936,Z5311,Z936,Z936⟩,⟨Z1760,(R Z6040 u75 75),Z1760,Z1760⟩,⟨(R u48 Z2457 48),Z6939,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42009 ok42009)
