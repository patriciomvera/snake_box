import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s27643 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7379454321087469649950) (lf 1106053) (lf 1106053)) (node (lf 11879686309) (lf 1157540562082611208) (lf 11879686309) (lf 11879686309)) (node (lf 14631469267) (lf 9002956941965119864846) (lf 14631469267) (lf 14631469267)) (lf 136905775554793)) (node (node (lf 918828892453707908) (lf 8855364989270316662824) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16577388711) (lf 1157532866709061658) (lf 16577388711) (lf 16577388711)) (node (lf 999919527894007962) (lf 7748515301152875118618) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326221)) (node (node (lf 84628054252200188107210760) (lf 9371864822732938641460) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1515681) (lf 9076428662987640897544) (lf 1515681) (lf 1515681)) (node (lf 15906676933) (lf 9076861049233799479378) (lf 15906676933) (lf 15906676933)) (lf 3342667)) (node (node (lf 99517413531813) (lf 8855392030659290234956) (lf 99517413531813) (lf 99517413531813)) (node (lf 120410416455883) (lf 9002704739286475030540) (lf 120410416455883) (lf 120410416455883)) (lf 7584194641) (lf 5829855753602429288464))) (node (node (node (lf 1171591) (lf 9297996769550045495326) (lf 1171591) (lf 1171591)) (node (lf 12819226791) (lf 945844441829752844) (lf 12819226791) (lf 12819226791)) (node (lf 14564368581) (lf 882795691481792534) (lf 14564368581) (lf 14564368581)) (lf 8523571259)) (node (node (lf 113811198828687) (lf 9372080988917983051816) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622809) (lf 1157532867380150308) (lf 16711622809) (lf 16711622809)) (node (lf 16980353229) (lf 9076861018447473901594) (lf 16980353229) (lf 16980353229)) (lf 3391773)) (node (node (lf 102815008792731) (lf 8855419040162426601526) (lf 102815008792731) (lf 102815008792731)) (node (lf 125908377215173) (lf 1062924286098063368) (lf 125908377215173) (lf 125908377215173)) (lf 66527500509225) (lf 3228003)) (node (node (lf 161631833538599) (lf 9371909873022863589454) (lf 161631833538599) (lf 161631833538599)) (node (lf 130306155323595) (lf 7748542315054057996300) (lf 130306155323595) (lf 130306155323595)) (lf 66528306159669) (lf 9371765723749927010320))) (node (node (node (lf 92918464454789) (lf 9372026940224896368670) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879653521) (lf 909805198712061966) (lf 11879653521) (lf 11879653521)) (node (lf 5973401625) (lf 1098986069003108374) (lf 5973401625) (lf 5973401625)) (lf 1040479)) (node (node (lf 7674638256168252850312) (lf 9150404811357684154414) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107373) (lf 1157559255793827878) (lf 12685107373) (lf 12685107373)) (node (lf 17114587343) (lf 8560235096289913225252) (lf 17114587343) (lf 17114587343)) (lf 3260711)) (node (node (lf 12684861595) (lf 8855401027962940342330) (lf 12684861595) (lf 12684861595)) (node (lf 15503909071) (lf 7453232278088559411208) (lf 15503909071) (lf 15503909071)) (lf 1941613) (lf 3285391)) (node (node (lf 57727112241161) (lf 9372081013107238862932) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302214671) (lf 6051225688587089690638) (lf 5302214671) (lf 5302214671)) (lf 1135043461982617780) (lf 8043492068447412797464))) (node (node (node (lf 42334217805837) (lf 9371765736944066543656) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685058213) (lf 141300398063638) (lf 12685058213) (lf 12685058213)) (node (lf 1794139) (lf 6125057707475405668378) (lf 1794139) (lf 1794139)) (lf 3285391)) (node (node (lf 116558702772356) (lf 9298086850338686091310) (lf 116558702772356) (lf 116558702772356)) (node (lf 12819226783) (lf 1157559258746617938) (lf 12819226783) (lf 12819226783)) (node (lf 1777873) (lf 9076843010646034153510) (lf 1777873) (lf 1777873)) (lf 3522881)) (node (node (lf 1318945) (lf 8855392028460266979400) (lf 1318945) (lf 1318945)) (node (lf 15638012101) (lf 9076437672385918910476) (lf 15638012101) (lf 15638012101)) (lf 9298240007368016167116) (lf 3342711)) (node (node (lf 8560118005452542083208) (lf 88520082333708) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027448521) (lf 7748380186566983991310) (lf 14027448521) (lf 14027448521)) (lf 140204444672215) (lf 9371765730346996776988)))) (node (node (node (node (lf 11074084997) (lf 6862963501421172195358) (lf 11074084997) (lf 11074084997)) (node (lf 15906218149) (lf 1157560353292206088) (lf 15906218149) (lf 15906218149)) (node (lf 64327403610181) (lf 9003074035555431710734) (lf 64327403610181) (lf 64327403610181)) (lf 136905641238713)) (node (node (lf 43432789811215) (lf 8043744278822639026216) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639449) (lf 1157540563290570778) (lf 3825639449) (lf 3825639449)) (node (lf 8389369941) (lf 7748542322750639390746) (lf 8389369941) (lf 8389369941)) (lf 3293455)) (node (node (lf 972878685320454280) (lf 8855337975369133785142) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105505) (lf 7231763262812585050120) (lf 2105505) (lf 2105505)) (lf 15369543845) (lf 3424597)) (node (node (lf 125906229469349) (lf 8855419052257054507084) (lf 125906229469349) (lf 125906229469349)) (node (lf 128656686547147) (lf 8707601870102859120652) (lf 128656686547147) (lf 128656686547147)) (lf 1153054011597586640) (lf 6715317483540607893520))) (node (node (node (lf 40133852274697) (lf 8043699237328807100446) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703087) (lf 1157554856002420748) (lf 7583703087) (lf 7583703087)) (node (lf 9003002018649834406084) (lf 1062939679260966934) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2072701)) (node (node (lf 927837191354318991) (lf 8043699245025388494892) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1548475) (lf 1044925284308811812) (lf 1548475) (lf 1548475)) (node (lf 6376087583) (lf 7748380198661611896868) (lf 6376087583) (lf 6376087583)) (lf 3522845)) (node (node (lf 102265185861787) (lf 9372062982216054931510) (lf 102265185861787) (lf 102265185861787)) (node (lf 117111747289221) (lf 7231817306008113594376) (lf 117111747289221) (lf 117111747289221)) (lf 128108608430249) (lf 3178857)) (node (node (lf 127004935774343) (lf 9150666037728258162766) (lf 127004935774343) (lf 127004935774343)) (node (lf 112713566560397) (lf 9003074034455920082956) (lf 112713566560397) (lf 112713566560397)) (lf 66528305913909) (lf 9298077826646756917264))) (node (node (node (lf 110512261177481) (lf 7600842277067709333544) (lf 110512261177481) (lf 110512261177481)) (node (lf 12483739828) (lf 1157552657113350158) (lf 12483739828) (lf 12483739828)) (node (lf 5973286937) (lf 1062960569982205974) (lf 5973286937) (lf 5973286937)) (lf 140754602934462)) (node (node (lf 679963) (lf 9298059828740921819182) (lf 679963) (lf 679963)) (node (lf 12685058205) (lf 1157540566109143108) (lf 12685058205) (lf 12685058205)) (node (lf 729169) (lf 7748515307749944885286) (lf 729169) (lf 729169)) (lf 3457321)) (node (node (lf 17044242358287) (lf 9371927876426256826426) (lf 17044242358287) (lf 17044242358287)) (node (lf 126458200178888) (lf 8560172030501967134728) (lf 126458200178888) (lf 126458200178888)) (lf 68726792233005) (lf 3408241)) (node (node (lf 97318121824421) (lf 9372026971011221946454) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027448463) (lf 8559982882616152113166) (lf 14027448463) (lf 14027448463)) (lf 2023543) (lf 7527091320773662916632))) (node (node (node (lf 95117487743109) (lf 9150422822457658785832) (lf 95117487743109) (lf 95117487743109)) (node (lf 16443154597) (lf 127554154201110) (lf 16443154597) (lf 16443154597)) (node (lf 6107521051) (lf 8560027925209495666714) (lf 6107521051) (lf 6107521051)) (lf 3449251)) (node (node (lf 954862087519273092) (lf 9371900848231422787630) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 466993) (lf 1157560359734657128) (lf 466993) (lf 466993)) (node (lf 1712289) (lf 8707809066472044118084) (lf 1712289) (lf 1712289)) (lf 3227973)) (node (node (lf 270353) (lf 9150566955237920948296) (lf 270353) (lf 270353)) (node (lf 15638143177) (lf 882782497342144524) (lf 15638143177) (lf 15638143177)) (lf 9298226494919463764140) (lf 3473785)) (node (node (lf 15772016813) (lf 141302814277665) (lf 15772016813) (lf 15772016813)) (node (lf 16174948557) (lf 9076545759876487626766) (lf 16174948557) (lf 16174948557)) (lf 1144050661371723990) (lf 8043699236229295472668)))) (node (node (node (node (lf 13221601413) (lf 9371729702649489375262) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 725164211797442572) (lf 103915460010125) (lf 103915460010125)) (node (lf 134704738771155) (lf 747682203089190934) (lf 134704738771155) (lf 134704738771155)) (lf 9445854496202495295672)) (node (node (lf 1216014783430656015) (lf 9150566937645734903848) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416639157) (lf 1157554856941944858) (lf 12416639157) (lf 12416639157)) (node (lf 8389369885) (lf 8560235090792355086362) (lf 8389369885) (lf 8389369885)) (lf 3457297)) (node (node (lf 50029859676187) (lf 7896134305132256542774) (lf 50029859676187) (lf 50029859676187)) (node (lf 1459212463857270853) (lf 8707502788712033533960) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 15638257831) (lf 3408225)) (node (node (lf 1026919682631073957) (lf 9298239989218691383372) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 59928551710789) (lf 8560036924712169029644) (lf 59928551710789) (lf 59928551710789)) (lf 7986913395) (lf 7526983229984559317008))) (node (node (node (lf 1188989886728962057) (lf 9371873817837565493278) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 7583703081) (lf 141296773808142) (lf 7583703081) (lf 7583703081)) (node (lf 65427317907479) (lf 909818389160312854) (lf 65427317907479) (lf 65427317907479)) (lf 68727329235005)) (node (node (lf 82209907429036952849072140) (lf 8043708252224643252268) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819325083) (lf 1157560355171254308) (lf 12819325083) (lf 12819325083)) (node (lf 6375989279) (lf 8560172045895129923620) (lf 6375989279) (lf 6375989279)) (lf 3195173)) (node (node (lf 119859250970779) (lf 9298059835337991585850) (lf 119859250970779) (lf 119859250970779)) (node (lf 1026932878649892996) (lf 8707556831907562078216) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 9150666052579048063144) (lf 3178861)) (node (node (lf 1035923583082487942) (lf 9372062995410194464846) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306155323589) (lf 747675606019391502) (lf 130306155323589) (lf 130306155323589)) (lf 13724918087124272185396) (lf 9298239956233342550032))) (node (node (node (lf 7379454313395251101828) (lf 9150368779262130241576) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1482805) (lf 1157560353694859278) (lf 1482805) (lf 1482805)) (node (lf 16711885015) (lf 1098993765584617494) (lf 16711885015) (lf 16711885015)) (lf 1056881)) (node (node (lf 12147957893) (lf 9150503890549486485550) (lf 12147957893) (lf 12147957893)) (node (lf 8523341855) (lf 1157560357318737988) (lf 8523341855) (lf 8523341855)) (node (lf 1827033) (lf 7748542329347709157414) (lf 1827033) (lf 1827033)) (lf 3391797)) (node (node (lf 52228882882575) (lf 9372062984415078187066) (lf 52228882882575) (lf 52228882882575)) (node (lf 126458200178822) (lf 8560235080896750436360) (lf 126458200178822) (lf 126458200178822)) (lf 1639378441399271468) (lf 3506545)) (node (node (lf 101716168335497) (lf 9372026973210245202010) (lf 101716168335497) (lf 101716168335497)) (node (lf 14966972559) (lf 7231862345302922264590) (lf 14966972559) (lf 14966972559)) (lf 66528440148023) (lf 9372026936926361485336))) (node (node (node (lf 112711552868493) (lf 7896107275837910876200) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702859460773) (lf 134151224066070) (lf 134702859460773) (lf 134702859460773)) (node (lf 122610245066955) (lf 7231871359099246788634) (lf 122610245066955) (lf 122610245066955)) (lf 3383707)) (node (node (lf 30238650343447) (lf 9371927869829187059758) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564849) (lf 630578716099051528) (lf 1564849) (lf 1564849)) (node (lf 1925349) (lf 8707809069770579001418) (lf 1925349) (lf 1925349)) (lf 3408201)) (node (node (lf 1319057) (lf 9298276015816687157320) (lf 1319057) (lf 1319057)) (node (lf 128107668906181) (lf 1062926485121318924) (lf 128107668906181) (lf 128107668906181)) (lf 7583948847) (lf 3195259)) (node (node (lf 15704998060) (lf 1157503178686709768) (lf 15704998060) (lf 15704998060)) (node (lf 16174948497) (lf 9076680867865308987406) (lf 16174948497) (lf 16174948497)) (lf 1144050110474928310) (lf 8855419025868775440412)))) (node (node (node (node (lf 9597689991) (lf 8043600158137004769310) (lf 9597689991) (lf 9597689991)) (node (lf 4228243495) (lf 1157516373094875148) (lf 4228243495) (lf 4228243495)) (node (lf 14832804051) (lf 1044919782924828694) (lf 14832804051) (lf 14832804051)) (lf 8389550171)) (node (node (lf 113809185431687) (lf 9298239969427482083368) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416622761) (lf 1157560354500165658) (lf 12416622761) (lf 12416622761)) (node (lf 14832853149) (lf 8707908122574102265882) (lf 14832853149) (lf 14832853149)) (lf 3408153)) (node (node (lf 3959676955) (lf 9371900852629469298742) (lf 3959676955) (lf 3959676955)) (node (lf 178126521466949) (lf 738665108095549448) (lf 178126521466949) (lf 178126521466949)) (lf 1908841) (lf 3514795)) (node (node (lf 1368103) (lf 9372081008709192351820) (lf 1368103) (lf 1368103)) (node (lf 59929625468997) (lf 7748515293456293724172) (lf 59929625468997) (lf 59929625468997)) (lf 7986896979) (lf 8855220860888101011472))) (node (node (node (lf 92919001325703) (lf 9150566932148176764958) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879702673) (lf 1157516373229092878) (lf 11879702673) (lf 11879702673)) (node (lf 14967038163) (lf 1098969576328445974) (lf 14967038163) (lf 14967038163)) (lf 1153060609204125884)) (node (node (lf 114908697059465) (lf 9298239971626505338924) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094009373) (lf 1157540564095877158) (lf 4094009373) (lf 4094009373)) (node (lf 14967070879) (lf 7748542328248197529636) (lf 14967070879) (lf 14967070879)) (lf 3326245)) (node (node (lf 10478164998020239958042) (lf 9371864826031473524794) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 15503843529) (lf 7453223270889304653832) (lf 15503843529) (lf 15503843529)) (lf 9150666052578913616040) (lf 3342701)) (node (node (lf 22542605918217) (lf 9150666041026793046100) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898083468) (lf 1044913185855029262) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 136905641074869) (lf 9372080975723843518480))) (node (node (node (lf 1155085) (lf 7600878305864728363048) (lf 1155085) (lf 1155085)) (node (lf 11363716799950966136868) (lf 141298250317846) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14564368537) (lf 1108013059601661974) (lf 14564368537) (lf 14564368537)) (lf 2105585)) (node (node (lf 14295474309) (lf 7896134300734210031662) (lf 14295474309) (lf 14295474309)) (node (lf 17114325179) (lf 1157559258209747018) (lf 17114325179) (lf 17114325179)) (node (lf 1810649) (lf 8707809049979369701414) (lf 1810649) (lf 1810649)) (lf 3408193)) (node (node (lf 122606218076303) (lf 9371864833728054919240) (lf 122606218076303) (lf 122606218076303)) (node (lf 12101532535098593320968) (lf 639588114377064460) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 139104396091565) (lf 3162487)) (node (node (lf 101716168319113) (lf 9298276037806919712880) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436448785) (lf 8707601871202370748430) (lf 5436448785) (lf 5436448785)) (lf 13798732086666477846614) (lf 7526983236581629083676))) (node (node (node (lf 774704907479523460) (lf 8855355982071061905448) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416639143) (lf 738678859909857306) (lf 12416639143) (lf 12416639143)) (node (lf 8191345281055680184474) (lf 8707610884998695272474) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3178765)) (node (node (lf 5838725143) (lf 9372062977818008420398) (lf 5838725143) (lf 5838725143)) (node (lf 1548465) (lf 7453115184498247565320) (lf 1548465) (lf 1548465)) (node (lf 16443580645) (lf 9076897073632771997770) (lf 16443580645) (lf 16443580645)) (lf 3162443)) (node (node (lf 1315079681447624741) (lf 8043708269816829296716) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1486237360290627659) (lf 6125012663782550487052) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 201218144714798) (lf 3416479)) (node (node (lf 33538124849165) (lf 1157516372826439688) (lf 33538124849165) (lf 33538124849165)) (node (lf 12470512453668972429395) (lf 9002920913168100835342) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 113643749955258445950943288) (lf 9298239962830412316700))))) (node (node (node (node (node (lf 1097860) (lf 7895963155152276619294) (lf 1097860) (lf 1097860)) (node (lf 11879686285) (lf 1157552656710696968) (lf 11879686285) (lf 11879686285)) (node (lf 14631485651) (lf 9076743918260092289038) (lf 14631485651) (lf 14631485651)) (lf 136905775456473)) (node (node (lf 7527046286980976582788) (lf 9150512894450206359592) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1107989974287311014) (lf 909815645750247450) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6241869901) (lf 8560172040397571784730) (lf 6241869901) (lf 6241869901)) (lf 3162383)) (node (node (lf 10330573028833030774792) (lf 8855419039062914973748) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105529) (lf 639585915353808904) (lf 2105529) (lf 2105529)) (node (lf 15906676901) (lf 9076897078030818508882) (lf 15906676901) (lf 15906676901)) (lf 3277139)) (node (node (lf 95119098552453) (lf 9371900864724097204300) (lf 95119098552453) (lf 95119098552453)) (node (lf 129206509478091) (lf 9076491715581447454732) (lf 129206509478091) (lf 129206509478091)) (lf 7584194609) (lf 7526956208386795044880))) (node (node (node (lf 1368199) (lf 9371783745845017919518) (lf 1368199) (lf 1368199)) (node (lf 11745419407) (lf 1157540562351046668) (lf 11745419407) (lf 11745419407)) (node (lf 16443449557) (lf 909817289648668694) (lf 16443449557) (lf 16443449557)) (lf 1702429936701030458)) (node (node (lf 783713206245908614) (lf 8855220876281263800364) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1531963) (lf 1157536165915082788) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 9076897047244492931098) (lf 14832738461) (lf 14832738461)) (lf 3440925)) (node (node (lf 120407194837147) (lf 9371927874227233570870) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111478853765) (lf 1107960283042856968) (lf 117111478853765) (lf 117111478853765)) (lf 1621361844068098120) (lf 3260771)) (node (node (lf 100617059377319) (lf 8855419053356566134862) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912724082829) (lf 8707809035685718540300) (lf 114912724082829) (lf 114912724082829)) (lf 68727329415253) (lf 9297996761853464100880))) (node (node (node (lf 110510650499205) (lf 9372080983420424912926) (lf 110510650499205) (lf 110510650499205)) (node (lf 16174686377) (lf 1157536164438687758) (lf 16174686377) (lf 16174686377)) (node (lf 8120901717) (lf 1107993268392067094) (lf 8120901717) (lf 8120901717)) (lf 1040447)) (node (node (lf 7674638256168252833928) (lf 9371765740242601426990) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107357) (lf 1107976778603741222) (lf 12685107357) (lf 12685107357)) (node (lf 14966972575) (lf 9002956954059747770404) (lf 14966972575) (lf 14966972575)) (lf 3309863)) (node (node (lf 14832345243) (lf 8855419042361449857082) (lf 14832345243) (lf 14832345243)) (node (lf 14430101639) (lf 7748380183268449107976) (lf 14430101639) (lf 14430101639)) (lf 68727060930637) (lf 3309935)) (node (node (lf 57727112224777) (lf 8855419057754612645974) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989263) (lf 7231817309306648477710) (lf 6375989263) (lf 6375989263)) (lf 1117027413064843444) (lf 9371657641756916432920))) (node (node (node (lf 1206988891270283277) (lf 7379535391378320605224) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1548469) (lf 111061479538710) (lf 1548469) (lf 1548469)) (node (lf 6241869899) (lf 7231862351899992031258) (lf 6241869899) (lf 6241869899)) (lf 3318163)) (node (node (lf 116560313417880) (lf 9371873826633658515502) (lf 116560313417880) (lf 116560313417880)) (node (lf 17114325151) (lf 1157560358258262098) (lf 17114325151) (lf 17114325151)) (node (lf 2105561) (lf 9076897053841562697766) (lf 2105561) (lf 2105561)) (lf 3547567)) (node (node (lf 270367) (lf 8855401035659521736776) (lf 270367) (lf 270367)) (node (lf 13490495625) (lf 693631310174011404) (lf 13490495625) (lf 13490495625)) (lf 9298240007368016167084) (lf 3408249)) (node (node (lf 8560118009301034123400) (lf 10805583894) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16174948559) (lf 8560036925811680657422) (lf 16174948559) (lf 16174948559)) (lf 140204444672183) (lf 8043618171436002656284)))) (node (node (node (node (lf 13221568645) (lf 8043555122140730982430) (lf 13221568645) (lf 13221568645)) (node (lf 15906349229) (lf 1157503178955145228) (lf 15906349229) (lf 15906349229)) (node (lf 12544308438262711230546) (lf 9076861011850404134926) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 9445854497302812360920)) (node (node (lf 43433863553039) (lf 8855401018067335692328) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639541) (lf 1044923634571608090) (lf 8120639541) (lf 8120639541)) (node (lf 6241820701) (lf 8560199061995336056858) (lf 6241820701) (lf 6241820701)) (lf 3375377)) (node (node (lf 1269787) (lf 9150485880549023481910) (lf 1269787) (lf 1269787)) (node (lf 9445588753034933305504) (lf 7453124191697502322696) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 9003074085041038983332) (lf 3359063)) (node (node (lf 125905424130181) (lf 9298140910026889052236) (lf 125905424130181) (lf 125905424130181)) (node (lf 128657491853515) (lf 9002749775282748817420) (lf 128657491853515) (lf 128657491853515)) (lf 1153054011597586608) (lf 7526974222785304559632))) (node (node (node (lf 40134926016521) (lf 9298077834343338311710) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288702993) (lf 1157559254048997388) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 1098968476816801814) (lf 1761367) (lf 1761367)) (lf 8389566573)) (node (node (lf 927837191354310790) (lf 9150503889449974857772) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12685107355) (lf 1157552658589745188) (lf 12685107355) (lf 12685107355)) (node (lf 6376054863) (lf 9076545771971115532324) (lf 6376054863) (lf 6376054863)) (lf 3359007)) (node (node (lf 119857371906203) (lf 9372080996614564446262) (lf 119857371906203) (lf 119857371906203)) (node (lf 125907840311429) (lf 7453178234893030866952) (lf 125907840311429) (lf 125907840311429)) (lf 128108474212521) (lf 3211625)) (node (node (lf 127005875364007) (lf 9298239990318203011150) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306960629963) (lf 9076897039547911536652) (lf 130306960629963) (lf 130306960629963)) (lf 68727329169461) (lf 9371864802941729341456))) (node (node (node (lf 110512261243017) (lf 7822203205952626606120) (lf 110512261243017) (lf 110512261243017)) (node (lf 1491124) (lf 1062938032275816462) (lf 1491124) (lf 1491124)) (node (lf 8120901657) (lf 1107996566926999574) (lf 8120901657) (lf 8120901657)) (lf 2105473)) (node (node (lf 10537345157) (lf 7600977388355065577518) (lf 10537345157) (lf 10537345157)) (node (lf 16980091061) (lf 1157552660737228868) (lf 16980091061) (lf 16980091061)) (node (lf 663585) (lf 8560172046994641551398) (lf 663585) (lf 663585)) (lf 3506473)) (node (node (lf 34636696870927) (lf 9150666026733141884986) (lf 34636696870927) (lf 34636696870927)) (node (lf 117661570236550) (lf 7748542312855034740744) (lf 117661570236550) (lf 117661570236550)) (lf 1639378441600868428) (lf 3441009)) (node (node (lf 92919941079177) (lf 9372081014206750490710) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966972619) (lf 9002704740385986658318) (lf 14966972619) (lf 14966972619)) (lf 69827109511283) (lf 9371765728147973521432))) (node (node (node (lf 112709673787525) (lf 9297996775047603634216) (lf 112709673787525) (lf 112709673787525)) (node (lf 2007221) (lf 141302814277654) (lf 2007221) (lf 2007221)) (node (lf 121510733439179) (lf 8707601877799440515098) (lf 121510733439179) (lf 121510733439179)) (lf 3482023)) (node (node (lf 2080579607) (lf 8855401021365870575662) (lf 2080579607) (lf 2080579607)) (node (lf 96718788214909369626001440) (lf 1157559260491448428) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9445732885817342951584) (lf 9002956971651933814852) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3260741)) (node (node (lf 1319071) (lf 9371927884122838220872) (lf 1319071) (lf 1319071)) (node (lf 14564270217) (lf 909804095509020684) (lf 14564270217) (lf 14564270217)) (lf 9298240007367613317292) (lf 3506553)) (node (node (lf 15772115117) (lf 141303082745889) (lf 15772115117) (lf 15772115117)) (node (lf 14027432081) (lf 7453367389375915655182) (lf 14027432081) (lf 14027432081)) (lf 1144050661371723958) (lf 9371864809538799108124)))) (node (node (node (node (lf 1351813) (lf 8043591150937750011934) (lf 1351813) (lf 1351813)) (node (lf 8707709976289488437388) (lf 1157509776025010188) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564368595) (lf 882790193923571734) (lf 14564368595) (lf 14564368595)) (lf 8523849843)) (node (node (lf 1216014783430770703) (lf 9298140890235679752232) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416639145) (lf 1098966830100152346) (lf 12416639145) (lf 12416639145)) (node (lf 14832853205) (lf 8707809043382299934746) (lf 14832853205) (lf 14832853205)) (lf 3490065)) (node (node (lf 3959660571) (lf 8855364996966898057270) (lf 3959660571) (lf 3959660571)) (node (lf 1459212463857270853) (lf 9002650693891923230728) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 2023655) (lf 3440993)) (node (node (lf 1026915284316102788) (lf 9372026965513663807564) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 42336231399437) (lf 8707610877302113878028) (lf 42336231399437) (lf 42336231399437)) (lf 958579) (lf 8043492064049366286352))) (node (node (node (lf 84122371432583) (lf 8043735266125826129950) (lf 84122371432583) (lf 84122371432583)) (node (lf 7583703057) (lf 725164211931660302) (lf 7583703057) (lf 7583703057)) (node (lf 12617996333166656897046) (lf 945847186716147734) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 114852675792886373586534460)) (node (node (lf 82209907429036952849072136) (lf 8855419034664868462636) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1532059) (lf 1157532867514368038) (lf 1532059) (lf 1532059)) (node (lf 14967070935) (lf 8707745998485074772004) (lf 14967070935) (lf 14967070935)) (lf 3227941)) (node (node (lf 1286173) (lf 9371846811632964010042) (lf 1286173) (lf 1286173)) (node (lf 1026937276696404100) (lf 9002704737087451774984) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 8855486620552901755048) (lf 3195245)) (node (node (lf 1035927981128999046) (lf 9372081009808703979598) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8707854109071898132676) (lf 882783596853772302) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13724936101522781667380) (lf 9372026932528314974224))) (node (node (node (lf 7379454317793297612932) (lf 9297942731852075089960) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 64325255864357) (lf 88521021014038) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564384921) (lf 1108000964973576214) (lf 14564384921) (lf 14564384921)) (lf 2105599)) (node (node (lf 14295441541) (lf 9298077843139431333934) (lf 14295441541) (lf 14295441541)) (node (lf 12819325111) (lf 1157540566511796298) (lf 12819325111) (lf 12819325111)) (node (lf 1827025) (lf 8560199068592405823526) (lf 1827025) (lf 1827025)) (lf 3424565)) (node (node (lf 52231030431767) (lf 9372080998813587701818) (lf 52231030431767) (lf 52231030431767)) (node (lf 1646665) (lf 8707809033486695284744) (lf 1646665) (lf 1646665)) (lf 132507057873101) (lf 3178869)) (node (node (lf 128105521160359) (lf 9298276025712291807322) (lf 128105521160359) (lf 128105521160359)) (node (lf 999913480378728590) (lf 7453223274187839537166) (lf 999913480378728590) (lf 999913480378728590)) (lf 69826975260759) (lf 9372080980121890029592))) (node (node (node (lf 112710479093893) (lf 8043681228427855724584) (lf 112710479093893) (lf 112710479093893)) (node (lf 16443154597) (lf 141303619682326) (lf 16443154597) (lf 16443154597)) (node (lf 122610245066907) (lf 7453232287984164061210) (lf 122610245066907) (lf 122610245066907)) (lf 3178761)) (node (node (lf 47830836387863) (lf 9150666020136072118318) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564833) (lf 5682227753418909384712) (lf 1564833) (lf 1564833)) (node (lf 1925351) (lf 9002956974950468698186) (lf 1925351) (lf 1925351)) (lf 3457353)) (node (node (lf 1351717) (lf 9372062992111659581512) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 1098955282677153804) (lf 128106595131529) (lf 128106595131529)) (lf 8523472943) (lf 3219847)) (node (node (lf 15704998062) (lf 88519813021704) (lf 15704998062) (lf 15704998062)) (node (lf 1728595) (lf 7748542316153569624078) (lf 1728595) (lf 1728595)) (lf 2039929) (lf 9150566931048665137180)))) (node (node (node (node (lf 11208302727) (lf 9150404802561591132190) (lf 11208302727) (lf 11208302727)) (node (lf 3154436111) (lf 882794047046451212) (lf 3154436111) (lf 3154436111)) (node (lf 134704470319301) (lf 1098962979258581014) (lf 134704470319301) (lf 134704470319301)) (lf 8389550139)) (node (node (lf 113811198713999) (lf 9372026945722454507560) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622745) (lf 747687708901818404) (lf 12416622745) (lf 12416622745)) (node (lf 14832804045) (lf 9003056027753991962650) (lf 14832804045) (lf 14832804045)) (lf 3424537)) (node (node (lf 6107160603) (lf 8855401025763917086774) (lf 6107160603) (lf 6107160603)) (node (lf 117111747322053) (lf 882780298318888968) (lf 117111747322053) (lf 117111747322053)) (lf 66528037642313) (lf 3539297)) (node (node (lf 1324087980348211239) (lf 8855392031758801862734) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 51132458639373) (lf 8707745985290935238668) (lf 51132458639373) (lf 51132458639373)) (lf 942163) (lf 9371729694952907980816))) (node (node (node (lf 110511187370119) (lf 9298140884738121613342) (lf 110511187370119) (lf 110511187370119)) (node (lf 16174686383) (lf 882794047180668942) (lf 16174686383) (lf 16174686383)) (node (lf 16577650899) (lf 1107976775717404694) (lf 16577650899) (lf 16577650899)) (lf 1153060608667254972)) (node (node (lf 114908697043081) (lf 9372026947921477763116) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107757) (lf 1044926383820439590) (lf 8389107757) (lf 8389107757)) (node (lf 14967038159) (lf 8707773020082839044132) (lf 14967038159) (lf 14967038159)) (lf 3162407)) (node (node (lf 85837127663781805736280076) (lf 8043708259921224646714) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13893181575) (lf 7748371176069194350600) (lf 13893181575) (lf 13893181575)) (lf 15906726091) (lf 3162479)) (node (node (lf 57727112241189) (lf 9298239993616737894484) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 1062927584632946702) (lf 1695823) (lf 1695823)) (lf 134705544077493) (lf 8043483061248158040088))) (node (node (node (lf 24740957921293) (lf 7896026211044618059816) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416622757) (lf 91270269943830) (lf 12416622757) (lf 12416622757)) (node (lf 16711885001) (lf 1099008059235991574) (lf 16711885001) (lf 16711885001)) (lf 3187075)) (node (node (lf 14295670941) (lf 8043708253324154880046) (lf 14295670941) (lf 14295670941)) (node (lf 12819292335) (lf 1157560357721391178) (lf 12819292335) (lf 12819292335)) (node (lf 1810641) (lf 9002956955159259398182) (lf 1810641) (lf 1810641)) (lf 3440961)) (node (node (lf 999903581619609754) (lf 8855365006862502707272) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 99135754527527676485861384) (lf 6051171644292049518604) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 132507057627309) (lf 3211639)) (node (node (lf 6789194545579406164104) (lf 9372063014101892137072) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7583965257) (lf 9002749776382260445198) (lf 7583965257) (lf 7583965257)) (lf 13798732086666477846582) (lf 8043492070646436053020))) (node (node (node (lf 918820095555379332) (lf 9298077839840896450600) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16577405111) (lf 738675009941438490) (lf 16577405111) (lf 16577405111)) (node (lf 999920078253867162) (lf 9002758790178584969242) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195149)) (node (node (lf 47832447049751) (lf 9372080992216517935150) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548449) (lf 7748263089678137262088) (lf 1548449) (lf 1548449)) (node (lf 15638241477) (lf 8707908153360427843666) (lf 15638241477) (lf 15638241477)) (lf 3195211)) (node (node (lf 160531650773029) (lf 8855365009061525962828) (lf 160531650773029) (lf 160531650773029)) (node (lf 181424653697099) (lf 7748326142271943819276) (lf 181424653697099) (lf 181424653697099)) (lf 201219084238894) (lf 3506557)) (node (node (lf 59927477723173) (lf 1157532865501102088) (lf 59927477723173) (lf 59927477723173)) (node (lf 120410953392339) (lf 9076707889463073259534) (lf 120410953392339) (lf 120410953392339)) (lf 113643749955258445950812216) (lf 9372026939125384740892))))) (node (node (node (node (node (lf 9463472261) (lf 8855193846986918133790) (lf 9463472261) (lf 9463472261)) (node (lf 15906250925) (lf 1157554855733985288) (lf 15906250925) (lf 15906250925)) (node (lf 1744981) (lf 9003056021156922195982) (lf 1744981) (lf 1744981)) (lf 136905775456441)) (node (node (lf 1171471) (lf 9371873823335123632168) (lf 1171471) (lf 1171471)) (node (lf 3825655833) (lf 1157536165243994138) (lf 3825655833) (lf 3825655833)) (node (lf 6241869853) (lf 9002893898167406329882) (lf 6241869853) (lf 6241869853)) (lf 3211535)) (node (node (lf 12416393353) (lf 9372026952319524274228) (lf 12416393353) (lf 12416393353)) (node (lf 1450145) (lf 6051171642093026263048) (lf 1450145) (lf 1450145)) (node (lf 16443547845) (lf 9076897092324469669996) (lf 16443547845) (lf 16443547845)) (lf 3293523)) (node (node (lf 125905692598437) (lf 8855401037858544992332) (lf 125905692598437) (lf 125905692598437)) (node (lf 1053962173398221003) (lf 7453223273088327909388) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 111225898279994892218925104) (lf 6346382602065745772560))) (node (node (node (lf 1122313) (lf 8043681222930297585694) (lf 1122313) (lf 1122313)) (node (lf 12819226767) (lf 1044923633632083980) (lf 12819226767) (lf 12819226767)) (node (lf 14832804037) (lf 945846087204503574) (lf 14832804037) (lf 14832804037)) (lf 1702428836518117434)) (node (node (lf 927828394321764486) (lf 9297942734051098345516) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4228341787) (lf 945846092506480676) (lf 4228341787) (lf 4228341787)) (node (lf 6376087639) (lf 7231871364596804927524) (lf 6376087639) (lf 6376087639)) (lf 3473693)) (node (node (lf 120409073885339) (lf 9150666024534118629430) (lf 120409073885339) (lf 120409073885339)) (node (lf 125907571875973) (lf 6051225685288554807304) (lf 125907571875973) (lf 125907571875973)) (lf 1621357445551554600) (lf 3309923)) (node (node (lf 96218610196615) (lf 9298140911126400680014) (lf 96218610196615) (lf 96218610196615)) (node (lf 121509793849541) (lf 9002956940865608237068) (lf 121509793849541) (lf 121509793849541)) (lf 68727597867093) (lf 9371783738148436525072))) (node (node (node (lf 110512261111941) (lf 8855211866882985787432) (lf 110512261111941) (lf 110512261111941)) (node (lf 16174686353) (lf 1157540562485264398) (lf 16174686353) (lf 16174686353)) (node (lf 5973385241) (lf 945866977925742614) (lf 5973385241) (lf 5973385241)) (lf 140754603131102)) (node (node (lf 221207) (lf 8855337970971087274030) (lf 221207) (lf 221207)) (node (lf 16980091067) (lf 1157560355305472038) (lf 16980091067) (lf 16980091067)) (node (lf 17114587295) (lf 9076743930354720194596) (lf 17114587295) (lf 17114587295)) (lf 3326247)) (node (node (lf 14832345229) (lf 9150566947541339553850) (lf 14832345229) (lf 14832345229)) (node (lf 15503843463) (lf 7453367386077380771848) (lf 15503843463) (lf 15503843463)) (lf 68727060930605) (lf 3342703)) (node (node (lf 89464347826477860678582280) (lf 9150666042126304673878) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027448523) (lf 7453178238191565750286) (lf 14027448523) (lf 14027448523)) (lf 1135041811574325428) (lf 6715371531134182948888))) (node (node (node (lf 1207006483456327693) (lf 8043618178033072422952) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 16443220149) (lf 141300800765974) (lf 16443220149) (lf 16443220149)) (node (lf 6107586635) (lf 7453223280784909303834) (lf 6107586635) (lf 6107586635)) (lf 3350935)) (node (node (lf 116560313385092) (lf 8855392014166615818286) (lf 116560313385092) (lf 116560313385092)) (node (lf 516157) (lf 1157554862176436328) (lf 516157) (lf 516157)) (node (lf 1777825) (lf 7748542345840383574084) (lf 1777825) (lf 1777825)) (lf 3178821)) (node (node (lf 270365) (lf 9150548940839411433544) (lf 270365) (lf 270365)) (node (lf 15638077641) (lf 738667307118805004) (lf 15638077641) (lf 15638077641)) (lf 8855504637150434525356) (lf 3424633)) (node (node (lf 8560118009301034107016) (lf 141300398063649) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027448465) (lf 8707610878401625505806) (lf 14027448465) (lf 14027448465)) (lf 136905775308983) (lf 9297996768450533867548)))) (node (node (node (node (lf 1155205) (lf 9371720695450234617886) (lf 1155205) (lf 1155205)) (node (lf 15906218125) (lf 88520081457164) (lf 15906218125) (lf 15906218125)) (node (lf 12544308438262711230532) (lf 9076897040647423164430) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 9445854497302812229816)) (node (node (lf 1215997190170869775) (lf 9150548923247225389096) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 8120639529) (lf 1157552657918656538) (lf 8120639529) (lf 8120639529)) (node (lf 8389369933) (lf 9002920919765170602010) (lf 8389369933) (lf 8389369933)) (lf 3408145)) (node (node (lf 2080612379) (lf 9371846809433940754486) (lf 2080612379) (lf 2080612379)) (node (lf 1613893) (lf 7748272096877392019464) (lf 1613893) (lf 1613893)) (lf 16577798375) (lf 3318163)) (node (node (lf 125906229502117) (lf 9371927886321861476428) (lf 125906229502117) (lf 125906229502117)) (node (lf 128657491869899) (lf 7231871351402665394188) (lf 128657491869899) (lf 128657491869899)) (lf 1153054011597390000) (lf 7895909104260166680592))) (node (node (node (lf 40134926082057) (lf 9371864810638310735902) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703085) (lf 1157560353560641548) (lf 7583703085) (lf 7583703085)) (node (lf 65426915254295) (lf 1107975676205760534) (lf 65426915254295) (lf 65426915254295)) (lf 8389501021)) (node (node (lf 9346855575561) (lf 9298077842039919706156) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107355) (lf 1157554857613033508) (lf 12685107355) (lf 12685107355)) (node (lf 8523604055) (lf 7453367401470543560740) (lf 8523604055) (lf 8523604055)) (lf 3522847)) (node (node (lf 981886983952629915) (lf 8855337977568157040698) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1026937276964864197) (lf 7748326140072920563720) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 132506789159081) (lf 3309929)) (node (node (lf 819750800968704134) (lf 9372026966613175435342) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 121509793849485) (lf 693632409685639182) (lf 121509793849485) (lf 121509793849485)) (lf 13724936103172250681428) (lf 8043708236831480463376))) (node (node (node (lf 6198790635083801870468) (lf 7895990182247599030312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1523892) (lf 1157554856136638478) (lf 1523892) (lf 1523892)) (node (lf 14564384981) (lf 1044950569250865174) (lf 14564384981) (lf 14564384981)) (lf 1056893)) (node (node (lf 12147990681) (lf 8043699246124900122670) (lf 12147990681) (lf 12147990681)) (node (lf 12684992669) (lf 1157554859760517188) (lf 12684992669) (lf 12684992669)) (node (lf 106390194915959185433296928) (lf 8707745999584586399782) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522857)) (node (node (lf 52228882915343) (lf 9298239979323086733370) (lf 52228882915343) (lf 52228882915343)) (node (lf 126457663258758) (lf 8707773004689676255240) (lf 126457663258758) (lf 126457663258758)) (lf 1639378441600868396) (lf 3457393)) (node (node (lf 128104447402149) (lf 9150666044325327929434) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893197967) (lf 9076491716680959082510) (lf 13893197967) (lf 13893197967)) (lf 69827109511255) (lf 8043699234030272217112))) (node (node (node (lf 95118293082253) (lf 9371783751342576058408) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416622757) (lf 129753177489430) (lf 12416622757) (lf 12416622757)) (node (lf 121510733439131) (lf 9002749782979330211866) (lf 121510733439131) (lf 121510733439131)) (lf 3514795)) (node (node (lf 3691192343) (lf 9150548926545760272430) (lf 3691192343) (lf 3691192343)) (node (lf 1564861) (lf 1157560360003092588) (lf 1564861) (lf 1564861)) (node (lf 2900082) (lf 9076743947946906239044) (lf 2900082) (lf 2900082)) (lf 3293509)) (node (node (lf 1319069) (lf 9298239987019668127816) (lf 1319069) (lf 1319069)) (node (lf 15638012041) (lf 945832893064855564) (lf 15638012041) (lf 15638012041)) (lf 8523751503) (lf 3539321)) (node (node (lf 12483674284) (lf 141303619682337) (lf 12483674284) (lf 12483674284)) (node (lf 16174948553) (lf 7748515294555805351950) (lf 16174948553) (lf 16174948553)) (lf 1144050661371592886) (lf 8043708243428550230044)))) (node (node (node (node (lf 1613957) (lf 7527091324072197799966) (lf 1613957) (lf 1613957)) (node (lf 1433647) (lf 738678858970333196) (lf 1433647) (lf 1433647)) (node (lf 121510330785989) (lf 909811792090447894) (lf 121510330785989) (lf 121510330785989)) (lf 8523849819)) (node (node (lf 87420906365063) (lf 9371927866530652176424) (lf 87420906365063) (lf 87420906365063)) (node (lf 12416639129) (lf 1157559254988521498) (lf 12416639129) (lf 12416639129)) (node (lf 14832853197) (lf 9002956948562189631514) (lf 14832853197) (lf 14832853197)) (lf 3522833)) (node (node (lf 6107144219) (lf 9150512902146787754038) (lf 6107144219) (lf 6107144219)) (node (lf 178125984563269) (lf 9076437670186895654920) (lf 178125984563269) (lf 178125984563269)) (lf 16577781927) (lf 3473761)) (node (node (lf 1026919682362613892) (lf 9298276018015710412876) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 59928551710733) (lf 9002758782482003574796) (lf 59928551710733) (lf 59928551710733)) (lf 7852679251) (lf 7379454313390888255504))) (node (node (node (lf 92918464454791) (lf 8043744273325080887326) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879702701) (lf 1157509776159227918) (lf 11879702701) (lf 11879702701)) (node (lf 14564384979) (lf 1044926379994693654) (lf 14564384979) (lf 14564384979)) (lf 139104664527069)) (node (node (lf 82209907429036952849055752) (lf 9298140892434703007788) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124061) (lf 1157536166049300518) (lf 4094124061) (lf 4094124061)) (node (lf 14967070927) (lf 9002893903664964468772) (lf 14967070927) (lf 14967070927)) (lf 3260709)) (node (node (lf 10478020867438799962124) (lf 8043699252721969889338) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1026937276964839556) (lf 9076491713382424199176) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 9150634525732254580904) (lf 3244397)) (node (node (lf 1035927981531652230) (lf 9298140914424935563348) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8117504253868195217548) (lf 909805195020648462) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104933028053) (lf 9298275985030361579536))) (node (node (node (lf 7379454317793767399558) (lf 9371729708147047514152) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11363716799950966136868) (lf 141297579147286) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14564368585) (lf 1062977062656868374) (lf 14564368585) (lf 14564368585)) (lf 2105597)) (node (node (lf 14295670937) (lf 9371864819434403758126) (lf 14295670937) (lf 14295670937)) (node (lf 12819325103) (lf 1157552661139882058) (lf 12819325103) (lf 12819325103)) (node (lf 2105567) (lf 9076707902657212792870) (lf 2105567) (lf 2105567)) (lf 3359035)) (node (node (lf 86441664369572614550798350) (lf 8855355999663247949896) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 57729259970569) (lf 9002956938666584981512) (lf 57729259970569) (lf 57729259970569)) (lf 130307900154029) (lf 3228021)) (node (node (lf 128104447402121) (lf 9372063002007264231514) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436448841) (lf 7748371179367729233934) (lf 5436448841) (lf 5436448841)) (lf 65428660084791) (lf 6346391615862070296604))) (node (node (node (lf 112711552835717) (lf 9150485872852442087464) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 141303753916438) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 7748380193164053757978) (lf 120410684874907) (lf 120410684874907)) (lf 3211529)) (node (node (lf 47832447000599) (lf 9298239972726016966702) (lf 47832447000599) (lf 47832447000599)) (node (lf 2105535) (lf 6124949611188743929864) (lf 2105535) (lf 2105535)) (node (lf 15705358564) (lf 9076743951245441122378) (lf 15705358564) (lf 15705358564)) (lf 3490121)) (node (node (lf 29140078370853) (lf 9372081006510169096264) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443753096) (lf 1107962482066112524) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 201219084517454) (lf 3244411)) (node (node (lf 1417261) (lf 141296371154952) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 8560199055398266290190) (lf 6107603027) (lf 6107603027)) (lf 66528440393833) (lf 9298140883638609985564)))) (node (node (node (node (lf 1122439) (lf 9371765731446508404766) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 1157532865769537548) (lf 11879702695) (lf 11879702695)) (node (lf 14295916741) (lf 1107970178647539734) (lf 14295916741) (lf 14295916741)) (lf 8389353531)) (node (node (lf 96217938911367) (lf 9298275998224501112872) (lf 96217938911367) (lf 96217938911367)) (node (lf 16711622837) (lf 1157516374705487908) (lf 16711622837) (lf 16711622837)) (node (lf 16980353237) (lf 9076843004048964386842) (lf 16980353237) (lf 16980353237)) (lf 3473689)) (node (node (lf 50031738740763) (lf 9150548930943806783542) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840344261) (lf 909801896485765128) (lf 125907840344261) (lf 125907840344261)) (lf 66528037642281) (lf 3162467)) (node (node (lf 161631296618535) (lf 8855401038958056620110) (lf 161631296618535) (lf 161631296618535)) (node (lf 59928551661581) (lf 9002893890470824935436) (lf 59928551661581) (lf 59928551661581)) (lf 2007157) (lf 7896026197850478526480))) (node (node (node (lf 110512261111943) (lf 9371927861033094037534) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879686313) (lf 1157532865903755278) (lf 11879686313) (lf 11879686313)) (node (lf 1108007568621101266) (lf 909834881834975254) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 2089087)) (node (node (lf 6493974569610265067656) (lf 9372080991117006307372) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8389107741) (lf 1157552658723962918) (lf 8389107741) (lf 8389107741)) (node (lf 17114587351) (lf 9002920925262728740900) (lf 17114587351) (lf 17114587351)) (lf 3211559)) (node (node (lf 10478164998020239958028) (lf 8043735281518988918842) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 15503909065) (lf 9002749773083725561864) (lf 15503909065) (lf 15503909065)) (lf 1941739) (lf 3211631)) (node (node (lf 57727649128487) (lf 9372026969911710318676) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465227) (lf 1098956382188781582) (lf 5436465227) (lf 5436465227)) (lf 1135043461982748884) (lf 6198817661073102192664))) (node (node (node (lf 42333143965709) (lf 8855256902879259574312) (lf 42333143965709) (lf 42333143965709)) (node (lf 1515701) (lf 141298384551958) (lf 1515701) (lf 1515701)) (node (lf 14564270233) (lf 1108015258624950294) (lf 14564270233) (lf 14564270233)) (lf 3219847)) (node (node (lf 14295670917) (lf 8855364992568851546158) (lf 14295670917) (lf 14295670917)) (node (lf 12819292319) (lf 1157552661676752978) (lf 12819292319) (lf 12819292319)) (node (lf 2105565) (lf 9076743931454231822374) (lf 2105565) (lf 2105565)) (lf 3473729)) (node (node (lf 8191210140627843104910) (lf 9150512912042392404040) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14027399365) (lf 7748272099076415275020) (lf 14027399365) (lf 14027399365)) (lf 130307497500845) (lf 3252619)) (node (node (lf 8560118009301034123428) (lf 9372081028500401651824) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7583965201) (lf 9076536752677232869390) (lf 7583965201) (lf 7583965201)) (lf 13798705064518622036022) (lf 9371657643955939688476))) (node (node (node (lf 918828891648401540) (lf 9371864816135868874792) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135802102669479) (lf 747686059164614682) (lf 135802102669479) (lf 135802102669479)) (node (lf 999920078253801626) (lf 9076545766473557393434) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244301)) (node (node (lf 1253401) (lf 9371765743541136310324) (lf 1253401) (lf 1253401)) (node (lf 2105533) (lf 8707493781512778776584) (lf 2105533) (lf 2105533)) (node (lf 15638241445) (lf 9076843034835289964626) (lf 15638241445) (lf 15638241445)) (lf 3244363)) (node (node (lf 160532187643941) (lf 9150512914241415659596) (lf 160532187643941) (lf 160532187643941)) (node (lf 181425459003467) (lf 8559982881516640485388) (lf 181425459003467) (lf 181425459003467)) (lf 1974385) (lf 3383707)) (node (node (lf 59926403915789) (lf 1157536164036034568) (lf 59926403915789) (lf 59926403915789)) (node (lf 119861130461395) (lf 8560235084195285319694) (lf 119861130461395) (lf 119861130461395)) (lf 113643749955258445145505848) (lf 9372080982320913285148))))) (node (node (node (node (node (lf 1122437) (lf 9150341752166807830558) (lf 1122437) (lf 1122437)) (node (lf 11611185293) (lf 1157559253780561928) (lf 11611185293) (lf 11611185293)) (node (lf 64327135158341) (lf 9076842997451894620174) (lf 64327135158341) (lf 64327135158341)) (lf 136905641238745)) (node (node (lf 25840603766799) (lf 8855392010868080934952) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639543) (lf 945844442769276954) (lf 8120639543) (lf 8120639543)) (node (lf 6241820749) (lf 9076680874462378754074) (lf 6241820749) (lf 6241820749)) (lf 3244303)) (node (node (lf 14563877001) (lf 9372080995515052818484) (lf 14563877001) (lf 14563877001)) (node (lf 2105521) (lf 6124958618387998687240) (lf 2105521) (lf 2105521)) (lf 16443547813) (lf 3391829)) (node (node (lf 99517145063557) (lf 9298122895628379537484) (lf 99517145063557) (lf 99517145063557)) (node (lf 119860593524939) (lf 7748371178268217606156) (lf 119860593524939) (lf 119860593524939)) (lf 132507057856721) (lf 6641530507245635469328))) (node (node (node (lf 22541666230281) (lf 9150485867354883948574) (lf 22541666230281) (lf 22541666230281)) (node (lf 855780697969049742) (lf 1157552656979132428) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16443416773) (lf 1044925280483049494) (lf 16443416773) (lf 16443416773)) (lf 1702429936029745210)) (node (node (lf 927837190414786694) (lf 9371765739143089799212) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1414164371881811994) (lf 1157540563961659428) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 8523604059) (lf 7453232293481722200100) (lf 8523604059) (lf 8523604059)) (lf 3490077)) (node (node (lf 120409073901723) (lf 9372026953419035902006) (lf 120409073901723) (lf 120409073901723)) (node (lf 125908377247941) (lf 6125012661583527231496) (lf 125908377247941) (lf 125908377247941)) (lf 1621361843598065704) (lf 3342691)) (node (node (lf 127005875314855) (lf 9371927887421373104206) (lf 127005875314855) (lf 127005875314855)) (node (lf 130305886871749) (lf 9076743917160580661260) (lf 130305886871749) (lf 130305886871749)) (lf 68727597867061) (lf 9150485859658302554128))) (node (node (node (lf 110511187435657) (lf 7379481348182792060968) (lf 110511187435657) (lf 110511187435657)) (node (lf 12550856885) (lf 1044923633766301710) (lf 12550856885) (lf 12550856885)) (node (lf 8120901705) (lf 1044946171204288534) (lf 8120901705) (lf 8120901705)) (lf 1153061708849987774)) (node (node (lf 679959) (lf 9150485876150976970798) (lf 679959) (lf 679959)) (node (lf 12685058221) (lf 1157536168062566468) (lf 12685058221) (lf 12685058221)) (node (lf 761937) (lf 7453367402570055188518) (lf 761937) (lf 761937)) (lf 3424553)) (node (node (lf 8117414157133615939724) (lf 9298140900131284402234) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15503908999) (lf 7748515291257270468616) (lf 15503908999) (lf 15503908999)) (lf 62129722466349) (lf 3375473)) (node (node (lf 89464347826477860678565896) (lf 9298239994716249522262) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912858300559) (lf 7748326143371455447054) (lf 114912858300559) (lf 114912858300559)) (lf 9298276040562678857908) (lf 8855193843688383250456))) (node (node (node (lf 1207006484530069517) (lf 8855274917277769089064) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1482917) (lf 115459526115350) (lf 1482917) (lf 1482917)) (node (lf 6107586587) (lf 7748371185964799000602) (lf 6107586587) (lf 6107586587)) (lf 3416479)) (node (node (lf 116560313417860) (lf 9298113871936450363438) (lf 116560313417860) (lf 116560313417860)) (node (lf 499761) (lf 1157559260223012968) (lf 499761) (lf 499761)) (node (lf 2105553) (lf 8560235113882099269700) (lf 2105553) (lf 2105553)) (lf 3195205)) (node (node (lf 270361) (lf 8855419050058031251528) (lf 270361) (lf 270361)) (node (lf 14027399305) (lf 747674506507763724) (lf 14027399305) (lf 14027399305)) (lf 9298240007368015970476) (lf 3449251)) (node (node (lf 12550791341) (lf 141300800765985) (lf 12550791341) (lf 12550791341)) (node (lf 14027432137) (lf 9002758783581515202574) (lf 14027432137) (lf 14027432137)) (lf 140204310192311) (lf 9371783744745506291740)))) (node (node (node (node (lf 11074117765) (lf 8855220868584682405918) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 141296639590412) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530437) (lf 738675003700232214) (lf 119311307530437) (lf 119311307530437)) (lf 9445854497302006923448)) (node (node (lf 1216014782356914191) (lf 8855419032465845207080) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 8120639513) (lf 1062938033081122842) (lf 8120639513) (lf 8120639513)) (node (lf 6241755165) (lf 9076707896060143026202) (lf 6241755165) (lf 6241755165)) (lf 3440913)) (node (node (lf 32437673631771) (lf 9371864823832450269238) (lf 32437673631771) (lf 32437673631771)) (node (lf 46734412161093) (lf 8559928836122088685576) (lf 46734412161093) (lf 46734412161093)) (lf 1908967) (lf 3375457)) (node (node (lf 810742502202318980) (lf 9150666036628746534988) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1679437) (lf 7748380185467472363532) (lf 1679437) (lf 1679437)) (lf 1153054011328954544) (lf 6346391609265000529936))) (node (node (node (lf 1188989886728896521) (lf 8043708244528061857822) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3288670225) (lf 88520215674894) (lf 3288670225) (lf 3288670225)) (node (lf 65426781003799) (lf 882796790993436694) (lf 65426781003799) (lf 65426781003799)) (lf 8389500989)) (node (node (lf 44531361882121) (lf 9371864818334892130348) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564859) (lf 1157559255659610148) (lf 1564859) (lf 1564859)) (node (lf 8523604047) (lf 7748515306650433257508) (lf 8523604047) (lf 8523604047)) (lf 3178789)) (node (node (lf 119859250954395) (lf 9150485882748046737466) (lf 119859250954395) (lf 119859250954395)) (node (lf 954875284611965060) (lf 8559982879317617229832) (lf 954875284611965060) (lf 954875284611965060)) (lf 9150666052579048063176) (lf 3342697)) (node (node (lf 1035927981531660455) (lf 9298276019115222040654) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 130305886871693) (lf 738668406630432782) (lf 130305886871693) (lf 130305886871693)) (lf 13724936103172250681396) (lf 9371873810140984098832))) (node (node (node (lf 7379382255801213173892) (lf 8855220874082240544808) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1523894) (lf 1157559254183215118) (lf 1523894) (lf 1523894)) (node (lf 14564384969) (lf 1062964968028782614) (lf 14564384969) (lf 14564384969)) (lf 1056889)) (node (node (lf 14295474329) (lf 8855355985369596788782) (lf 14295474329) (lf 14295474329)) (node (lf 4228243487) (lf 1157559257807093828) (lf 4228243487) (lf 4228243487)) (node (lf 1827037) (lf 9076680881059448520742) (lf 1827037) (lf 1827037)) (lf 3391789)) (node (node (lf 34636696838159) (lf 9298276008120105762874) (lf 34636696838159) (lf 34636696838159)) (node (lf 126458200129670) (lf 9076707886164538376200) (lf 126458200129670) (lf 126458200129670)) (lf 1639371844329504812) (lf 3482023)) (node (node (lf 128104984289447) (lf 9298239996915272777818) (lf 128104984289447) (lf 128104984289447)) (node (lf 122609439694991) (lf 6125057700878335901710) (lf 122609439694991) (lf 122609439694991)) (lf 69827109511223) (lf 9371864807339775852568))) (node (node (node (lf 112710479126669) (lf 7600959370658021179432) (lf 112710479126669) (lf 112710479126669)) (node (lf 16443187381) (lf 141303082745878) (lf 16443187381) (lf 16443187381)) (node (lf 121510733373595) (lf 9076536759274302636058) (lf 121510733373595) (lf 121510733373595)) (lf 3547567)) (node (node (lf 5838675991) (lf 9371909855430677545006) (lf 5838675991) (lf 5838675991)) (node (lf 1564857) (lf 1157560360539963508) (lf 1564857) (lf 1564857)) (node (lf 1892581) (lf 8560235117180634153034) (lf 1892581) (lf 1892581)) (lf 3342661)) (node (node (lf 1319065) (lf 9372026963314640552008) (lf 1319065) (lf 1319065)) (node (lf 128107132035269) (lf 1044912086343401484) (lf 128107132035269) (lf 128107132035269)) (lf 8523751471) (lf 3187075)) (node (node (lf 15704899756) (lf 1157502079175065608) (lf 15704899756) (lf 15704899756)) (node (lf 14027399313) (lf 9002893891570336563214) (lf 14027399313) (lf 14027399313)) (lf 1117028512710705334) (lf 8855401011470265925660)))) (node (node (node (node (lf 13221798021) (lf 7896026205547059920926) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 1157515273583230988) (lf 3288719399) (lf 3288719399)) (node (lf 134705007206611) (lf 945840589646282774) (lf 134705007206611) (lf 134705007206611)) (lf 8523849787)) (node (node (lf 96216999387271) (lf 9150666016837537234984) (lf 96216999387271) (lf 96216999387271)) (node (lf 16711622839) (lf 1107974029354909722) (lf 16711622839) (lf 16711622839)) (node (lf 16980353243) (lf 9076743924857162055706) (lf 16980353243) (lf 16980353243)) (lf 3375385)) (node (node (lf 50031738724379) (lf 9371873831031705026614) (lf 50031738724379) (lf 50031738724379)) (node (lf 178126521434181) (lf 693629111150755848) (lf 178126521434181) (lf 178126521434181)) (lf 1892519) (lf 3490145)) (node (node (lf 1026919682631049348) (lf 9372062994310682837068) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535388872717) (lf 9076545758776975998988) (lf 44535388872717) (lf 44535388872717)) (lf 974963) (lf 7895963147455695224848))) (node (node (node (lf 110510650499207) (lf 8855419026968287068190) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879702697) (lf 1157515273717448718) (lf 11879702697) (lf 11879702697)) (node (lf 135804250415315) (lf 1062940778772611094) (lf 135804250415315) (lf 135804250415315)) (lf 1153060609204256956)) (node (node (lf 79724190736521) (lf 9150666019036560490540) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107765) (lf 945847192018108454) (lf 8389107765) (lf 8389107765)) (node (lf 17114587355) (lf 9076680879959936892964) (lf 17114587355) (lf 17114587355)) (lf 3309861)) (node (node (lf 10478164982626875817996) (lf 9298077849736501100602) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14430101705) (lf 7231862342004387381256) (lf 14430101705) (lf 14430101705)) (lf 9150666052579047833768) (lf 3309933)) (node (node (lf 1384489) (lf 9371927890719907987540) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132620) (lf 945833992576483342) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104933028021) (lf 9372062961325334003728))) (node (node (node (lf 7379454317793767399556) (lf 7379517376979811090472) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1387172460931514421) (lf 90170758299670) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 16711885013) (lf 1099005860212703254) (lf 16711885013) (lf 16711885013)) (lf 2105593)) (node (node (lf 12147990661) (lf 7822347324439237607470) (lf 12147990661) (lf 12147990661)) (node (lf 12819325087) (lf 1157554860163170378) (lf 12819325087) (lf 12819325087)) (node (lf 1826977) (lf 8560235097389424853030) (lf 1826977) (lf 1826977)) (lf 3350935)) (node (node (lf 105014032031887) (lf 9298077857433082495048) (lf 105014032031887) (lf 105014032031887)) (node (lf 12101532535098593321028) (lf 9076743914961557405704) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 139104396091597) (lf 3277173)) (node (node (lf 97318121808009) (lf 9372081016405773746266) (lf 97318121808009) (lf 97318121808009)) (node (lf 7583965261) (lf 8560027918612425900046) (lf 7583965261) (lf 7583965261)) (lf 69826975031351) (lf 6862900449926877265948))) (node (node (node (lf 112711552966797) (lf 9371846801737359360040) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 738675003700289562) (lf 65424633159703) (lf 65424633159703)) (node (lf 999920078253867210) (lf 8560036932408750424090) (lf 999920078253867210) (lf 999920078253867210)) (lf 3293449)) (node (node (lf 3691241495) (lf 9298276001523035996206) (lf 3691241495) (lf 3691241495)) (node (lf 1548473) (lf 7231754255613330292744) (lf 1548473) (lf 1548473)) (node (lf 15906709733) (lf 9076843030437243453514) (lf 15906709733) (lf 15906709733)) (lf 3539273)) (node (node (lf 1315079681447624741) (lf 7822347340931912024140) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1663051) (lf 6051225687487578062860) (lf 1663051) (lf 1663051)) (lf 201219084517422) (lf 3391869)) (node (node (lf 26941055082509) (lf 725164211529007112) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 8707773007988211138574) (lf 6107619411) (lf 6107619411)) (lf 66528440393785) (lf 9371927859933582409756)))) (node (node (node (node (lf 11208351879) (lf 8043618172535514284062) (lf 11208351879) (lf 11208351879)) (node (lf 11879702671) (lf 1157536164304470028) (lf 11879702671) (lf 11879702671)) (node (lf 16443416787) (lf 747687700647411734) (lf 16443416787) (lf 16443416787)) (lf 8523767899)) (node (node (lf 113810124955783) (lf 9372062974519473537064) (lf 113810124955783) (lf 113810124955783)) (node (lf 16711622825) (lf 882795697723179044) (lf 16711622825) (lf 16711622825)) (node (lf 14832803997) (lf 9003074042152501477402) (lf 14832803997) (lf 14832803997)) (lf 3490073)) (node (node (lf 6107389979) (lf 9371909859828724056118) (lf 6107389979) (lf 6107389979)) (node (lf 112713432342661) (lf 945830694041600008) (lf 112713432342661) (lf 112713432342661)) (lf 62129453998121) (lf 3195235)) (node (node (lf 161631833489447) (lf 9150548944137946316878) (lf 161631833489447) (lf 161631833489447)) (node (lf 114912724082885) (lf 9076680866765797359628) (lf 114912724082885) (lf 114912724082885)) (lf 68727597867123) (lf 9150404794865009737744))) (node (node (node (lf 84122371432581) (lf 9298239963929923944478) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879686289) (lf 909805195020738574) (lf 11879686289) (lf 11879686289)) (node (lf 8120901719) (lf 945863679390810134) (lf 8120901719) (lf 8120901719)) (lf 1040503)) (node (node (lf 7674638256168252850316) (lf 7896026214343152943150) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107381) (lf 1157554857747251238) (lf 12685107381) (lf 12685107381)) (node (lf 14967038111) (lf 9076707901557701165092) (lf 14967038111) (lf 14967038111)) (lf 3227943)) (node (node (lf 10537361549) (lf 8855392020763685584954) (lf 10537361549) (lf 10537361549)) (node (lf 14430052487) (lf 7231871349203642138632) (lf 14430052487) (lf 14430052487)) (lf 1925323) (lf 3244399)) (node (node (lf 57728185999399) (lf 9372062998708729348180) (lf 57728185999399) (lf 57728185999399)) (node (lf 6375989323) (lf 1107963581577740302) (lf 6375989323) (lf 6375989323)) (lf 1135043461982748852) (lf 7526983234382605828120))) (node (node (node (lf 42334217707533) (lf 9150404808059149271080) (lf 42334217707533) (lf 42334217707533)) (node (lf 16443187381) (lf 107762944606230) (lf 16443187381) (lf 16443187381)) (node (lf 16711884953) (lf 1108019656671526934) (lf 16711884953) (lf 16711884953)) (lf 3252619)) (node (node (lf 98966516727940) (lf 9150512897748741242926) (lf 98966516727940) (lf 98966516727940)) (node (lf 17114325175) (lf 1157554860700041298) (lf 17114325175) (lf 17114325175)) (node (lf 1810593) (lf 8707908129171172032550) (lf 1810593) (lf 1810593)) (lf 3506497)) (node (node (lf 999903581619609742) (lf 8043735289215570313288) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14564270277) (lf 8707502790911056789516) (lf 14564270277) (lf 14564270277)) (lf 139104127393965) (lf 3277175)) (node (node (lf 8560081976655523119240) (lf 9372081032898448162936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14027448525) (lf 7453232281387094294542) (lf 14027448525) (lf 14027448525)) (lf 13798732086116386258998) (lf 7379454319987958022172))) (node (node (node (lf 918828892453732493) (lf 7896134297435675148328) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819292327) (lf 882794047985975322) (lf 12819292327) (lf 12819292327)) (node (lf 990912328639266970) (lf 7453367395972985421850) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293453)) (node (node (lf 10330573028833030774806) (lf 8855355988668131672116) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1515697) (lf 9002641686692668473352) (lf 1515697) (lf 1515697)) (node (lf 16443613413) (lf 9003074072938827055186) (lf 16443613413) (lf 16443613413)) (lf 3293515)) (node (node (lf 160532187676709) (lf 9298086866831360507980) (lf 160532187676709) (lf 160532187676709)) (node (lf 181425459019851) (lf 8707556834106585333772) (lf 181425459019851) (lf 181425459019851)) (lf 7584194665) (lf 5756068777307456864272)) (node (node (lf 11068532865974057410572) (lf 945844441561317384) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14363033811) (lf 8707809036785230168078) (lf 14363033811) (lf 14363033811)) (lf 113643749955257345633878072) (lf 6715371534432717832222))))))
set_option maxRecDepth 524288 in
private def p27643 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33448c88fd0912372e15b86328ee30a3c14587cb019a23f2265c2bd092217fc31987630ef21dda0bbc6530cae24a40bb8861051a0fcc32c86550a7a15842b18ddf1256192c6e589190ee2376c6f185ff0b4e23f42658de51ba21e840138de781aa1f2a6e8c4e706120c1c6e84de58cb2195c50186c78a1e14c2265c6530cb2249c118865712520a346ef85410c9600940e386c70d9219a4335874b0d3a161426583db07ba040c48687a1008e1f2a6f1c6530cae24a429e843f088e247c486833d09e9376e3298659124e08c432b8929051a195429e85610ac6377c2a0864b09ce0c2418387650ed219a4335874b0d9216140e383dd004a1e846e8c0710185372e2d28443091217fc2058d9f0ec51dc60bb86590caa14f42b0838f0ac607d46ef86530cae24a449589190ee2107c20e8ae71596169c330c66106311dc632989190cae24a41c7865512561964298850d0a720d4c18d877104a2169c2df8dd08ee31af469f8acf1ade1c7432d86af02fd1af618886618dde085e6ae817e82ef196432a853d0ac20e3c2b181f51bbe195c0db82170b7a16fc27a8405083609440c0824f054605e4288850d02ee1982331cd6b033d198654e8661156105de0bb86af0d6e196c33186bb0dda0c640cf8ab28d731adc332c70d0dd9085e32986571252376c48684470cb2249c1ed81b70caa14f42b0838f0ac607d46ef892b042e23f40c084f5049e0a8c35e85a51232107406a87cb0ee205e65558acb02f21ae433283188ee31954329865712520a3c0b3853d0cb2158c6ef8541124e192c18185111b7a0094081869b0cd21d2c2c282291b951af657385110a1a2b045778661833e165c35e86c10cba19843b8875f0c4e177c6e3c4610856100a10bc6530cae24a448684470cb2249c1ed86550a7a15842b18ddf0a8224ac325830705ea169c15b828b15ce17fc29785110ec61d9456086670cd21ddc3a586330b0a124410b82330fc2230c3d08077044e025c6e34ddb8a7a376c6eec52909e9376e329853d0cb219542b18ddb1bbe195c494892b15ce169c6ee88fc9bb713d42948dda9bc3145c27a4ddf8ca6196449386571252146c486851d10c2146429e84e709c6092c6ee85011bb20dd26eec6590caa0c1c1818563030237640f24ddb8cae1954183830309ea16fc28b818103b9376601e8045808a000a6ebc4270b7937561ba81e5121a00b44304dd3892204f26e8caef159e165c6e7c3151b9b13b4372876f0e39371e329830706060bf417a8003000e371c6cd87ca9b97079c4614dc9856609226e3ca2b0ca6139c18483070606001c0098a070186371c3d0802710c2076c1118dac9b8f293c32984e706120c1c50380c1015a1e8269cc5071a71371656f80c714dd370e0648a909a670e4c6994dc189ce138c008800506e919ce3b786729b7f196432a853d0ac136f611e818103b51296327843f094a13320aec2f509aa05726ddc6d104b136e60b682c305a60c2a6d7c4fd0329287625a8db51b5d286e50d8a1d061536de18d849b076936d62498495066936ce36c82ea9b6315fc2bc4daf87c20d7c2754dad83b607946d5c511036936a60c081e49b4f0cec0014da58cde1c6a6d1c6690ec9368626686a10ef21c42367c7790d9d128e0b684a300ee051a6cfc7790e0d1c5e33687170999367601181e2953f2a8454f830a942f13ec1994a15942e28541854d9b82de3634271830a9b3304f412c86a30ece1b4a6cbc2c7047a0c2a6cac5030a120eca6c9c45507ce0c6c1ba4d918046000a22cc4591b19363e13380de88bb05bc22e81089b1b05bc08446858d0a1dcc37d4d5189da35440ce4d87857a361a6c5c0930d7e1a1e3ae86869b1314fc1c64d878c9a1244175813d0db236163bc86a09b070bac3a6874f0db9360620e84009aff1d743ba4d7d86c20d226bdc20700f135e6133826b171535de28384f48e631dbc3984d758cb61cc42a54d7384e6065a6b8c6590caa194c4d9856f1355228e32a88a311a535be2c984ec90d30c1c17e80170022084a433c4e706120c1c03880be90c7196432b886910c6146c4334d6d833a05f46b5cd450d75271632c86571389199633286ee9ad319943624d678ee61a126b2c1b7038206ec5048ab10012064a6b1c0130005358632c86570a3e148449249c58a3e14844e24d5f8016345269bcd3709d91bf63ae86fc9abb199435c4d4f8cb219546a74d578cb219546ab4d5b81ba000a382c70d0e09356602f8a288e071d043814d578412158a6aac3610a5d354e2768d518d7a1dcc38f4d4f874e15826a6c1bb02f9352e10d81a09a9300440014d47883616f26a2c76f0d5d19e63b786789a8734bc1be4d419a1a1bf269fc6570caa107c2de4d3d8bae23e269dc5d1136134e632b865504d216fa69bc7250dfe0dfa451c6590caa22944514d35872234ce1be8d239a460c5237fc70d0dfd34c655181bb15a934be37f84ed0cc61c92696caaf03762b9a695c65b0dca0c5a694c6590cae194c44f88970ade2142693c021000534961be83191a471be4690c76f0dc9347e32b8653087617a2452c6590caa151c2a488f4914722942a188a29a3b09dc0cf4d1b8cae195468cc26b0b7d345e0028d158032000a689c3910631197e32f8d118e4213b2687c5470a92273a686c75d0e41342e3b986bc9a130a0428a85ea9a0f0c1c18181a303b9) (q (ReplayFast.packedGroup 6 0x5e62e386530cb2249c32b89290116243428d83db0caa24ac325859d02f213e42df8919114e08b42a282bb0b0a1d2433387770c66124406d87e0923305e427c86570caa1964045852f0b7e144429c859d0b8e05dc329830706060bf46de8181004a084c6f3891780b2194c32c89270cae24a4045890d0a36111c1ed864b051e17fc3b286690d92059c34787e100da1e8411980b48d9301643298659124e195c494808b121a146c22386551256192c2658dd90a861e84038890e82f316742e384050ca6196449386571252022c486851b088e05dc32a892b09ce137457285450a86229c48786c90772016403880770f421f846ec828d0516218447e818102f11b2621385c78ca6196449386571252022c486851b0caa24ac48c85a50b8e00541998a170a0a2b9a2e3c6550ca624ac32b89291232169432c89270116243428d817709ce138c26e83030b8e243c1dc80590d920c4c5758545114e01c403a80770f421f846f4828d051e21843e58003103b00e46c646c989ba139c0bb86530caa24ac32c8927011624342e3890f0772016432b89290a360c1c1818ae50a8a229c038807500ee1e843f08de9051a0a3c14588610f9623f40c081e50072000a2e3c543061e2b32045c1770ca6195c4948659124e195449584e709c61b24012808b121e150c2e389190b4a2bac32e8ddf06e9197632b86550a0a16f22e3c6530cb2249c32a892b0116243c2a186c9004a05dc2738309060e171c32e80c314521e8402e800301b21f8232ec00d0006171e3298659124e1954495808b121e150c364802502ee1354184830706060bf417a8021067e057c6cd8a6f123e207407987ca81171b2401281770ca6139c26e8309060e0c0c17e82f5011621842e3831b0772003400180210182366c3d080270f95171e3298659124e022c43086c9004a195449584e30606171c2a288a71ba21e840138dea8b8f1954329892b0cae24a448c85a50cb2249c04588610a3a05dc5728aeb062713e4189408b8d9200940bb86570caa139c27183070606248c6c88aeb011614641ba81e506360c7413985c68117248c0bb8d9115d6139c26e8ae50a560c4c18d808b07710c4e32b86550b79022e0bb8923036e0e3c1a9840506362b3418986e50dce196c32e86bb0cea022c0cdc00d0005022e364835302ee194c0108023067600bc5268abf122e022c0cd4d918d9200940bb86530cae24a432a892b09ce13741848307060616942d3891911fa0c6c06d83b9001a000c0108023018236f403c49238d9200940bb86530cae24a432c89270caa24ac27384e309ba0c0c2a28de5114e37443d0892307720dd402c807500ee14643f08def1bb2169c47e8d911b7937be3298657125210fc48f8ded867e000a6ecc6550ca624ac15e84910cb2249c1ee823302d2195c494864b061237626f4c6550ca624ac15e84910cb2249c1ee823302d2195c494864b061216942218dd98bfe1d8c3b286670cd21a843478713027602c4266810b029a02140ae881c9247194c32a892b1bca195c494864b061a0c6c48c85a50886122449185190bfe1d8c33387070819248e32a865312560c6c48c86571252169418e8659124e1b240128545114e0c1c18181e50302171c2bf8ae68d9305dc32986571252196449386551256139c271830706061b2428c851d10c2248c502837503ca15142a18509114e243c0c0831b11fa171c2d38a069247194c32c89270cae24a4364851d1bb221820a9c6550ca624ac32584d506120bd424882bd099a04ec17581530216056c40e46c982ee194c32c89270caa24ac27384dd1bd215142a188a7121e379436489230772016403880770f421f840b4823309220af4174868d0cce1a8409e4de58ca6195c49484e306060a3c6f28deb9b1a1f2a364c6530cae24a448c8655125616943648a03140e377e27c85bc8d93194c32b89291232110c32a892b0b4a192c2ff87690cd61b243b286690d1e19644938de90a86243c2a288a702ee139c26e830705fa377c17483b904260c741b9817315ce071c2e3818110c10ba602c80710f4205a41744de982ee28141b68ae49bcb0a34147886100961f2a6efc2310466218402487a09bab138c1818d8c924705dc3298659124e1954495831b121e150c502837315c90ba61ee80b482ef194c32b89290caa24ac6ef817709ee13fc57385a50b4e246447e80dd05d2280c378c01d00050ba632986551256195c494817709ee377c27f8ae70b4a24642d388fd0a02138c06a87cb0a06139c1838303004a37520bbc53d0ca6195c49486590caa138c26e856102ee0ba422184470896246448687cb063610a406a85be85d305dc32c86550a7a15846ef86530cae24a449584e309ba1354174859d0b4a169c48c88fd0852035406d830d074e0c6c3e587e1121a059c24882bd0de2199c3508139021611e44918ddb88ce1dc62348ad28de3194c32c892707b61bc41ab42e99bbe150432986571252196449386551256192c2738309060e1dc43f0816509220af4265863305d20a3414787770ef621843e586670cda1d243538585027a0f6c1ee8059121a1e8402580c28ee3196432a853d0ac2158c6ef85410ca6195c49489270c961dc42ff87630eca1dac33386690cda1ddc3a5869f1bb61f2c0b38103004a37443d08de384660f742c24ddb8caa194c495864b019e) (ReplayFast.packedGroup 6 0x1514514805b015a1fac5268147044607b409080a282eb009412a818d0ca619544cc86591326139c184830705fa003410980c3115e1eac2a28aad145205d402d890101ae1faa2fcc2550cae194c4cb86591326218443e851d155606342fc82fd060e084c26a830905ea0034001890d021623f455e81b914060064461490d84aa06342fc865305fa0c1c109800d0006195c4cb86591326218443e851d09aa0c2417a8a8d027e0acc03d8129012a057a47ec6570ca6265c32c899310c221f428e8a8d09aa0c2417a801f118729ac0ad8a49029220b2453c0271405218612a818d0bf21f8617e830704261f2e18181e503ba1e8600d8749800a000a2fcc255031a194c32b89970caa266432c8993060e0c0c457854515ca146c28e895910fa09ce01e804503c9095613386570ca6265c32c899304e621f428e8255001e19544cc8901032a169c28384fd15cd09ce12a800f0ca6195c4cb8655133209cc2d385a51202260c0c080db010109ce12a800f00b205cc32b8653132e19544cc82730f5617e43f5808109220af40c08901051605946cc45f984aa003c0c686530caa266432c899300da22bc2a28aeb0a53141c6b94273831a194c32a89990cb2264c2948181115e15141398aea8a531964329899307ba08cc0b4825500b205cc32b89970caa26643258901056e0a2c29487cf04b21b4436986670cd21a3436c86a301620bac2fc8dd30fd517e604286570caa194c184813f019e05742e0882d02962a52294c6570ca6265c225828b0caa266415b865913260f74119816904aa01640b9864b09aa0c2417a82590da2199c34686990db202c407f82eb010a053c0af882c84ab05cc32b8653132e19644c982550a3614744ac887d0a521eac2fc81690e92060c0c081851202195c3298997051619544cc82b70cb2264c28e887d0a3625640c682590da2199c34c87a1004a012c3e7844b02051e8628c84e709c60dd419a84270afe2baa01ec307060600f46ce47498bf2194c32c8993031a19544cc88af0a8a2bac28382730026065a2fcc6530cae265c32c899304aa146c4ac851d10fa14a43d5818d0caa26642d385a51202260c0c08187115e020c06d87ea8a53139c18483070092030a12ac65304aa099c48041cd89fa196432b8511039a14c212ac6570caa09443a484fd0b7e194c32a89990cae265c14582b70b4e09443a484fd02e6192c12a86d10cce1d8c2ff85f9088e25642cb801309da0654294871d0cb61b9432b8653132e19544cc85a70e9213f432c852f06a60c541b08ace8e930634329865513322b9469c86cd8c562b9a364c4ed1a820dea0c6c18d0d7b13fc6df418d8d9a094432a865905d207d43298657132e26644c984e309ba06342d289830d9236fc27784f70a0210a43a485f50a36347c56886bd15611d26555866115951b2632a865904120ba20c6c6cd0caa196417486530cae265c4c986c90302063443e85610a3a13cc2988ae68d9b195432c82e90ca6195c4cb8999132624042b585a704121b2632a865905d207d45578dbf09ee14045738acf0a3614742e3c315038f1ae40bd40b5816a071c347456b8cae195427f85be8acf195c32989970caa26642d385a51202260c06d80d50fd61f3c0b28491057a04f4225828f020614e635087790d3114de00f80c086b724e430e898c85d315ac2788566810704cc0fa854500b6020c514422984ee27d20bcc53909de14da0bbc6590caa13cc28b856315da09dc55f41538e9e1bca00bc01700160792080c307060607740f180091a29022e32c86570caa194c325892b124e24a4045890d07b6111c28d86c90f96059c1478101114e08b42a285850e9619a434d810302a6016432986c90f96022c48684e706120c1c012802901861e820a9c6530cb2249c045890d07b6195c494851b0caa24ac08088a70a8a192c11685850e9a19ac38a86dd0e9619a434d87490cce1a840bc817715d6169c47e86c90f960a3c0b385c7088e036c07f81530fc1040632986c90f96171c32c89270cae24a4045890d0a3605dc32a892b09ce0c24183830305fa245c2d388fd0202243c2a18ae505d2084c06e80db0452000c03d8025005a0304430801f1b790ba632c8657031a060429c422982ee194c32c89270caa24ac2a18a050cae24a4045890d0a362b9436487cb051e111c1ed864b060e0bd41748585045208c411988c310c21e840ea80b7044d0ba60b3874b038f19a434d81028203194c32b89290d921f2c1478167011624342238659124e0f6c48c81c700b201dc03887e10f4208cc174868d0d1e1a4433386690cd61a8434d86dd0e2a054c08041c79232194c32b89290caa24ac48b85a711fa1b243e5828f0cb2249c045890d0a36111c1ed817709ce137418382fd0772084c186817303020d6c43086f70462071c33786cc922f194c32b89290d921f2c14781790cb2249c045890d0a36111c1ed81770caa24ac32584e709ba2bac2ff85430ed2243c33586f312320d6c48b830d0771246632986c90f96022c4868025005237443d046c98b8e194c32c89270cae24a4045890d0a36111c0bb86551256192c18382fd123e246406a80cf11fa1f8415b828b0bfe1b243b182130cce05cc6dd49198b8e194c32b89290caa2464495491f82f2171c3298659124e195c49481770caa24ac453854515d624662d380d511f9))) (q (q (ReplayFast.packedGroup 6 0xbd46d38021135a27c40af8089108100ce32986570cb2276c01987d1051e112c02c865513ba0c0c17e803d05ce0af415b82bb0ff6241445d813f094601b401a87b307b202d401280271136008c6de403d8ca6195c32c89db00661f44147844b00b219544ee864b061205442638491091212343fd89bd006a04fc06d807700de241445d87b30b4e08ac010815d1082053c2ff8519016a00a4013896f007a226a05ac1670169053e0b387650ed619a4336868f0db61a7c05882eb029e03fa0a8c02102a123f64de80db12090546329865900661f4426a830905ea057c420815111fa03cc48b89c8921f139c26e81751a7e13fc28283b291fb194c32b865913b600cc3e8828f0896059c02c865513ba137426a8a6501fe1a6433386a1027a1fec09f847d14aa11a44e841518ca6196426a82f50612057c420865713b600cc3e8828f0896059c32a89dd0c9605441d48919139203cc51880ff121e1a6434d859d0cce19a447e86db0ff604fc03b806f14aa22ec3d9814b04560baa48cc6530cb2135417a830902be210401987d1122f196432984e706120c1c1a1801d067e26b4060896f0f6600a404489f082a3194c32c84d505ea0c240af884100661f4432b83070606054448780f313920d0c1c484f109e60074011833f04aa14bc0f1490f8ca6195c32c89db00661f44147844b02ce016432a89dd14e603fc2d285a70d3226f4482866701b61a8409e87fa845f1954329865913ba195c4ed85a50b4e26f406a890480670c1c18182fd05ea366c00280590cb2194c32a89dd0cae276c0018039007620b40198019113605e406788410f660a344f48a6b149208bc0a781491b0e2a3409f87fa921b36343e849019b4204ea47ec64b09ce13743508777027a18cc02c88d58a820ee2461c7190d3d1ae628f86b8827b0af409e48af8b4e372a2fcc2770115033e32c8653019e146c2fc40cf8cb2194c067896e914f0c1c1818da890fb14744534713899a1a6c3b3871290ef1014070466b8cd61a42416c4e309aa0c2418182f51b1a00640af481d8efa1aaa32dc6af0cb61fae38e84ec8f9f005419a47ab820614e409e475b8ee61d6a3a6c1cb059d05d60a8809702ea14de003800282eb1d340ba40378cb2195432980370a6e27723a6c4f902a2195c32a87478b7e356c2de4313860e0bf4109803706251af612885be8ad709ac2b5469381861eca0bac151006a1af46ea81748bf3148444d42cf8a0e06520bac307060605d46b181e482eb139c27183750cae19543298255059e150c4ef89750fa6228428d8174859f139c27183750cae194c5728acd140a0d54067897282a300d432984e709c60c1c1818097059e0074349815106ea03342fc802303c609542a18ae5159a281455f81c10db30d5443b45f989fe17e236acad107222b6a067c51d10ed033632b8655019e03342e046b98056280a0a8c151059d1a4e32a865309ce138c1848307060600840608d8d0f721f4c0a8865d8caa194c32b89df0cb2277427384e306ea25d428d8029140518c632b86550ca6277c2e889ca8bf3195c32a85bf01b616f22b3c4cd0bfe368c38945378a8e22f2189c6550ca619644ee84e706120c1c17e80c304261ee445e805f0a8e28a2167c00104d6037c00e8dd484af0a0c12540378cb2194c01b42558cb2195c0bc865313b61f4444d896f0a4205d60168a02806f150c2a488ba806b196432b82550bf205d4041803709f2000c363803500f6054627c86570caa0c4c06d85be812f109c32e40378ca605d432b8997000600dc146856710f900de32c8653132619544cc81510a8a22bc041803700da1eac1ee823302d204fc02c85f90a32195c4cb864b09aa0c2417a85371306110c2d282570bfe2a5448087650ed60334334866d0f9e1a3c34f80ff016205240ad882c806f05d412a86530cb2264c32a89990006020c02c85f90cae265c32584e706120c1c3f5807b02ca124415e813d0d4200d4333887d02f21b6411880370182025c04a88d5105a0b3c14682ea8a6f17e428c86570ca6265c32a89990c96033c06d87cf1202112c12b403589ce0c241838303006a14dc0ed42578b4e0adc12b85ff0da21de43b145678cae194c4cb84e306060a3c40e87ce854f0dcc198422d8632063635c817c82a305440ba800282a308b40c6801f02a106360c68a0504aa2ab43298307060623f20a8c5f90a321964329899309ce0c1c18480c10f5608cc32583dd0b0a1d3433587150dba1d2c3348765031a29344f58657132e19544cc84d506060bf417a8a6f1b36057c3e7882d08960a3c0a8814f0bfe133431882ea845b020c02c85f9031a195c32a80250ace2bac27c8d18810705d42fc851904aa06343298655133219644c9864b09ba1354184830705fa0bd410988af045a151415d89eb11861eac04183dd0fd616140a387470ea2042c00186710cda1b54349890d004a00640598a6f02be0acc4168939029e0a9a486c17504aa063432c8653132619544cc82fd060e084c457854511861eac0018a29155a0c0c50280ad149a007c47ec1db157e06e443e48c3860e05d4273830910c3030c68a80be82eb09540c686530caa266432c8993060e0bf40ba800d042622bc2a28007140905d6006802506060c1c12a865302ea21f40ed8001031a19544cc86591326139c26e830905fa084c06188af0f56) (ReplayFast.packedGroup 6 0xc1c10980131a4d00de01a80330cb2195432988bb05d200dc6ac403980661954329865913ba195c4ed84e706120c1c18182fd05ea025c0618d9b0f661f4401c803500ba27bc014802712de226c0ba8a2b0b4e241404f80af85d200dc514409f860e0bf445381810a56020e6df82128073194c32b865913b60c1c17a82fd0606025c6cd87d1051e112c27383090066030c3d980390caa277415e8491013e16944de840d1b6e25bc0148082813f027c2738033007213741da8015076e150432986570cb2276c18382f505fa0c0c04b8d9b0fa20a3c225830901861ecc099865513ba192c50384cb145600a4013851900b625bc44d88bb1b6e229c074409f89ce00cc01c84dd076a0edc28085410ca6195c32c89db060e0bd417e8303013e025c6cd87d1051e112c18480c30f6619544ee82bd0922059432584e309aa167424686330eee199c38887630bf6172421e89c9085e10c45118a01015e133204bc6550ca619644ee82bd0922195c4ed802501ba26f420681390fa2112c04b408382ca020a09cc40d00721954329865913ba0af424881650066195c4ed864b09ce137418382fd045e035448281390d461a9c334866d0da61dec12c863302e61504109891e881b00e401986590ca6139c26e84d506120bd4085815b108204444e8847909561f44117890f083a28ac5678ad9076a0e4c01a40dd8072194c32c84dd09aa0c2417a80dd0216056c420811108fa274206ec6530cae19644ed84430caa27742d28039057a12440b280330c96139c26e81390d461a9c334866d0e121dec2068633061a0ed401a8175073a28aa04bc165051e020e0818539027100e632986570cb2276c06e89bd088619544ee85a50106025c08582bd09220594099864b000e04e400180e10d4200e401d86671136033c3b1828d0bfd037604180970cb2194c21989d108ea042c32a89dd057a12440b280330c96139c27184dd01ba10a42ce817502720ee435385410cda1dec31940dd80161bc2041c6590ca6025c085808301ba26f2041c6530cae19644ed830705ea0bf41818d9b0fa20a3c22584e7061200cc06187b30caa277415e849102ca192c27185a5010604e433386a30d321d8c33481030bfe1c240148519081a25bc186837481bb194c32c830705ea0bf41818d9b0fa2139c184803301861ecc06e80030aaa19c4013806d113519c6329865909ce0c1c1848033018600f43d945558ca6196418382f505fa0c0c6cd87d109ce0c2401980c30f6601b412a40dd8ca6196418382f505fa0c0c04f8d9b0fa2139c184803301861ecc04b843313a211d406e896f0052031c50044a98dca0c62191c4e309aa10f4289834c81bb195c32a84e709c6137419183750852037427c85be8867118404b8133025e0acc04b413d802a000a04bc0330cb2194c26a830905ea056c420813d13a204442548a13012e1f4432986570cb2276c147844b0caa277415e849102ca00cc32584e706120c1c09c86a10cce1a643888103099a00940578692812f194c32c82f509aa0c240ad8841022219544ee82bd09220594019864b09ce13741178139152a1a9c0ba866d0ef618cc2a08097077104f632a86530cb2277415e849102ca00cc32584e709ba10cc2aa87d1045e04e454a86a702ea19b43bd8633027a23522aac09f0ca6196417a84d50612056c07588408957194c32c82f509aa027c184815b1082137407989c907f611ea219c0c5013d04f626e84d50a0a123423d409f8caa194c32c89dd057a12440b2865713b6192c27184dd1232199c350877712461b442a086330b3a16944de822f02721f44225828f01fe1a5c338870b027a22ec2aa855d10c2353c21483f3013e0e041fd89ad139212ac219409f92461954329865913ba0af448c86670eee124432586d10a82195c4ed88af120a18cc2d289bd02ca1a8409c886101ba042c09e88bb0006155418489d1071a0444420809f02b9218608580330cb2194c27384dd09aa0ed423e841d1bb6274209ec6550ca619644ee849102ca246433386a10c96195c4ed87770da215044578905057a18cc09e85a5137a037401984e706120c1c02d88608da300cc5078a6f0ca6196401982fd060e1b4410988bb03fa2962491c6d100661964329830705fa00d44918213117600dc0308a28924700d448c86670eee1a8432a86530cb2277415e849102ca00cc32b89db0c96139c18483070a8222bc31989050b4a26f406e813d00ba218643087b2923f0edc383c03700691b460b989190cce1b4432a86530cb2277415e865713b60964133890484b3169c14582588107194c32c84e7060e0c2401980c30f661ddc38386a10caa277415e849102ca195c4ed864b09ba169422186330a8204f4206805d061a0ee404149198ca619640b2865713b61a6448c87d108960a3c07f49198ca6196448c8905045e09ac53949198caa194c32c89dd0cae276c2d382510066139c26e8a730b8205d4213856b0771245e54685f515311eae32b86531a111d9614085ea8db7059c3d544a38cae194c2f5448d8cae19546a342e78ece1a6a15dc6db05d500ce019819a856f2b0455781b9140d054627d852e829f0c1c17a81a5044d01b600086590ca6195c26a8309060e0c0c17a80210046057c0f181db1082143c27e89170a5e27246d380f3135a0224518403d8002196432984d50612)) (q (ReplayFast.packedGroup 6 0x60c0014137801a000c0108046815f194c32a8999117a017c05740dd844607ca069c04700df008409e40478caa194c32b89df00660c1c18184c9008e01bc0688a490a3614744ba88a106c60792068c6590cae143c03bc36102a101be02380770caa194c32b89df0612139c183806f098e199c06887b9018200941b683da81a3034425884050992011c51b8a3d0caa194c003800d01a603644f88a0b0fa61ff4014802700b6071c18b40d180ee011c52784c900de1954329865713be0c2426a830706060bd44e085a9120e0ffc0af8a31108612c400380d113e21f4c014802701e225d4450892b066e076c0d1813680df011c51e8077149e195432984e309ba18c452240478612138c18184a5008e0db408486550ca61f4c329865509ce0c1c18484a5008e0db406087b909aa0c0c17a815f1086021c04488fb13660cdc4e5822f01e609544fa892b004e0a0c0d188a0809300340724047894a132432a86530cae277c019830909aa0c1c18182f5008e147445081e50092012c3dc87d302be210c043808911f626cc683833701b9011e25286550ca60c24271830300de1f4c023810880df1954329865713be112c0374047894a1954329830909aa0bd400380470f72057c42180891b4e26ca037c175004a01bc0e2417589921954329865713be00cc18484e7060e0c0c06081e502e9071632a86530cae277c147807715ce132455589e906a600cc3258a03020608c41b1869f15961c643b586cb0ea217f42c28591095613b40cc87250e3a0714386876f0dda1abc18a854702f5129633480330caa194c32b89df12ea146c1ed84cb14050f6e32b86590a1e14bc27d84a50caa194c1a7803312ea0f6c4ef84470a360d64379874f0d3a01dc18484e309aa0c0c17a815f1086058c319843b0996281c0848a090fa617dc0814633894a14dc31946698caa194c4ba830909ce138c1838303004a03043dc802902121f4a333ca4f149217d4528463393f601dc50386550ca6138c26e8a010c6310a420389c08aab14f429445398a7e353a294c5031aad12ae52486550ca60c1c17a8abd043612aa264c0130961131e2898d1e87af1a5437186f680df009432a86530cae277c019830909ce0c1c26484c707ba0f5c3dc8999017e0124023807100de016445087d3117a1ff414682b90db508c601986550ca608c411988a100921ee2265c0070963000c252c01d0caa194c25289750612139c27184d5060e0c0c17a80c10f72008c084815f0fa6210c01489f1010e12ae11388fa826f195432989b3026e00ca252c33b0caa194c4d986550ca600cc18382f50ae223ec242c023044d11e611983dd016108be32b86530a1a17a20c0cdc1000505d63dc887d114104de2b888fa80ef05d403b81371a3613bc278819b045d04de03b86550ca60c242738307060600042948023004200740ed80c10f72060427c825881bb24ac2f6825480ef01dc06e8d1a826b03440014077801a01dc00140b589f2143427a407782ea11e41d480330ca6195403887b907ba08cc03b87fd001a016432b89df016a00cc1ee81690caa194c32b89df105a210c09a89b30702275c2428111026e1aa4371871b094a0d0c4e5413580660f7411986550ca604d408789530ae2079c47d40b58fa6037c070828f089616ec05a8025004e00a429f865d114237744ba44798066194c32a817500e21ee41ee823300ee1ff402c830909aa0bd423c810b0336008417289b3026a057c42142e589ce13541e9413582d2022425880b10d161a443be874f0d561a940aa82e5026911e632a865308f2275c18484d505ea12ac0ad884288f3137426a890f08f112ae01983dd046605a432a865309ce13542428111026e2a1435087790d1a02c41e0808507a626ca0c0c6550ca6195c4ef80330612138c1838303004600740ee8109114221f43e9409f8cae19540c08175013e14146eb40af8cb219540578034891b002c1b18330813f139c26e83b5077214ec04f44338a0a123212ac6550ca618c412a89ca881b10142de42bd8a1e0dd212cc6590cae1b1a12ac0f514e908be27384dd013e13d428283b88273196432a84ef09e6145c28785630271060632b865501ba1d1a09ccabd0afe2afa091c0dd023b07ac27a403980721fdc3f3811d0fb900e601c882302222522074c57f1519037618382fd0a0e13fc10940cd84d60932065c66f0d59027e32c865509fe158a04bc6590caa13fc29e856280db360c2c2403d8066195c32989510a3a21b201cc117021e20f2019c033006f001c3784033813e00cc01c8037145500e6329865900721fec04b80cd0006194c32c87d109ce0c1c184803301861ecc036889b04aa009c01e40978cae195406b80d90b8100de01b86530cb2139c18383090066030c3d9809f09ba0bf401c87fb028e281c0568a4f1a4e000400a83b5077214ec1e6838d0246029201bc6530cb2139c18383090066030c3d9809f09c60c0c0ba8a07006e226c013890c806f00cc329865902ea027c5158037012e25ba04fc6530cb200e43fd865513ba195c4ed85a50b4e23f204bc6530cb2139c18383090066030c3d980390ff6281c01480ad0fa2293c0658d26806f194c32c84e7060e0c2401980c30f6600dc0ba865513ba195c4ed84e3013e24142d38a07145602b452780970042000c00a83750a5636fa04bc03305fa) (ReplayFast.packedGroup 6 0xe320bbc50f02ed14a627384dd0a52081c1dc41778b9200fc35581770672199a355c21b007d1aa63a0875e8d4f175c346469f86060bd414146698cb2195c42488df0a3a2372117c03311f2147442a4151807e021428b82f5060e089c28784f3060607bc117815082ef195c329823104362af4562863f006626c428e888482a30544279803f010a145c17a8307044e07cc289850f09ba1354159847b1b1205dc10d866907822b5456d863f0e961d1a0bbcabd158a2ae455a84650c7e1d1a0a8c4f3007e021428b82f5060e089c0f7850f06060ce41a2817702a207720bbc4f3007e021428b82f5060e089c0f981770856144c28784ef0cae1954333821b0c662ba40e38275048e06842df86c515ce1b5c3938d6e8ccf2af4562863f019d05de01f80850a2e0bd418382270a1e13cc18181ef02ee08be0ee81e303061bc20bbc667077613cc01f80850a2e0bd418382270a1e05dc19e8231078218cc56a838d0a2e08ba0bbc667007e021428b82f5060e089c32c8653046205da333c517060e143c18186670d3b07740f180090de1199e01f80850a2e0bd418382270a26138c26a869d087a199a34ec03f010a145c17a8307044e144c287865306720d040808abd15d2086c31f88ee8d2b1e6c04488108d271aac4d046338cae18ca336c6590cae19b2338c6590cae19c2252c657094919a626a84dd08f61d2c46d46338d3a1a7c428851b108d129636388910a3621ca0bbc8eb0ada23ba080c65702ee04021a3c3911a8505de32b8669138a18ca01fc517007d04e60348212820319a44b2851d10e103c632d817e807f04e40bb84dd09aa0d1c23e85130a1e0c0c17a8a51158a04041e686950506008400185130a1e2ba427984ef0cb2195418484d505ea093c0f385631aca2bb42bf815b14ea217440280a501e200fc3e3413982ee137426a834708fa118428784f3060e0bd42cb863f006604e451c8227149207bc0f9857f03ea0a8c52686270a521dd451b875d03761acc0bd4139868e144c18182f50d2a0a0c019850f049e022c0f3813904ee1c8c2bf8a6a868f144c252422f8a26137426a84a508f505de289850f06060bd4252822f08060d1c0018283049e092c3538403067a144c18182f5050613cc1a0838d0a1e13bc3478a5115d22a6456d8a750d261a3423481e70d8e15fc0bb468f8c7e022c067868f15791a9e1838303030e0772117c513094a143c32b8653045e362419c83cd149229445228a350c7e119c01989d50a3625aa117c513094a1a9c31f850f0e9608bc08086a90e8e2b72117c65309ce13541e98a43045e269a354c63f0a1e04043a386a88e971d2c3b88a888e97119c2328a848e8f195c329803313aa147444a473d8cb2195401989cf0c2e250a391c4ef09e6196432a85630a2605dc53747218b4a221a38fc5930c5613b43128d7f0e411c763ae873e894b0acc25246a78d4e2a62385c5970c7e1b2a384cd0b0dcd1c1e159847c8def150c01a46f39b9a0c62376cadb15ae18fc38346e586a606dc0bc46db88d234da369c46906fd1b4631f82a30d97189c32fc65f0ee900fe006830909ce0c1c01f46c78cb2195c4b389cd0a42223a34ec6590cae1a72357c1bb02f51ab64d888df0ade26a2333c6590ca6199c46c46ab9222173c4cf46698cb219a2354c0c915191a9e0648ae28d27008418484d505ea1a4a352c0cf0cb2195c265861710c6252c290892c8997196432b8655099519a644589c512c5033e32b86530066033c334851f12e51a8e53586a1818e2b7234bc6590cae1a5a34fc51d0a3e231a34ec8f3109e1484462469b8b362b8a34bc8ed109a147447546958612135417a83cd00421a4e0ad80aa8d231c8c276403f807e030a346c6590cae1a346b089090a3a242a347c27714d51a3632c865710ba217c28d88568d17354c0cf46719236216c28e891c8cdf0a8c127466d9102220c28d886e8cd3195c32980cf113d071e32b8653038d199e4d0856f1339071e0e386670b9e173445f46678ca6195c0e3808b0ba223ba32ec7730e7918ce28d888c8c632bbc571843315a117de6a981a08b0b1c9c27645718e3e13b2265c9d9113214844b644c98c42187401344a586060bd425244b1801e064a255c38f06f91296141824e87b7195401a89370c2a24d2189c39115010a9e2b687990112203a12ac1cb032508c62b98571006508be329830705ea28d423485170a26089c528863f006615c44784057931626242a288a880ab015c0008054838f230469e88ec838b0414072417587e20914060413787ce12542754109801613ec15340d38a020cc2059c44f09760f8427540af888203cc07f4083802636ba023c41f0801009e02380270033006429b40278ca619542738307061204dc06187b902d2195c4ef84e3060604243e9828f089602bc3b3869b004e25d40148102804f194c32a83090606138c08487d3015e1d9c34d84e7060e04dc06187b90cae277c225828f02d2020c45080270205020e329865509ce0c1c184813701861ee4069830309c604243e9865d008e00842958d630042139c18383090186137426a830305fa0bd40ed82230146029c0ad83cd05660ed404181ec815f194c32a84e7060e0c2409b80c30f72034c32e851900660f741198169008e021432584dd0d1e1d2c0598de3004e150445083b9133202bc010831302a3)))) (q (q (ReplayFast.packedGroup 6 0x2b9c2d2859f140d213e42781bb156a0f0451c484f95aa0f0452448498cb2194c42a884f0ada212234ac3070606077427384e306ea18cc56a8abd1406292455581b907822122043c0871472294413b8a30810f194c043869511c5021e3298231010d283e02180c2940f373418b49f991d2177a479c90b0a4d1ab647986590cae194c35649ef818e29aa47ac56d11e926e62c985f50c7e25862ed88e98d521a4212cc4e709c60c1c181820903b609641ba88e9157a086c52448e98cb2195c067856f1372221c290896091cb2b742038ae691af196432988e911ca15b446b49eb8c7e2b8a4efc63f15d1277601181da93b7198c0bd49d78ae21c9429349d5839626f24e8c61311f3185469b48f38462196432b865311e615b447c49cb8dfa184c68849c98c32187c01349c58a760ebc1c449c18a761a724dec01b036119b633686328a73140429c49b38a0613d24d8c9b1140606ec4fc49b18372070c55e47cb860e1f2a4d6cae702e634b40e18ac1140e008c29b49a18a760e2212cc4f704b1267e14b860e933b127c161c2c3028d265e249847c932713c42798369069e1144297498d804606d24c1c455089a0d224bac57f12df153c4b5c7291a2125a651d8a3d09d5259611c80c292c729ac534830a92bb1a04380495b877a1b82478c40511e12566133824c92a710ac20283fe92a331c44a1c0c5185d23561c888d49273056c055492d858e08d4185492b94462884185492995122a1c1854927880e16ca491c5f50b5d247e1ca8391171924760b784df02da139421480e08d831aa4360415782ae0a0a48cc3e3069924466a483b68ee30d543b8490f84d2092a486cd211a25242e1a9842b069d241e287834c90db008c0108be086e70dcc436490587221eba47ec0c5184123ee14b860c91e3118420048ef882e1002476cc6711d7031461248df9922031462648dd842a068246dc39111b3344427686fd0cca23561be88c788c210042028318918b13ec1b083308f5f215c27683bb0cca1eba460c41908011d761a9875c917f0a7c30648bd889e0ffa45dc41b07fd0fd668884ed0dfa19941fa48af818e303a453c353069922861f1858c91370054198489589c210f2447c0c7175d222e228843c910b15fc292488389f213d2440c02310b921f60058363066521ce1ae834c90e3143c1b0834c90df06e40bd486d8016285a433c3df06612176287885c90c3031c610485f84ee068242ec361069d215e1c886c890a337343b8484d8a6614bc14f884788a21832421c0c7183d210627d84f49063001c029482d83823542413c1b91aa1206e1518275049d0fd618c83f506f9205e13a81b7036520460e5818e8e9b17d42d842718e9a072c13881b103660b6c185480f87d60302402c45f01c91ff60638c188ff70b740af47f7872a1f9e05680668ebb1d741a647d3838605ea3e8c02303621f1e0db817a8f6710ac1dd83508f5f0d341a983148f4f348c1bd479f8bea15c43ad85dc8f3b03243cdc0c718211dce13a8267049518a6314857d0a951dbe13a85dc8ebb0eec1bd4757827e04ba3a9c363003a013a3a0c39506f51cd6126871984a203c2386c29105051bd6126864f84a205fa0e2c13f001a039a091c03f0245059e00381c4815f059c05745ff8532365a2fec64f0bfd17ee32785fc8277059409d41698c9e17ea058c1690161040e0b3810281ff059c07f46d78e321bd2340c6d70d0119fe386867e8cef1c3433b472b8e821d5a394c75d0e6919f63ae867c8e4b1dcc39546758ee619d238dc76f0ea51c563b7872889db1c9427644cd8e361332388c71509991c3e38884cc8dbf1c3c26642eb8dbe0baa36ec6dd05d51e6631f857a82ab058c0aa447982d211e23a6c0090e991df614c8dbc8ef7003c6bd4779846235c2061c171018502f60b880bc818305c406040bf82e202fa0a3c16d028d057e0b5815e82b705ac0ad458f8cb2163a2c6c6590b19162e32c858a8b1319642c446118cae1842307c6570c1d183632b860c8c17195c30546498ca61922323c6530c8d191632986448c77195431d46398caa18e231bc6550c6d05d60b88174894700fc25146e185d613346d286e08dc70bac37186e08eef00841a840b7816e01f23bac1bb033d1cfe2768d0d0e7d1dc61c883148ecf101418b41c78d2608c40e347638e4e07ca34dc5970d351a7e15981f28d271a7c32b86530d251d7e29e820d03e10c2618484d5060e0c0c17a8223003e07bc001818502b6079402080a28ea3084c03a80028e9f088c00f81b48e4f0acc23d44a98ede12a2391c51f10c51b1613a824a8d5718fc019469d807e13d2344c407062d06a638686888203040406741a7902e02243ce403f807e0c1c181869d0a2206a40d380030496061c00381e48d3b00fc18383030a1e1a72043c831010e1eba353ca99018a29d234fc6570ca61a7c69d808a8d3f17342eb89148cdb08c40ae4339800e0dd20a8c6570caa25c430a8968807f145c01f8085060e0bd41138150854f206c044879e845f17d42ee4177904e02243d3415d8cb219b40ae85210a3a256a0aec6590cae26a428f895c82031a9c080415182a200fc04284f30cb2195c329830903de05dc2878513158a2ba410d8633067219a41e08adb0712199c433815d054e08ba347c1c1033d05de0bb868f0b921a7a347c50f038e0cf4347466788ea) (q (ReplayFast.packedGroup 6 0x88c2b58097007a1554183830303ba24c41a980cf077623e2357c1bb0339025e04b892f077615ac5658ae70d5e242c364493186a6195c32a84cb0a3e146c44e492f807a0d4c022803f122f12141a6456b807a0d4c01f86590cae13dc297403d8ad600f2485c5910b2a2ba42638adc91cb164c276415195b62b642c884ec807b040432c865509ce137429e803d09ee23942b1403d812e00f40a88ae6812f14f408086590caa139c26e84ff012e23962b08855841a0ed20a8c03d15961abc18a8d2102a22ba42c887ea8d5f040456a86590caa0e3c1c982e9041a289a0a8c59d007a2b2c0808ad50caa194c27184dd098e21ac56e88e5085211944db89b512be185c357893c807b0404022803f0cae194c28c81510aaa21ac48585eb1a0e00f20d2c5550202011401f84e709aa0c1c18181dd03ca088c0d2836310a9242e29e810102a2131c022803f0cb2195c32a865309ce138c26e81e705d2025c2b185010bd60ed4214824711270c1c18182fd05ea00340728003003a366a435c4c709ba135423b486589ba13541fd847690ab0f4c1a648539ad21cba427c00d0e0d212627f84f4895709d419cc251049500f6255803c82a3054428c804509ce138c38383390a020c7c6df4707890a000a01ec03d09921d1a357c53d0202011432c865509ce138c26e81e705d2158c18e8375076a1a7600e87488957196432b86550956132430a894d129e147443544ab8caa1cf4255851d1126185c43244ab8cae19544e98617128905462b584ab0b26040402286590cae19543298151158e2b6c2fa897112e6185c49784ed03ce199435782e882a315ac25586570ca6054434e8ad082a312ac2c981010cae195432984dd09aa21242fa897112e6185c0a88707125d212632c865509da199418a838f07260ba41068a2c8ad7140448544ab8a3204042b58ad915de165c42a85851a221fac6ae86fd1a42213c4248acf0a0212ac6df48498cb2195418a838f135a2124174484f8a7a040456c80450cb21954230885308ca079c57082e90ac60e3c2808401109e2b3a429c4c90caa194c429490b807e238e29e84f490ab1554557485392661854498484f880a0c4234ec5f50c7e25ca29ccab30f562b42080c539109e1a742c98045090a08544e084f710a618fc0804853959615c43ad865d007e15ec1dd8351085604042fa85d8909f011429d84850d3a00fc2c9884f069a0e241a9838f1b9d213e26e853909c61a742ce884f08522704281853b0b2613dc0228485060e0bd41e682270332214c0fa855d0716118442a803f09da174c3344855807e195c32984ed0ba62a9c56e8ae313d617d407880270b5626fa429c30705ea01141e682270d3a213c2c984850cb21954174838f0f56373401f84e309aa0c541a9843d069d213e02284850d3a085442785930e7e0f341dd84c709aa0bd40af88530f321a9a429c4750256100406cc0d90005213e4e084f7008a121429c803f09ce138c1a6853706e9212e02180a48ecb171c558469d8d3a011418382f50eca0f34113876307760854688871d0f321eac5774765808a12143b2484983ea05ea3b2c69d0a7614e4567803f07120e3c1a68353062a199427685970b362bbc2638ae08ec700fc32b86530b2e1d945774485860e0bd401084848e7718fc516469d8a7613fc34e46af871e0c52351c4c715c21a5e0638a728d2b131c35146698f562ae2080cad1098e2b240638a60808b011429d803f09ba13542aa84f503de15741c581010cd22ac426387628cd311840f9812385461c2a080c0450a7600fc27a81ef0aba0e2c0f98633024604043348475152a0314539422f8b2208ba12cc21b0339040618384e7008a14ec01f84f503de15741c4838b09ee155429c84e306060bf417a8695098e11d434b803703ca0dd412c802306860a0c4d88d29122e03144b1810114e9096627180450a7600fc27a84f70a72139c1ba8303060e15540f281ef0aba0e2c0d8834f13620fec12c4697880a0ffc1a18003000e00fc32c8655060e0c0c0f281b1136234a42d28027113215bc4294695808a14ec01f84f503de1574334838a84b30c1c2aa830303b6011429d803f09ea07bc2ae8389079a14e412c884a8ba71c1433284070ba6242c18b466989ba13543b145d38b2a101c1fc4309803a0d3a022c53d007e13d431984f70aaa174c1818307007e008c0d881e50d3e00fc01181b109ea139c26a804506120f4a022c03f008a0d32319c53d041a07ba2e9c5d30462155429e803f09ea13fc28086590caa139c27184dd09aa0ed417481f50c660f4c35687790d3e19a410d8a4312d228d4505847d08d20e4c4bc4669953a2b042d3859f01e118ce010830709ce135417a80190186028c34f815a8ba714f401f84f509fe140427b855509ce0c1c34a802103de07d42ae820d0ba60eec053834d0186010c00145d3860e0c0c0ee86570caa174c56a8acb15ce289c1c986c911a6167c46845d3807e195c32986330cd20d4c19b85e90d2e21242e98adb156a2b642fa81bb1a51174e2e98d45109e1abc55945d38e761fac2bd85d30b262bba427cd451a4205ec18a81bb07262862424c30706060bf417a8a9f15462abc50a8ab1072616443644695860e0c0c0ee803f09ce13541e98695003a0d341a98849154628dc55583c10cd1212642486ad0caa213c33488e11596) (ReplayFast.packedGroup 6 0x18ac29484fb15a210a420389bb09da15bc2e9848511cd14a6574857f12d6153228dc50509f2141c5688ae915620e7451687eb1a8a05ec3e981bb1412066c00d8ac4899b00cc2a1802689931a6c32c8657099218fc013862b096213ec27c84fd159e2abc3f58d451a4205ec3728314896300cc2bf86570caa12c4282850715962aac3f58d451a4205fc18c8251080a1702264c69b094912c60198027094f15fc36644a58fd625d43988ae90aa213e43158aee89070934193c1f50c9d03a6113869e80e700f40398a6e810f354c6a54073807a01c40638ade80e301c41e68073007a021c53780c51521021e03883cd00e6131c19384d505ea057c32984830c7e00cc01385430a8a18ac074803514e62a541c08149010e2032241c071079a01cc263832709aa0bd40af83bb0cb2195453a8a990292120c57785930c56009c41f856f09da06a40494483898e01c41e6832714ea01cc54c814909aa0bd40af86590caa13e42418ae90afe20fa039c4f100e60c4a241c4c709f2141c2788071079a0c9c1dd803f01d22ac4574857f0066184c3f58d111a8a1c746d88215043607bc56281f50fa103a627c8071079a18fc019857f0a8629ac01a8073018a03a2193c03d149a294431f8033004e15fc3158a4909f2293a189c475071501ce27384dd007a01c41c08401064e0ee420184d505ea057c095807306250c8e30a8822810f00f418382fd010e084c201807506270d0c001407189e2199c18984c707120c8c0f38071010f13c4284852880e3135417a815b007a0c1c17e821300e201d405480030046021c31f86a6810f0c0c17a8283010e022a191c4f1007a139c26e81ef090a000c195800d07710c4e278803d060e0bf41898509061e084c0f8431389e207c40f983890a521214278803d060e0bf40f8875107110c3e1d48388857300f42c885950ad50a2e3928884850f0f043644255883a0ffa0d2c5bd0ece2b1a0c1c023069d059610384b082bb1464030815c827716443cf410b84363542080c4e709aa088c1e940d980120952030c03f060e0c0c1a6801d1b39017e202813a802f0d4c32b8655020200cc0d2805f0c2a184c315801700c203640858d43027716f456c410b8cb2139c26e803d07661fac6908989006600fc32b8653080a21942f489850b9a0c6456840d98216109c06c412180420d32085c03d09ce1374199832d00220eda06ccd4315b1018601e86590cae139c26e84d5139a263c23b83b70766004420e8332802f069402f81010066185c32c86570a92005c4a588b7007e047200bc05f034a152408080330c2a00fc32c84dd09aa005c085847d0e7a047445940178a320d4c080838f00be06942a48521002e18ac01986570caa018425781210722036435e8ad8824300cc4e88ac681b30694080805f0a9200cc3098355072227f4078801d1ac62a8a030c1a50a320d4c080838f00be15242908017024204ec22383d50c5a192c38780611b0a036209dc9e50722279a090c3131509005e01e8659066221a400b884481b30d4c08081a50066017c30a862d0c5e148406c862b007e195c32a812106aa0e4456c89fd0b7a0074432834e824300cc01f86590cae19543298ac7159e0e542de813b10ca17a43f785cd0da903661c785190cb212943f8801702760e741ca8ac680c3069402f862d088e192c1ea87170a420e3c3158101006618541a985190cb2138c26e84d500c2036423b84a5002e1b542e6843d13850366290805f034a0e3c08080330c2a0d4c28c865906060bd40908125094a005c36a85cf12420a0c200802301b10486290838f034a017c31581010066185430b83530a32196432b865510c61cf400b86d50b9a250443285bd127e0c3c56740618ed6137426a85c902d20a1c14588f90cb21cf449082471205017e0d2810100660d4c28c803f0cb2195c32a86530c96137426a84cb13b2111c02f8477139e272426484a70e961fac4a6810b0e62152c2a6838f07aa120c00b818300c21fe4090883f064617a2030c1650572018448043238c96139c26a816305a21b7c40e8155010a0f4c1918779090a22920c1c6590caa1354019865713b2138c36a85cd087a271a065c0cb0999017e080851906a6132c26386550cb200cc01e84e709ba0c1c181851b03c607940118003001e060c1db873b0186017a28dc6550cb200cc01e803f09ce137426a830705fa00741a683d31a2a345c020800904260edc39d805f8f6222e402f8990834b040401e86590caa2b5c28d886b139e119456f86ab034921ae32a86570cb2040428d89d9006600f44358aed0bea173457589c710ca16f247cc4c708ed146e01e81010066137426a86150c7e2bb42638adf08ee1cf41598dc282030d4c28d857f007a00fc27384d502020f4c010834f08561a942b8875b0bb21c8e57686ad898e37122ecc63f0bb11a9601e859b0b2e15ae56f81a5898e2bb2080c03f122e1ab200bc0170661025e38d87ea802f0c1c1818016808b109c199403d8cb2195427384dd008a040401e83530ad6025c56a853d11f215842b1820d03ce0ed40d280cf12621a9430b872291f300f408080970ad62b542808ac706aa00dc4fe47638b261d8a04bc03f012e155628088e2812f00f41a985550ad60c1c18184e7125e040426a83d3008a088c0ee8097019e24c4309804509ce24bc08084d507a6))) (q (q (ReplayFast.packedGroup 6 0xe44550872192d227ec0dc86f784462aca327c231077616ec0b48071007a00fc32c865509ce1374551864f004e15342b6848511320d3437b83b3158e26441ce819b143d1c3e0388ac709c613742028429062e131c33281508def01c427d836315aa070c4fe464f80e205a455183bb0b76196432b864f09f6141456a8ad90afe19b4190836313fa1b960e18721112d19b601f834d090a19b2327c5bb00e200f427384dd0766193c36fc56d0ded193e038816915462b1c27384dd007a0ecc2dd86590cae193c56c850b02f20d4c35385490d5a1b362ca85910d7b2b4c2638ada8d5b16143f58d5d1a4205fc2d583168d4f196432b898f062a167c6e6464f806601c456384e709ba00f41d983bb0b76196432b84f915aa193c2a48879131e148434dc3150d2f199432fc61309d9193e0198071158e05a4551861300e213e456a803f0cae19542c287eb01e2357469082510fa617044fe8405003a229c18b45db8f32165c39f45bb807a197c57685db00e22b5c32984e309ba135431f80270c9e1a5c2dd84770e8e2b9427d84f908522bac2d289b68b7700f432f8aed00e22b5c34b870b0546165c3f58d210cb2195c1ff8405049e093413a85bb15d626e420e8ae5159a05e41a983168d2f00f4230846508062b7a327c03d0cbe2bb40388ad70b2e1a44354863f0856177c13a864f08d22a44337c2b3049d193e01e8aed0b2e1a44354863f0856177c13a866f0e15176e01e8169155a176c27d8ae50c9e18fc391464f807a195c329889f019e070c1b18a048bb700f40b48aad007e195c32984e709c6193c27c8ae50cbe2bb42cb86910d5218fc2ed889f019e09d40dd8375157e1a5600e81b28cd3008c0d945d98b2e23a42ec465f807a1ab2327c03d02d22b3432c86570a162bac0bc8353057200f40388ad70fd6348418b8315080a101c1c98adf14520ffc0068dec82d300f4284850709fa05a45668aeb15ca0ae43278405080e2b7c26383ff15da10ac34886a90ee608ba327c50702d200f457582b90c9e1fac01e85091a562b32327c509002605a401e84fd15ca2b341aa86f114091326332831682d301c427e85070a1205a456a857f0992189656a8ad9158e196432b865509c613744ec85f515b6131c5698429080e26ea264c0710a0e18ac56c416989ce01c426e8d9509fa14240b48acb072200d426489de8a5334bc1bc44c989fa1a520b4c5070a1201c432c86570caa137426a857f02d20e4456784c913b217d436a84c7159211dc23289ce89930e442848507095f18ac56741698afe00cc273807109ba36542838509007e196432b86530c9613244c78879051a14844aa852913da172c4c08443091218fc57781690bd21dac19b897b095e0ef438b45cb959e138c26e840508520c44263866515de172c27645298cb2195c4c784e309ba17d428f859f0b4a10a43f584c71a420c44568451f8cb2195c4c785a51301132632c86570caa264443d851d132912a609f808081d30c1c181801d13b901ce28f817a80e301c4278803f00e603a40fa84a90992151431585490066146c57086130a0a193c56444c9895201cc038802713d614a42bf84c915b914a625480710cd22b842c9802713d614a407481f500e613c42a5838f0cbe1892334c657007e194c03884a9004e27ac2f585e90a5203a40fa807309e2167427c85070a3615fc2a5838f03de0e246838337099512a6278807301d207d42cd8669095215fc6888d7f0e52152c1c7862583e20e2c15184610c4919a603984a90afe00cc31f859b01d207d4278803f0c5615242fb8aef0a0a2b44327cd110fd61c74690831503de0d4c10a8485069a0eec6d845f78c561a5c2838657007e194c2f582750b361eac2c28d69018e29743ba8a58895303a40fa807309e227bc27c84fd095218ac55781fd1456213c0f744a9804e18fc26e89ef09f2138c03884fb0852166c07480730cb219542fb8aef15a2101c4dd87eb0a8e12a22fbc9ef099300fc32986570bd203a40fa807109e2137426a87ab099207c43938d888a9b009c32c865511ea2382264c4f101d207d425884dd09f613f4039803d0cb2195c273830706060bd41e68343066e089c0bc88a303b61d241dc44b1842a07ba15bc2a30b3634446bf82b30c4a119c54640e980e601c40748033004e13342bf862b0a36166c258807100e603a4019857f004e18ac28d859b099a00d4264803d09ce137427d84f909fa0ee4557800d0fd635143d5817b0006007415b451b95ba13e457040e980e201cc07484c90a52146c278803f0bee2b742bf854f0a9a0e3c3158ae10a0e2a9c1c483bb1a221fac38e8d450af205ec3e98215036e06ec50089bd157117de038807301d21324294851b09e2138c26e84d5060e0c0c17e82f509f613e427e842915922b84553862b0aa21fac1c7839d1a8a0e2c495817f08f609440e2451b8b26184c570854d09f2146a294c657007e194c2f5827500e21ccc685896b0b262b8433484f90a0e2b743ba8aa68a3715fc56e40e9899201cc074859b0cae00fc32985eb04ea1eac294851b12dd14a62cd896b0a9e15442bf862b0a5115ae28d8529957a13e4560451b8ade17da074c4c900e213c426e84d5071e0e2c23d8389079a0c1c17a87ab01d11326039807109e213241c7838b099213344f5863f0d3600fc32c865509c61374230851b15de) (ReplayFast.packedGroup 6 0x13ec1d986590caa05a44c88d5b0a3d0c861c886570caa234c46887eb0b4a243215cc12109fa13e401581b7007a2ab4575832103ea05ec6a282b90fd50c86015812109fa00f427c8aeb09ce01c40db84f1007e1354074834d05720f4c0f782150446354455f431d8cb605f2168c5a70b4a08b2090c02b060e0c0c090850703ba054c15bc02b007a1f82146c1f50a9d07ee32b8655132a1514455418187261b22090c02b0242139c038818b09aa018469383d282d3196432b86551322263c2d388fe824300ac183830303ba1d8c015812100c20eec01e8aad060e0c0c17e82f50d920e543e58a14824300ac0908307060607740fa8153805601c4278806102a304040f741218fd635143e3802b80e2196432b85bb02a206042bf802b071e04840bc8ad507220e545658a270a0a0044573832f121610143f5871b0b66094420e8add056e0932090c5bb030200ac2a38151004e15fc0b4812107220e540a98aab1596289c282832115ce242c2c28d5d02fe09444494153872213ec27c836d15422b3c4fd8593072216146ae886f0c7e14e2090c3530b760604015854702a215fc090816900e2195c32a8aa315aa13ec27c8ac715b21b3438784ed0b0a19946ae831702fe101c2d48ad3135e0cdc1ff402b830216ec2bf80710cb2195c0158ad509f613e40bc8ac715b20d4c18a86cd1b9900ae0a88027030215bc2dd857f0b0604840b48071007e195c32a86530c96139c26a802b02a625fc469887b132a0f4c19b80a1051a17a44c3882b0b9a10fc0b182d115622ba42fd84f906da1db450486e3037207ec56287630949054e038803d09ce137418e83b28057054401381810ade0484038803d0cb2195c32a84e709ba13540bc802b135e265444e88f712e20f4c1d9832b090a026c02886b90f6900ae32c865702f2054401381810ade01c401e865509ce1374015895711920ecc1958706805716ec0c0857f02d227a40a880270ade160409080710c96111c01586d702a61dac192850515ce242c68886fd06f219042318710864b01c401e865509ce13741d9850b10f6167414685fc805700f432a84e709ba13541ab8359061a0ecc4bf88d310f60f4c04d802b0f5106060a881210b7601c401f86590cae195432984e709aa27644d5889907a60a3401081810b9217a419b817912da132c2238ad50bf61da40a983bd064a26421dec3d507220d5a0c0c4e700e2135432a865902a204844d583d3004e16ec0b4803d09ba060428283b3095e26420c0c02100e200f432c8655060e0bf41928991077a060402c839504262a8c0fe88b8877b195432b865913b2009c038803d0a161b540bc85cd066e271a0c0c0210caa196444c865713b2009c27d818106c60cdc4e383bd0b9a2ac40e18a08830313ec0108180864b01c401e84e709ba0edc1d9831d00b213ec0c0c4cb0779054609085bb02d201c401e803f0cb2195c27384dd03020ecc0a884890a1605e41b684430066129c294898f10f225ec19b833b130a17345588a0903720c94562452980e212be31f86d4894f00fc32c86570ca6138c26e85e9098e0cdc21489a912f6266c1c885a5159d110e273807109ba00f41d9803f0cae194c2718543006a129c2f484c7066e10a44be89770b4a110a253c54309ce01c426e803d0766129c01a448989ce01c426e803d03020ecc2dd84f9091215fc2a1803513be16ec244857f0a86139c03884dd007a06041d980350b3a00fc32b86530bd609d430987ab0ad512260198151030204842dd8489094f01c431f86130c2a1b542944489806613e4273807109ba00f41d9865909aa131c23b848915960e4430a89888913137403884d5098e11dc01f86530cae17a401986150cb212244d141518b7601c40a884c715a618ac56c84f90bee2b52244c3370d8d05462dd807115b6054427c8ad5077f15fc355415180e205a45518181158e16ec01e86590cae142c56c815102f21b3433283530d5a152418a4181830200cc28283bf088718fc3518aee877f18ac2dd4325820206c20c0c50509f6129c2dd41218b7600fc1dd864f0782060427d83bf064a15fc36f8a49063a0482192c181077600fc2218021069a0c940014443877e060428284fb0c9e0f041dd81690cb2195c51b8a49149e19b419083630dca27c21dfc18104620eec01f854d090a0d341928706877b3524513418180e200f432c865509ce13741d98181006a0efc2b6899083030ef427384dd0c9e0f041dd85bb09c61354183830305fa0bd41c8839512d22b2c50d8021030219b21dfc5bb09ce01c426e803d07661b7c0198169077a193c1e08231077600fc32c830706060bf417a8879119e12141a68353077e110c34d8a9e8887139c26e803309c613540dd8697062a1bdc4b443bf80661a6c56543bd89ce01c426e803d0766193c2dd81690cb2195c28c84f902f20db41a987230dbe139c03884dd007a0ecc1e083bd077e08c41dd830706060bf417a8443153e2abc1c886a68887139c03884dd007a0ecc32c8489088621e444383910b45122601984e700e2137401e83b30cb2195c2578391131e1a9c2e544438cb2139c27184dd09aa110c4c088d707221c82221c6590cae192c24485a30722263c28f828d088627b42b345a3959e147c2d185ab0a9203c2391c3c104620eec32c865509ce138c26e84d5004e15342b688991322)) (q (ReplayFast.packedGroup 6 0x2b9401984e709ba10cc1d98acb072218fc01a406180c20226006805f0005018626e84d508ee00cc01e84e7076e033c044859b006600f427384dd076e017c015803f1a860184074804a81e70eec69b40619a22018427640e9880a1f3a044c03d0caa0c1c18182fd05ea2b7c49583950111033e01e84e709ba0edc01986590caa0c1c18182fd05ea119456e8adf12560e5401a86150afe2642045c03d15be0e44564408986fa00d44e5898a80c31bf4382837f0f660fe202fc05f005600fc32c8657004601840a98343067e14bc0748abc80c3017c01180211472139c183801d0182135417a815f005600fc32c865706060a0c562808906860cfc2978061157a005c0ae80cf0d1a173c0bb408980be008c562830305ea0a0c0108a3900660b941e0869280bf00cc015803d007e196432b84e709ba017c298852f0042034419d833f029e0ecc0a9808914a22bb436a821b0782232a044c30305ea06640a98283038d017e0cc803309ce138c26a830706060bd400e80211b1a057c06081e300be0d4c19d833f02a60a0c0458089146227c452881c104ee1ffc42d80f30f89022618182f50332054c14180f50ce202240e0822914110226401887f01121e5a07ac30305ea066414184e31b1a040407a89f514ea07042ea85d113ad03d613b80fb01ea28240e087bc8203196432b83c11226216428e891481170c0c17a819902a60a0c26a815f0cae0c1c17e8a4912c62ba434982770116069c2e682a680bf0c1c18182fd05ea017c26381010d42258a080c19900be054c1a180e9860e0c0c00e81e30cd9017e1838303033200740f184e700420304019802b09c6135417a828300be0d0c21e80e9002e0574067868d02020f04528410189aa0bd40af865704ee173c0bb8a3081d300ac183830305fa0bd4524896315d209dc69f8ae71216021a05bcd0b1a95017e01084d5007e139c1e98348806700cc015803d09ce137401180e9158e017c488848c80bf27f405b8ad901d22b1c2198ad300be2b54015801700661eac69c8adb154616640e1810113ad02de366803d15ae017c56a857f0056005c01987eb0e2a148c2fa80b681d303a456c805f15aa00ac00b8165062e19940a884ec82cb195432b802b081903a6186803d15ae017c56a857f0056005c2ce86cd09da1fac3328715062e148c2d2862480bf03445638033039a2a8c27384dd007a0ecc0158659007e195c29783530a6206dc02f8d5d02f607d43d580e8820313b4332802b002e195c32a85f515b216f42138657005619540d24033820200840198215007a2b5c015803f0cb2195c0b2852f069a2b541dd8db10e3a0544688416582d22b4c2638adb0b2e05920b4c59b02cb00cc01e8ad7042a2ad4015803f0cb2195c68887291aa206dc2988ad51a6215fc0e0816513fa287c1b18009158e064c1ce828c82a3166c2cb86bc8243165c2764033805600fc32c8657006614bc0688353158e048402fc02b0cae19543778585062e1b3402f4121956a195c32c803f005600cc29881b702a22b6c6b48121033d05462638ad30b3616146b4819f04ea128a019c02b15aa005c55a803d15ae196432a84dd09aa0c0c17a8a6502a215fc019896d02d20a0c26384770c2a259a0b4c659121209dc2518ada82a3299456a8ab5007a2b5c32c865706060bd40a883370afe00cc0a98adb050609dc49285cd1235054e01f86570ca617a20a8c1010042029c00184e7060e3704507412184ee2992080cab506060bd408084c715b618fc53282830bf104764a3810f0fe9040626e84d508ee290c01e8ad7005600fc32c865505ea057c532810105662a143a58149106e20ec2a2811d1015040626e84d508ee19543298131150a1d2c0a4883d1076185c40f407d860e0c0c0028dc103ca033a038c655006a262c30b83da80af196432a805680970c1c18182fd05ea012c1ca8a1b0722012e01e8acd072628a2015c07d0056138c038852b09ce14241ba81cb05ea012c0c4818b0a0e137418180e50852131c12b40e9807a1bb203ec02b00e214ac181830704e501c601581b700e2048403e81f5030a2a8c15b817b09f2351408040b78f562b6a03ec02b00e200f427384dd060e0c0c03e83b31b2a13ec0a981dc80fb01c401e812115ae00ac0db84f1007e01f450f80b7154607f40bd8d4502d203a40a8834c82d301c4183830303ba13e4080c1fb15b102de01e807115ae142428384fd03122b1c56c8ad5073a15fc0b4407d805601c4278803f09ce1354183830303de12141a683d30202026c05b807d001e076a05bc005016d07ee36687ea82430ae409084fd09f213ec038802b036e13c401f84e709aa0c1c18180e9069a0f4c042832103de0854111809b03b600940fd8acf06562aca0fdc4f103de0854273807109ba00f427d83b309f214641c8803503f62b046a8863f0b362bbc263851a83f7139c03884dd007a13ec1d9839109e207bc10a84fd0a321954192858103f60b4454e832b8b263542168c2d1115a255c3d481fd088e11e41eb83588643048427e802b01d200fc1a682b9060e0c0c0fa853703b60eec27e80e900e213ec27c81b702020c8456783910ec61b22190c4fd09f60c1c18182fd05ea0c8454f817b1a8a164c3f5432189ce01c426e803d09f60ecc32b8655072200d4192856f11a623442cf8320864b139c03884dd007a) (ReplayFast.packedGroup 6 0x178e26b82f30bc6191a014c0290205189e08c87da8bcf093c2f384028057135c1798649005518963f9810f107112460878491107517fe0b5816d02de1f0408787ba805705ac0b6803909be0bec31d85fd005605ac40f816d021a1f8a2fec16b02da188430b803e805705ac0b68615005620822fcc17102da0bec1828213002201ea2fbca8314220e5454745dd8502093a2eac23504250aae155824c87db0dd41f683e705d11746154824c88f3169423c45cd844606c22e5c4bf02b516ee29f83888b730a742dc86108b4f08fc06140938782086c04945a5869e0f841a845a387160f7c1c6426184c209322cfc00b065d160e1b183088b030acc4ac456f856609c22b6c225043e0222167c24d0522093a15ec4d109a60d4415e834a85170b4c0cb828b059d05961ef81170806059420043d7815a02441eb80628ad7053c25a838a8acf344438e8db08a9b008405245338a1e0d8427d85328a8f07f40bd454582fe35ac0d04543803a001c027453989d2137c42084f509ee0ee229bc17102d614c601083cd014914ae6b5817a8a5306e42e3452393e606e452b451f8c56164c173c96b0aa10aee07f82e70575147628b81b28a3719d4076803081370f9404d44eb85320a440d944af86aa17d418b84af0a4d020e133808289cf0db400e834c89c70afc12744dd852608dc0d181e2898b13140af44d58b2227e2266c455089a0d3a265c517004611fc23e84b508720d42263c4cf09b60f4a108c38b078a0f2c088849908f5083e1078211011112be332872c894f0f341c444a586b224642c744a3847605dc1ac816889131444299448588a2182a23cc375069d07a627881e90321118e24b863a88870b7c32441878002061c0d8443f8c76171205fc65d0e65026e11c809b017d08261038209077110ce29f82db05a607ca206c53f071236241a6835105eb12cc17a43db87260c521ebc6790d050efe1aa831482d3008c0b443bd815a00ba1acc3ed0b1d0cae00481cb06550d5e24d808a8657064c1638194864b008c1a8432187be0f4a188c00910210c2e2f585f108a21842183c4c10c910c0e21d85f083a3006c0e881ac85fb145c4c642c183e60b040f742f5889e0342172c3c106fd0b4614b88490c210ae61d2835f01150ade29f82a78a2e008c0f981b1051b07bc169828b852608c213ec2dd097e057a049c37f0d0a024a139c2d702bd09c629f81f0846308f41608088845311a431341c7803e071a0ffc17102de006c00481fe840b05ac0b682b3025107fe0e5804c83f705c40b581c6839b004c0b6816f1b1d071e11180a2834f003407041a5871e0c620c6c38f00f5062e00a80e0831305b40b780e0830b128431c417787c608ec2c741698a2e0d320b2c44d02c712ec045412785ae12e4093815a827308fc09c415d818608e40f741558bca23ea0a9c4510c1d054636781fe829f0e9c4d041378382149c429819e823b07bc16a81f0822f125424d84008223020403d823f0181040626c81450832039c070829b1b1903ee0e9827d0365005e00b892c81eb005c13840d1802e04da059c0170165033e00b8a1c8197005c2ff409f802e36e2045c01709d5022600b830a80fb163c2c4823b00e308140f7403f823a20ea015c1110fc9005e00b802b007e018629f84f480bf063418b404b879a0e3201ec28b0ae100d63f48829021e24d2019c7d51016045c40440278e4a1d6c29388170bb9005e019803d09ce137400b80d10766009c352804b006a18fc57684c715be015e2328d42809700cc00b80d10112012a013c4e709ba00f400b80d1076600ac32c803f0cae14bc1b68307060614c401984d500c218fc02f81db00ae1b5402584c708ee022c2328207004d015e02f84e709ba00f400b80d10766018431f802b0cb200fc32b852f06a614c40db803309aa01c402b8477098e2b4456283150dce1ba468586fd033a08c41bc407180be139c26e803d002e03441d980610c8619040158659007e195c29780330caa192c18382f508c611a430a8991132a15bc2c0856d11a625fc11380a1066e0214415898702c6055421f80ca80bf139c26e803d002e03441d980610c7e073402f87ab156101862668034804f196432a8027115222d42a188b280bf018400b81cd09ce137401e80d10766017c02b87ab0da9015e32c803500ae01c44c481e70ade233202fc07d0056196401f8657002e14bc1a98531036e034401984dd09aa11dc02f84c7072a1d94568407d80c2139c26e803d002e03441d981fd00be009a030c01701a200ac32c803f0cae14bc1a9803308ca272403084c710a22b22030c9c9002e03440158659007e195c29783530daa373c568405f89ba017c26a8477098e000c0068a2c804f07d432c86551a1e015a00bc061098e00f40138aed0d4a033c01580170066017c01f86570ca6139c26e83070c7e01f41db809f145200d4575804b0bea26e42468275018628142b887b70e4a02b42938a4d03821d3c55f407d80be000c007807c804f018426380cf007a00ac00b83f30066196432b865509ce137401380f50c622bbc18683910b7a0ecc01a8405062219942bf865f132103d61df80ce81d307040ce40278c56009c2c98061098e033c019805f0afe18fc68887290a960e5436a8d490e75033e03084c7007a2b9457480cf15ce18ac31f8026819f01842638ae9007a))))) (q (q (q (ReplayFast.packedGroup 6 0x11ac23883c50116180c2f48443888617ba1fcc71f054609321fbc3f707f22fcc24584ed17fe199427b831717fa0d5434e8b0c87f3031c1fc84f709da19945dc80850d3a2c0a1fccbbb09162ed21fbc625176e17fc1ec8bbd09de0fe4276858507ee35a412585d304ea00740cf81b9160518961ec85ff018e16146b4800d0006092c00e8275161a06e40cf407d8bce0ebc106863300fa047411382e905f200e22ffc88f17a90f661ec8be08bfb124c24d838a86f30e441bc45f7837615322f1c0c51799178613b85e08b9709dc2e585cd09ee17862c28d69033e17760dc81bb0d3a2c3a2e6c48b04ee16146b4819f03721a7458845cb84ee13b42c286651ad20c5c0cf8353036e06e4126824b001a2c2c169801d0506041402945b98bea1a4427686a90cca0c24215876f0495153613b819f0d8208ba23fc40508fd139e2a684e71801153620284070a9905960b2838a87f313c434886f30e060e3c1fc8461071516de1d183888b6b2fec2458c0a896307d4258416582ca0e32168c2d10aef115c1ff456b8926022a2acc1bb0ab1156e3588d0b0d5d156612585578b0a09d46b4819e861313bc0428317160e0d4c184454d801a039c09f844a8a9300741b6834e89cf031c5de44d585660932262c43b07fd12b60be85a90a4d12a65e481f50549124634885850de61cac6ae85b30a9205fa247cbd317b2122e1c886f289030e445dd447f82de05b407143ad875a022a22cc23900f1114617a838c88972f1c0628bb68893363422e845306910f7606f845901cd0f660638bb0878709ec12540278b22009a192c513061503d600d80f48517141c14542b986ba0ae2153c2a705f90406006810086471654493431b8b22248a175c5910e990b8e1d3856a82bb169c0ae42b7856e0bf215ac50d0aed078600f85cc808b141400a804483bf078417f81de854b003425440fb8a1a03ea098c2b302610a3e29f838a84670b6401a422b85ba172a0c1c4570b71055628b832482a3143c273412d85c6131208fc5170305043e2288154820714fc0f940b18c7e093412582a304ea1c2c6e384d4810b0d5418b406d8b2e17da02ec481099e11fa01fc71d0d7d00e624b8638806b12dc324402989ae0bcc286864680230214008811f0022021408a80288067367c34c4029810a00440b5816d02361f5a008c16d00221f8c042816b0c4d004604285dd006600441528028802305c40b580850bba043c3c9801102da1944326854d1076155c2ac882900fe01744f0403389ae0bcc324817102d602142ee810f0f2608cc2a6801102da08ac0198559064600fa014c16b010a177408785ff02da0bec26f8029088211142258835106604b42f080390bfa16d431c402982d602142ee810f0bfe05b40148285051e0a2440c812d1026178c01c85fd05f6137c2db8638805305c40b580850bba043c3c982b50bfe00442a084e502c205b42748db305d6230c014882502a202c41e186e10922123c2458035020620cc2ab8025063615341ba851900d90f0e04285dd021e05ac412816b010a177408784d702da0bcc1e1882f066e20d42568649007102c60b085dd056a36cc0a886dd0cd605c40b58085021e1e4c00884d702da0bcc058805b00ba00cc01a855f089200fa0a8c17102d602142ee810f0f260ad4008854102da0f641ee80350a9a156c019805b02a11776042816b021a207a036c23307ba01b22a6c16b02da1fc40878836825b02140968944807f02140b5816d007d04b60b5816d0c49009e2fa8026810b05ac0b6812d0a9a021453e454d802214f42a6821503e51536008853d01ba05ac0b6812d146615340b5816d025a177430bc5db152d15361dd83c11b122a0a042c16b02da04b40b880851466185c1dd854c8c2f05ac0b6812d002214f42ee8a9703e608542ed4085810a185a310c21b0c3b0f042ed461783320bcc008853d060a089c0f945dd802205ac0b6812d0a7a07c42ee8a830716157428988e3002117760b5816d025a135c17986490bba185c1dd830105f60c141bf86ff0c2a24a42cd84ec8c2f05ac0b6812d00221d7c50881711b122a0c30b83c10a9a28ca30bc01102e205b43d689a712761fb430b805b00ba2694458855f12f11776179816b02da04b418082fb060a1774519861d1506119430a89288c3b0f346c445dd85e6187418280850bba089a30ec0110c3714f40f946198376354230ac43b080517e605689f68bef18fc2ef45e78a760ebc1c5435b8836100205fc0bf0c3a18543d240bf8f4618843dc402b8cca21dc18c401182d605b4096802b002202fc2fb84d705f6137c179863b0bce19241ad898b0c4226622f3c4d705e624dc324835b86b6185430b89348aef13e4300852e876f19742bb401189be02fc27483b302da0edc008817100f207d40b5812d00562a3c3bd8a790bee17e42a8873502d605b4096830105f60c1417985970b36186c30c8613152e24a42f389488bf31ce46ae86f4817f05ac0b6812d0056362429f8271071607d41c780bf152605ac0b6812d0056147c54740bf951e0e3c13881f50a7e07cc10a83bb0bf229f428b84f509f22a2c2bf8db1017e153a2fcc3050a7e07cc17981990a6e089a2fbca83151e05c40b6838f0bee0e4403f877b0bf229fa224c64906470c8c30e861710790c8e191881e8053230c22480288bc3135c17985e10c8d) (q (ReplayFast.packedGroup 6 0x11bc1c5433f84a20cfc2e14685933e170a338c39d062919b625e86488c0f0da4303852e88a30d342288350860f0c1c2f4466b8c020ad429a8243114107fe34886a900d903660ff80d88cbf18042e144518a6e0f3422884a68cab081c0cb46538c0217a2328c46906f90cae34380908397165c67a40d9865627540e580d90366065411a82db09d60222327c4eb002d0a9e11182a68c8f17142de829d02a5190e2fe83fc8c83165c62946278b2e325a07ac0d913aa08d407a407d80fa2d62039c39d03fa01ca2f0c6530bdd17761a987668ba70e442da405b83ea016c0f78215011916de21d835087a30f441e4808a8b6b199437f85b38eba0c522acc3c11a6d0b260dd82c8810302042a4454f871a153c1c443078bde0b7c183454f870205a417a81548a9b0a5c308452b85ae056a01fc57f007d12b629584fd095914ae63484f918d912b62838c9a895312a427f84f718ad12a662a84f918b51246283850518c5123e28284ff17351166261815a87f30fe427b84f9193d0fe664d84ff19310fde0dd852b0d5d0b3616681f087ab141c27f8b8887332da42808b70867f17cc29342c982f612c4357426d836a0a4c0d841d983b209b40c7428d89e213bc111874f03c20a3406e423b836206d414981e4842f070c256421186aa070c2e3407389da34443f586650e5235140398314807f15e401f86ae834f06ec0e18b42831b0a043a7407380e6153a0bac2e102b501f6254807c826b12d44cb40b188560552040c02302a207544de81b3021e156203ec07d04a2020427b8135016210141ff842b087610d43058175031a156c1ff843b09ee301c2f08bb8831b13dc5f38be317d217d40068be30d3a000c0ef8b07067e070c1aa887482eb2f3c5ed8bd717ba2ebc2a681c10ba504d603e808109ee0944058864107ed02c603e808109ee09440ba80b109ee094409a417580fa020427b8bd70c9e174a09ac7eb1a8a17740be4101837606e458740b197ce0fe45f14081816202042028401026a0ffc34e86510872003408080e1027e11f209ac3ff086a10e420084f108d61a7432880c102da069a060c3a301160f141c4408184a204d424783d50732124434e8b11037205f43588d0b033e020413b8bba810302c41288135091e1a74108821708760ffc186850b09e2003406d8081040611640f7408184a202040fa877d02fe1adc0ba86650be60c64060818c842f2fec58a8c0b072206e41164211826a09445f38be50b662f7a09ac2510c86191c128869d061a142c3f584f11a8a348410b817f02fa0c5c2f981f5036e0d4c0bc81ef047616da058c251016208441fb86270caa16d400683910fd63514690817d062a06dc0dc83530592007409a8052842302c41288399091e0f54248869d162206e418e40b18d3a08441648655016217fa164cb0d080e2c4a10bcd450e3605f42d881b9162508462ff830d0a1609442788217061a1a7400682c909e2196c48e8089040615bc108838f0de5085e17782ff05320a7410b45b597f2101c5f940bb81760f4a0bac6b70d6a199439585b10b6903060ba80c106ca05e210bc227042e16da108c211071116de2788319062e0e3c1a985b70711196e27882af049e0b6c0f9465985520b1c0f84657871a0e24259849508f519565f3840717c1020603c880f0101194e14e86108ca30a6c229c4531b190fe61fc87ea8c9b0d54326464f9b9a0212326c1c300bd0eb60b6817100f10b2616482c7075a0be416482c7018201e2321cbdb0c862f62325c6770d6d16ce68986eb0e5616ca0d7c281035d15460bf85510e521aca323cbe709222f92321c7eb0e3616ce31585b28c83190c2038be10c822ff2321cbe7180a19060dd831c8ab706ec319817d042a156a318c1450101189e5ff840718110eb604083eb00f10e8e1d183ac8c4b0b4c31245fb89de17ea312c2d505f917ee21a84cd07fd139e162863880fb139c03e45cd838612ba273c00d0b7213c4126824b04f20abc27345cb88d2350a0b1c38d0b46058a0afc2e102bd16e60b7816d01bd156619b8559066e16de45081788b6b30246898bf8842f07bc37781f5042d156611d817889cf0aa4273821d0111139e15481ef04060222254c0230335111e151875e87f33514690871b02fa0c5c29085b086130a04125407d80fa0c24273840507fe10e400681c50802039c0a2847c87ef2f6c2038bd4861311fc20284e709e200341ff80e7000610e421a8145068616dc04540b18b0a357427885b480fb0fdc03e83f9061215641fb807d07f20c242768665016213dc18b83530b0a3574379838f09de111c1a7801d161e2ee443780c50951111e21d8c070b962ee2058c30d0a160e6428c85851aba13c427780b1088e152458885b5837221bc2588d50888f2fdc21d85b50b9a2eea058c4ed0cca0c5c348872b1a2235fc058862b088e16b2184cbe707aa13dc5f184ed0cca0c2421d85b917d10f565ef848b17c90e665fc848b181102c637984ed0cca0c5c1ea86910e56122c24883990c56290451f82530b5a093405882a30bf6188c3b586410e2d0fe65e984ed0cca0fe427b8bd7010a174e34e8b0487f3344c5ec407d87ee13c4379838f062601f45e580c5177901f627886f3071e0e241e283f909ee01f21fcc4f10de60e3c1c58461061a142c1fc8a4b0ba602c460545d3887613c4277838b0712) (ReplayFast.packedGroup 6 0x27cc056802d029a04343c3877f0f1a094c2208713015d00b6056817102d605bc04787810d063514690817b005a0c5a03fc38f14be05c40b68a6307260e445068a6d041a01fa02dc52900b628bc23f838114be05c40b584e909be0d1450683b50b720c6400386e913e619f405680650abb1e44086820514a5016e2948a2f08fe0e0452f859d09ca05b426f816f01c60d142148a0d0b720c6400386e70dd227cc6b3867d015a1f9c03281f50a7e07bc02d8215021a024452983bb0ccd14a623f83810a52297c0b8816b0b72000405283bb0aba0e4c29b8a628abb0c6437486fd0a6e0dec5314529868a28321d9c07b00520eb21c0c0150b710d1600685b88687031c0628a8686830c0417d830505e627cc4b1835514bd0ca62898686845b06e40be4213805a1e02104c1c30f2907ae0b6816f083a062a0d5c32908010466288884082270d8450b4075818a2a0a015ca7f018a297a014c30d09d2137c10481f5071e05ac0b68029005604ac054800700e902a61a18a7880eb05b40b780a8805707d41c7816d02de00ac03a80a98b72038412884050cc101d6003802880570c3427484df04120d041c08a570056031453c402b8a7e157a014c3410a7e0c3427484df04120e3c17d830503d60e0401582130aba06ac6f0807505f60c14109830d09ca0c040b5816d09d2076c01488e30a1e0dd45548355068a200408687de80530c1403a82fb042607d408988e308c204640548028823302a455d411386aa0d142e3402982d605b434d802915861c2c31f811302321f72054c1f502e205ac29481b910de0d544ed86b704ea19fc12781e70152143c51287e7148d06ae18684e909be08241a081eb070200ac17d8305042615741c7872300eb01d41028a7880eb0ecc17d8305042614fc1028a1103ea05c40b588e300ea02a451987e70cf619f433a86b3032621bc545851114f901d617981e7049e06ac38e402b868207ac1c0853f061a13a426f820903ea0e3c03a8003004608b401589f713e6199c06389fe8057000c011816d02de1c9c396802b0d6d1cb6437820514f91c9e29f8a7914ae157e33380c7154908b61a1816d02de031452d85230b720384128840504590ece10289f68687031452b4341861a13a426f8855076507ae0b5816d02560c3427484df041207ac03a872702d605b409580030a6e3624011834308060d042af80c50e530324533455f94f228cc54381b90436166c6a8434194b6031c55b41eb802207ac0f3830d09d2137c10482fb060a084c2ae855f06811c9e4fb8723818a27ca390c26b04950d160e181c115350d061a08d89068a13d21a0cd8900c21c8428983408e4300440b5816d0256356c13584010e410d06272850f0602183c186816d09be05bc07185bf08520d042014721861a0e3c272830102da137c182816f0852038c12882471b5a06b418082fb060a0bcc3908929018a299a390c0c714ae296c2918a71080e08b238ec6df0e37144c27a44218842109404547178c7e15d212dc25b04951c4627d8534887b12ec21e470f88ae2012386c4270a0a170a30dc3931a490b5e16b861a89c70a042718308835f14540d745778a2a0a040d941538c1e054c2bb41b3836608dc0da46378c6e118c477863a8e0f0a6c12547058482030a24ec44d093a022a163c2c704991c0e1698282851709a4145401b8a2e006a318c2470802036c0974453852a114a1d1c3ad01160e8c318465989e219642e846f784f609741254147880a039206fc0df01ca127c0a346f58a1e13d2376c493096e022a375c1b91ad9119e375846708d23392375cc8108ca31fa2c6c58d18ce1194632458d88d2119c65c415b84fe056a2c4c3e303f6145c29e81e10b1a073c2c441f38a7e0abc11081f28d8f1b1c63a846919a11b1e233846518e517f62fe86c68dcb12541c0847c8dc714fc0f746d58daa01720c3c21d030d1b8614085150be11b7e127870d04991b76635862b18d90b3616681288daf18fc63746d588f612542dd46cf8252186e16e824e830f07240c3445981461164053458f8c36084a1f2c3f10b1d061e10083e509e613c40c346cd856607b21f2c201043a07ba145c28b049904461ff80010a0a0bd204cc07b07ca0264088416589e60592363c44d02c51b06249844d0966022a17ac2f506651afe40285c286fb0e4c1be42f5866a0bd420046bd896e100a355c4bb07a50d5e1998331089a0d5a258c1fd02fd06760dc886f09620672335c50d0cd503d627c86aa81b3141c07a40818a2e020204dc5170135006e00d80d88c0f143c303418d8a2a0632350c4f90d41076600981d885c714ec17146b980161d4a2a4c50f0a910a9e09f81288083010411d41fb804607ec15343bd8e1202120c9c35503860ef20c8c36d0a69061e0c8818703250a3600f81fb05191ad635a84f90a22020427b86b58a2205442a4836d03aa12ec44585348d2b14440ea86948137008c04d46ad9b1a13640a346ab8a1a05441b6866a88a30f340108450813705441b681d5000e026a354c3cd0eed1a9e22685ee8d470fa435146a58a6a1a8e121858c8d4318042de469b8a1a0182164cd690591082e29e820b055a07c204dc1b10136014234cc4bd0c8911be29d846e83bb0fbc1ba405380a6013c12081dc8d2f02dc373469386d60d2a346c39317251a1e29e884888df0f141e5808b0756))) (q (q (ReplayFast.packedGroup 6 0xee28285c3002a011407282a10076000a1a0c5910bea275a148c3c107260dea138c291020609c421980168657145c334402f815a192c0174313802a0cc419983df02950c161f883eb05d10c0e1ce86f28603198c0be427387262362095c12b04e604ba027c3ff08c2013a09bc68f026e1b0c2d484c885ab000416a411588ea045420142fb88da230217ac41d09890136026840285e710ec625411589e211d408a42d5827e0262166c403022b045420042bf849a0b3c00b429f89f6044c6aa853300020a7c423885c857b0b4c05440118022243a15dc41f07fd0ade12182b685730dc450b42b78a5a0d62156c2a108be363201dc03b08b90a2e24d83e700c50a1615f82d500bd015e2cd805684a7166c2328d36848f09e46d54147800205f418b8251028d08c62078062842713c4279884c821b106c086420f81922c5a104c36500c5081622a88bc82c7005420e816283f319bc26a82b30d3e09740f882db002d07de25a82bc83d7145c0aa85a5096a018a0e6c1491b1506a625a8493081e018c0338866831712e425f840283130ab416641718afe0edc2b8416f87be0dbc198413587fe04d4201405186da0074028416d8b36189a0b1c16307fd05ae127824b0c4a0afc02f4165838212ba008c0110515058e00882f482c30044327414d80220d5a0a5c0110841046e008849c822b00442fe41118022058a086c011022103b6008816481d7004437640d9802211ba068c01101b1033e008854e819700441e840c180220302059c011041d02be008856c81530044118408d80220ae2045c0110819022600882b6802f004400b407f8022034203ac0110165019e00880ce80cb004406540638022022a02fc011011101662038d24809b00442778351096a16941ff85fb0ad500ae008802d005600a2016c39f071100ae360838c8053143c6be4011840a01640f58205005a0314026801100520ebc29b802b071e28cc50881cd0152017c5458063062a1b9c33a8193006e27da031c17102de0d4c1aa854313ed017e02680290a7600441d7850f0a7100a60268011005600a427284d709d2137c1dc800d0745013626f84e900220ed4026802a80b7107c13585c480b30d0c016401180ca00440158205009a2842008c4d709be016c102847d00560c040b8816b05e600440e3806515060e4c0318465150e100c02f843b050500460168011072601d2008c02d00ea135c26f847d00220164519846900c5016602c802d05f605bc062805f00ce091c05680df000e27da031c02d02d605bc41480eb0f99016e102853700c6135c26f82f300ca28cc14785bb08c211ec1dd864900b629f410d807f03421b0c0d480370bf2024203fc02d04ea09dc54b85130605016e02d870b152d01ee0fe851e805708140154067805a05c40b5816f0f2203ac3c140638546018a032c0c50059018e0e684d709be00440b5816d025211f4126824f04ea09442dd8271020607d410a8063005a031453e854514f1018e26b84df002205ac0b6812908fa040c10a83bb049e00b414080c50c2d017e016816b02de017c40a80eb0f91017e016816b02de03dc07687be809f1014692402d805a29c40b6816f040a294c0648a6704d6107c071404d801a05c40b683b2805b05c40b6802d141a003403d83ad00520132016c02d145e081452980c914ce07ac29b8a5f14a6016426b816b02da13a426f8a63076a0e4c02787d9022a11f4414404f94c60e4c52984d702da137c086811b08fa1fa2016c02d009b297c0f5807e805b00b402783bb009a017c102853f0b76294c1c7802903de0c6410a86e70dd2359c33e808d021a019202fc30d00b205c40b5816d09d2137c53183b5072615743c5402d82da05bc202802d14ce101c0c58a5e805b101402783bb009a00b40b8816b02da05bc0f580e114be004c003840914ae27cc1028a5300be018c3c5810d0f21018e1c9839d14c62684536405f94be016412889e302e205840b684e909be05bc1c78029076a0ee402f853b03ee07e413881ef048e08540318683011a052c086877f0f120a1415d406382e205ac0b786791a8a3484032817d062a0434109405b88761b82027c1cd040a05340268a57005a09440bf86b70cfe019c0278a53015e297c1ce8a6d00b6018a0a6ca53009e295c02681f503fa018c536408f89ee238a031c53d005a1014128859d05f6137c0f782150c72164c19586b30dd21d540be80c90b62299c20e8a5f06320c5c1c785210ad213dc534404f809a00b4128804f03120004003805b040a294c52b825100be07f4536853d03de07c410a824701221a0c6a2817d036e148c28e8a5a80bf05c40b5816d0f1e04343c2405b94ae07d40bf82050d621adc5298d670cfe023c0868062809f05b40b7801301c101360b6816f015a27cc00380e1005a101405689f3000e09440b8816f0d72007452f804d009e06dc1a9805f00b501fe102807e815f1074394407f94ce0324529405b839a295a016c02d002616e2016c38100b601fc52f8345141a0e74536853b071e14a4517859d09ca0c040b882fb09be0c141798a57005a16e400389f30c7202b42b484f712c607941f68341041100b61c0805b00fe0e3c52f8345141a0e74536853b09ca137c2ce816f02da295c07184290626294c1cb839b0a5228bc23f89e302e205840fa828f0b760eec1fd85b9000e) (ReplayFast.packedGroup 6 0x5f457a8251049609340b38702886f049c21b85c487cb1fac2c28d451ad20f921ccc037073117362cb8584886f10ac277852f077b09d40ff4399880a049c21582bf0a0213fc2a78437037617e41cc848f16e62bfc1de8d1c8733153c2fb839902ca2bc221bc405057e140427f854f086e2e7c5d58b01010a19944724437824e101421582bf09fe153c21b848f15fe02143328120886f153c15f850109de10dc2e1c5c30a5d10de2e68b8c824f0afc28084ff0a9e146402683ff0806008c00e8405086e049c5ca8b8d172e17362e68af4824f007415f850109fe153c09385f9973e2eac580850b86aa04dc32641278a9e06ec28c8173004600740ef82bf09fe049c2478b7315fe34741aa81470d75049e2a781bb057e14042fa888d0a162da42db827703d6094412680f9024e201a285c591037605945788d531a3908c6238846b04620ffa15fc29716fe153c28c8173057e1674285830d018a0e622f7c27703fd17b60638b728b8f05f40bd852504a207d42be824d09be0ba22e2cb75018a0a5c5c145c384ea04ea2e0c4ef080608cc2f445bf973214045d1454f8af613dc5b7829709ee153a2dccb79018a2d9a2dbcafd0a022bda2d8cb81018a2dca15fc2bf175116a613a89da8af72dc4062829716fd0afe27f8b7109fe0afc20f857a857f167401b856d057e094427f83d50af5041e08383e887ab100427f84f9049a118c0a94301837609dc18042bf89fe16745b884ff057e123c1aa83d50af7031c5d143d587aa11143588675038600c407e82c2891f123c5d48501173915b657e84ff15fd15ae2868034807709ac01d4567885607fa2afc2630555157612786310499153e0628b7c895310ec02643f98d6e1b0c0ce42bf852e0fe406284a8852f13c432d82be82a70ffc12585c1052e17940a945458dde23522a1c04307de030a14cc2930532092a09bc2510d8a04da0d2c4050349148617885208a730a5438344c5898a092a29bc4ef036914d62fa859112c114be01182d08a5b145c1e842a18046145c1a682a1069d14a613c805e8a470d7c21a834e8a43090422c446f83fa11ba040c4f709f2020228fc3bb042a159a28ec21b0acd0b266ae82c888af14d4351852e868b070412c42df88d6018a15ac3911a260c542028353056900d630083450bde0b7c01a43098b7e171422b899e857b17d4479822e836b008c1848281036907ae0dc8300832f124c26681ea8107004c27e826712b2020c12582bd032d09be1378166888b070c0be442388461afa019c4450065072614981c887a30d8c1e8410f89fe043a0f1c2ef03c500ee213803a83d7008c0f5450985621b3a262c299098901e600680788037002400d44e984d61c32273c4b50dc90986154826089cb13e432f42bd85260af2231c2c508c50dc624a83708517115414544df892e139a0ffc59703fd12f62f784bd0bd503ae22a843b06ca0d14075840280e3087403844a389460c4a0b7c50f02dd0c3e29f830e89af1a9429744c987c60f4a227c44f07de018a262c23d1b51130e24a84b300c512fe22e8b4903762cfa15ac6a10c520ad224ec51308760d2224dc40d08e6018a219c309050214540da41838496100c1ff84330be214340c142bf85661a7c15f81f084bf097c132805e87f7031461442c384d6093415d841f008e038c02483fb09320b0a1d3c0c718510b8e01085130b6d053e28083a7029e0b8c1f0447f8a2614fc21d8307008a11ac321404587960f140318457008911be1ca897488bf1fac2bf8d7487c31f3c44d83e1029511361e08bb08167017c05981d783ae063a1e1c25f0785102e15982708573115c15c43e5833e0cd6255817c8627008c28b81b080f304fc03c429f88ea0e1c1e583c50802100c095844d093e018a144c50f06c213ec29786070c06115c14f41478ce63514690803101fa051a046c3cb078a00540a58313011a0cd20b7c36102dd05d630f857a814b02940ba80a681ff07f43fb40338512102c01980fe848b09141f2445d966e32c40e08ca485bb0b7402f4441873e018a1f8c3f112b110f60dd8300886f115c0c1899f049510ce12782330bd9076e30084f109e60ad429a824303b510a62cd87ea85a3092c0dac1b5049d00b61e2802c821f13dc27884ef021e0b4216cc5ef0bd60b6433641b5836606d42758284884313ec0b140a989fa004c05443fb87f60494071440d88061004175c439082a018a04bc591012e0baa204c0150a120fc613380a904950fb627785c2878f0f841f780a486df0f1c1c4416f89f60d3c1a6816f09f60dba1f4c34f087a0d32050c4c30142057a1a1c4fb068505361f4814c8357141420d832d03560cca1f3c2d507110f4600e858305420d321dbc3950d91027e12d8267049a092c1ee8187013d0ed6259847c87671c3c30541c98506072402f41e385e209fc0f143ad8b36165c68143a38b26166c675439b818a30f212dc27904b50e5e00083818a2610ec1b9c40307fe0d461a885a5096a124c266806280e314f40384371896a0f7c031436f897605321acc4fb001615241b9848d02a2113424d84bb02de018a0d4c3610a1e13ec21d834f0692000408981a90805065630084f90a1a0c1c19b866a81530b4c0cb8195052602a21abc4570d4d0d16286865284e30934138824e868721744388361054312ec189404588020ffc235843700c5)) (q (ReplayFast.packedGroup 6 0x124464683ff080a0594595800907e112460548513191e100c134846102460932054cc8b07fe100c2028351003a00845958bc5043603a2008c309191210ec64780a900260042054c0a919190c266328309095a144c24840e9810a1c2407444ad991212b464481e3191631cc0dd84af07fe100c2028351003a2cac1aa80850c9a107c3738c8d0e4a168429344af88761242065c0cb06990c2663281e319160c2428b84ae8613322463283090985141e09d8c8c899b008c16882750ace041a261c1e3191612be639835783760f920f1cc8903c60d5c63944ad862212462cb8c8e86af143c184c02305a2041c18882750ace323a0f1c1e3010631920f1cc8903c6323c21d854907fe2cac0dc841f191a0c162c983e4858b06e41f241e38b2e305413b83e503722cac2b38548839309a4283890f0612078c0e482c5049902a663985c90026099c4ac824b05a60a0c054829519160394202800302ca007459541b189f21bd2067c35506ad00f625784ff18d61674256849109e213bc2668bc109861454632869d0fd615fc592871506aa0c1401e8c61036e008c067851f036114562668bc109fe31ac248850b8782215a266c4ff18d6124427784f108a23194010839109de1eba261cb77092213fc635839d0b3a12b427884ef09da25d433286ff03ea0efc1488b2518ca0074045851f03dd13061c8804e895f12bc25fc8af18cd12be257843b0576164c63644af8b2e31ba254c05f039e0a0a156c2ad01c9032e21a80ca88bb1304322443f86ce018a20ac5e90a9a17c2016c35d078a00b420a843e85d32d0c5a881bb167505de2b482e909ee05da03ac505083622ec03a832c887f13c419840e1802a107412a832f06c600541f6841d08720cbc1ae8337067a1034031849901c11056000838909e60d3214fc475053e0e1a033c5bb00ce0a3a1afc35f091a00742cf84ef09990bae20a82eb093604d41a443ed881e0d7c196832f000217ea1efc2cb0c1e0bdc14e843e85970fb416585bc870b00841a543578afe0f7a165c2cb0c7501162898045060d0ae642e83ab00020ae2088c435087204441ab838509e211721abc435078a0bac1ab445d887210d4088838509e612a41ae845d10e512a621c843502220b7c1c34385805a0b7c1c242b784860adc45089070b15123e0fa87e6853f0f3414f444f80420294227834c88bb000419844498a0a191c24b835a888315fc38b43df81d2214c182433386ba0ccc196800107be21ca1d5c50f06c213ec26b41ab86c206aa1d2c0a501862594178893882230e9422040d9822214ec06c8388822314ec1d583a10986044221bc4a7092a012a1eac38f00ad0e663808544809f10ec027861480a7005400e836310fa035402941078a2e0ffc0838402857f143c2d282bf069d0c4628a86150876041c1ff40ed88ea03b214dc4bf08ba0c440e18cca81cf031c60940e181ce0a6c0704397818a31d21b4c4d109660dd41a4435788020b7e23882de866b031c0648c12863b30fc0628c80862306e422e43058382149214dc29b08910afe1b48062850b0b6c16982f105da163c0f6427b8a2e0a3447142258b220eb210fc29708f5005e10f8225002e0a140f8425f831614aa021c04302b908060dd859707c9075e004820103ad085e20f83d483cf06ec345419796ce031c5c7417184be17420b3c21d026f0aa402f41258b2e18fc0b8410f80aa15ea04fc10f0026027a087c4ef13aa099c4ac81e70621041e011819680ab015427784f113662d9402a84ef09e226cc062829716ed01562a782bf09fe0154083848f0a6e2e541808399174a12a421d801d07fe15b42028084820f0afc280810716d2043c06385be821f041c15f85010a9e146427f80550a6e2e34277861509520e5c21d801d07fe16dc087831d03d5043e128824b049a09ec1ee81251339041e2a780550a6e041c0878b6716da12a421d801d07fe2bc4202850a821f153c15f8055020e0c1409b810f003a12a40b34137845e1cbc18081bb06aa021409b821703d6146c358410f820e0c140dd84ff0a3213bc57d843b07fe043c3588d0b0eea0c7613a824b06ae1782087c17d04a2092c126810f0b8108be6ae8d69045d0c1629b8b8f0c2a12a41cb843b003a0ffc57a84050c9a094437b80c5049a0f740928b7886031b9c3778d0b1aba08ba083c0c7020d08be0dd83350ee9041e064829716c5015615f84ff045e17b42a78305038606dc1178055057e0c0428084ef003a0c7421b86650d120d4c0838830886f16542764305806e08bc18282bf073313fc2f64305845e0afc2808305063b031c5b44305845e0c140638b74860b101c2a784af0603031c578422f80aa2db40b3c0c5052e2dea093c7151a8a0d540e18217095d01562a782bf024e1714277805503760a5c0b382750a5e16e20b3c42b09fe08ba02ac54f057e049c1cc85c5080210ac27f805508da059c117c13b0b61059e15f84ff09de09d429781670b220f942dc4055857e171427f843700aa09d4125825102ce164418e416796e609dc5ca4055886e049c21c843500c6153c15f83990b8a1004215850109fe059c2478b73172a347418089db0d861aec12881f50cca351438a824b049a0b4c26f8283060a14e41498055062a0e3c2e34055891e0d4c1aa80550ad9059e2fa822f0eb21d846a287151ad2149c0cf8b8d06aa) (ReplayFast.packedGroup 6 0xd840d48b2d016a09bc162419f8842319a075cb6304662eb2008c0eb002222bc2cd81aa82cb0a8c31e86ca81d7004445780090b360b140b282188023004400380eb03ce3202075cc810876006c1ff813504ea0b8c24e8bc301d606fc642401180120a24008819f18ce32446498391056a2cb400e822f06021c042d942b586021dc20cfc309002300241448007056a319c649831304de18040088d0b01ea2cb40dc819f04ea0b6616c824e86270b1401b8b2c856b0a2400382b50876152400d83ff026a09d4202849d06a603ac18b86e70cca342c0cf81b911ca2cca15ac04d18d50a2600382b50612319c648832905110c260f3800685d7101413584e4856b13dc29e86f485130d5c137c593192900d621d80350c29079e21d840307fe04d44cb8351093a260c269801d06e906fe2c9808683571fac6a287fd03763534255868a80bb031c60d404d89820022008c6e70e660ad2003c011009a045c003404d8f3631d2008c04d000e045c008404d809a06fc004800703560fcc02e81e704de00542e684651aba0a24156c363003a0c4a144c1df16662cbc2fa81bb02fa224412883b283cf01340df8007035609bc01281df03720fcc02e85990012173423282ad1aba09d40f3817c84df141400a842701ca13a4135842304de183a116c50507a203920dfc1ab009a06fc003410987aa04220dfc359037e08660638b16837f166416241ab809a001c0d5822d022f038420e8d81022e0ffc21c847c8357165c1ac8421165a06e4204412390820d8427d85530b0e0fb4175832c81e70d8427d810d083606ac43884e706590136457804c80ef14cc03b8289117d01360038c67009a31a42cb809718da17d4348872b0aaa1b7418d85ad04a2101412583ff04ea111204bc41b11760d6c22483b4809b319c2108006807b09d419c40118612325a006c0111175001e0048007190e318c638800d007a321c2148d45009a0594594404d8b2e025a006c007190e31c46318c81001a00f664181bb0b9a35a468e8c12801b304c13b800d08c2159c201400d982609dc2cb8009055a2ca40798150800f002401e800708ca0fcc0b684ed0dfe0df45c1800d1a4e15645e64007807a1e6c026803d07e605b40048123043211942148d21058a06fc00e831306a61a245038315080a0e440038c9e8433119427686ff06fa17346b484291a420b1410c801d06260d4c344868703362e02189c1530699086659781bb1a3a2c5a0f3c25104920a8c36585cf0bae22442428888837b0e4c2da412387e605b40048123001211940b281bd037f0d1c59841bd8852351404b412387e605b4091416582a2054e1dd82528247119427686ff06fa10a46a282530776054404b8af302461d7a04bc16505590136457803d807a31bc64b800918fa013464e81bb012e32841f2859319461c8413a8775087a1b0c1288665049a344c15484050c6e054a04bc8e309fe0f9402ac5931945013663e8009011e328446d859319461c8413a83991ad2067c6a581b9179a006459a403d801200f463a804d18ee165c630805518f21fac471827309fe2de463d869d024e2c9a02ac7eb1a4201cc3b88b790d3a2c9a026c03d18ea023c63c834f001100f6004809704ea00f4633816d0986079c648403d801200f4026805504ea165c2b887eb09da342c69086ff11aa0c4a02ac0090b2e09d42b88d0b0a8209cc471805511ba18ca026c597001200f413a808f09da1bfc156800904e601340a883bb037a122c4788378837b1a745bf404d897a002201ec49118d217346b482750d1e2c942cb85710eb6197453d8a77003a00f44718c0f18d6217c68e83910dae06fc0de857f08be01b410c85750c5a18bc216843112b500f601e804d088a31b204bc4ad012e319c116cc91037617346b483f0812f025c2cb85851aba092c1288d4d045a12de01b8b2e895f1dd4597409798d2165c3f584ed1a421bfc04b84af0011025e125825111c600f4636833f0276254c04b44ad801212b425b816d0987305c13b82ad165a054437883bb000a06045bd44b7896e12b225ec4ed0dfe1fac69088d5166112de2cb808f09da1bfc3f58d210b0a3574004824b04a208b446a8037166112b62568c66895f235463544ad80121246047834f18d51116215813a881315c468583f19a3a305a1a7c59711b50cfe13b8c0e8673094421e43138eea3262184c0c71839032e01080cb069d0ab60dc868a84d309440f542558b0a1fac5038d5d0e2a101419f817c81630c4c195821504ea176c0ff83bb016108ce0068d2683d310244ac41e3837216143458d5d04ea0ce422240b58a1a180405a81db0e220bbc14984bd0c9217aa072c01509d209ac21382ac800f001c1358721019a039408287028393094420284e4801300240638c148307067c0b2c4ab0459034625b89968153004c1f8401b8806093c11981828013322400d81070036145c0048c7f03c6322c644842b087600446468c8f0a2e170a00dcc731912002463f81e304aa006c2778162803710ec6478c1504ee10ac6458507002310ec21c84350a0a106c224833300c500260f18c89061a0c2400485170046004408f804d003611e422a83fe8023002418481e3191210ec647842b0046145c64582d104ea141c28b825b1aee09a406881c903d20c4a004c30903c6322c6448c73002202a42778513191e)))) (q (q (ReplayFast.packedGroup 6 0x1ba437e80c5089a0dfa077c3ff01ab11cc15984d50cde036c3fd812880eb01b41bb850f00ea0394234894301aa2fa42cb808f068e2f9206ac46905ca1bfc06280ee80eb143c12083ff080615241b9820908c211cc22e840500ea0eec1bf861b0dfe0ddc19080d481df048461d40d582420b545cb4075999e30bc03a84d50cde18fc07c80ef01aa1fec3e142418cde09f415986df025204fc1424075999e0ef4337406d86ee0c4403a806c82f3142c614406d86ee05e4072850f00460b4413a810708560c441bb80c5048205a41dd84c70996100420286d30df61be437f875b1a4201b4689812104d101b60368c428483041c215850f00460b4413a80c506220d4c23482411a6a07fc134c08f18b909060ff8c428413143c1ff840306921154239846d0411046e24b811b080105e6120851700460b4413f8279020e10e421a831106ee0cdc1e983e302f209fc13c826882f303ec0bc855f0951090628b8023020e10e421a824084f7126c236840c84830d341b2824084d313e424484a904ca0aaa12ac0c5183d094e0628c3480eb008c28b80748483018c2368240848f2ec4617850b186d09060a1812a845f018c23683fd093e04aa102c46d11dd077642e8871083610e419983d280eb22044388439098e0c841e983e300ea01da04ac20503ba10e4052404d8a1e10e40264079854e025403c41fb818e2c720cecd0b1a8a06720eac1b90119073e1628b1c839b031462541c78782086c0e6825883830f041bd413b97722efc09d8bbc836b03145da41af8b220b120d5c4610c2902ee0db800480a3080c02f4005800a05442a48051097602ea0c1c21b104d05960cc81b905d1044e69782908057005427d802b0225049e06488ea811b1adc36181828057023401540e7852a0a0a023c0c5163d002e07380070016049c02380690a2e1b1c38582a3024e16643f58d4509e6120c0f840478a2e3182005c0e7001201a40238007012e144c0b6816508ca15645e680210fd635142b88d0b09da1bfc279819d00062cd4002800b17060df4643416582ca05b40d582a308ca1c2a0d5c1bb0aae093a0b2c16d058a12da073c06918ce001c073851302da0c4a093c5130a2e31f2079c51318dd039e28b8c74812f12fc034c0690a26001a034c00701e601a428b859718f901a6079809701ca001c27780090a2e31f403487eb0a2e13bc0b28b2706aa070c09380e682cb145c00e81aa81e7001c0728097037613bc1f280f30b26009c65140f3812e0804072409798de039402380070a2e318436b80f318c6025c636833f0a6903ce003851718c231bc2cb800901ca17343f58d111ad2348437e8165178203cc59281c11a3a303a0b2c59702ca0f0428e8c6a81cb011c00384ef01ca011c63480070012144c64e8597035e145c63b41af858a09cc597869d16f906ae139874916f10636164858481e7345c5bb8393118e0df2073c25518f503960b18c8280d3058c63840478a1e001a013c05b008e0334231805b008e0aec31a83b4800f001c0da802680bb001c0d7802680ab05a41f484bb09c20f4a013c06901ce009c0b68597012e0152013c00701ce06ac01181c7004e0d8c2c1816907d212ec190835e804f001c07381c70356002425f818d001203940118027033603cc3fe805d0ae214bc392875b04ea0af40e7813a81e73244649846f16f5009e072850101e61ff42b8802305420d4c02e8341004e073e0e1842f162d03ce28080f31929063664b818d1799071e08b80e68357008c0f0828d04460f440ea406981ce01a400340fb8c1a23ec14e824a81d7017c15482c703d901a60118871110212ec03480fb07a603ac44a4069804621c413d858900d203ac03b40fb804601dc440887107c61aaa079c02302c60d0c1508b2d19220d4c0e1834081d703cc00640e781f603ac073418d88ca1562075c0fb001203ac0b5c3c104a503ae0638057072603aa034c02303f6088c0f0874f048e000c0e782b704fe12a44c9845905520fa40f680690a8503ee0d5822f1902001c07d8c910012008c0c68537178e238c649857f038d03ee140802301f615dc0b5422f8356079c0d58007035f0a04271824f05b20abc302805f02ce073c0d741ab800e00240d5816d004613b464085b50726066c5bd41ab845e06aa0e3c3910782174c42b87370e86152c30985748357321c0038009038e164c0d58ca2838f008c139819b170501060e3822303c209040208002835706ac10bc26b042d0756290823a832307540c8422f899a001a116c069055207b210cc42b020d06ae023805b092e132a0b2c12107821bfc2ed8291042a18cc5bb40b585a2014e21583bc809b018c1b280ca800f00443cd8011000e013463a8421021101360088007009a1e6c28c81e718e90136008879b002231dc638800718ea023c0268c788023004405a8053055a002205ac00700a602d40088009115e06ac072859b0ae2342c10c84af08ca09d437b824f02ca0c2a10cc59b03c506ae07281aa837f164c08541ab99362cbc0cfc5930589034613a826880a7001c00880b5033e08b40688c91192a06ec1378d110d1635fc13a86f7049e078c125832505462cb4029863d0a02188c3158c9281a310ec0688614833f319c084c43b0c2a0034068c3ff01a2103c20a40b5816a00442cd88af00120b140848218816b001c008819f06b2) (q (ReplayFast.packedGroup 6 0x1400d803517a6308c0298ca701ce03bc65f4053800a145c0118433020e0b440298cbe806b006c01a8101000a044c077866f09aa0a7413a82510d3a07ac5a74113800a006c01a810119aa03be21d80ef0c29042612884d4820300d403b801a816b13cc0fc40778b920a8201ac1070872008c28b82d10ff6006c01180d680370014034801b018a308a00dc069000a02d4080801b17d62fec289843b021201dc01a866511ca2fe200dc0690736006c28981cc803701a40628c4b05e6006c6184101800a06d405a80050b2e0314618821b07ca0b142ed81bb163a0eec0a88c46816b001408380b5018a0bca05ac1070046145c05a40f7822a03b403040d5822a0a7c23a81071bc2100421c8383051605a2068c36505bd01fe289843b0c2a11fc1ff84710b760d244c1807e8153070c1aa8146813f02a404f804e812705242348092817b1694144847880db144c0d481090a2610ec45d81a90c2a0ffc239840f045e10541ae849d0c920c1c1778610800b00141bb806d0107020c15d406d80da0664027800480bb14f40fc404f8152099c4ac801309e2092c169828305ee0a6429c818f0026099c0fc8027840e037a008c239017900161bb80050a2610ec30a80d1004e001430a84610702007421d851306ee06a406a8011175e2f445ed859309da199437f80c503ce0df402e84b506420b545ad4011804e00140d4861501aa0e0400e806d00222c240cf8bee8023001401381dd002212040274027800a185421d851306ee009c068c2b90211009e0028615035203540688011004e308206ac43b0ad5034600281a9070200740368011004e310407b8b1a804f144c0278391011e009a00dc01b026a09d434b81e6804f04a42c98c5a8023001421d83ff06ee144c30a80c501aa0172002c011000a2ebc036819906ee03141508096800b0044002802701a2164c10b8c0c81a301b41ab8c06804f0014008802700da08045dc4027800a00440368377018a01a42cb827703321a2c080801d0e920a72002c377000a01b40cc802681771354068866e80fb0ddc2b885851a163574062885f00ba085426a83270d9900161bb850f00da00440cc8005175e0314150805c800b0ddc014801100da00146068bf10b2609cc16283e516c202ec58a400586ee00a4287801100da165c162800517662c0c03e854902a20db427a843907a60f8c109400580da00442cb85711a160b141bb80290a1e066413b80c51a3a217c02e81b7000a023c08940059612001414e411380da165c3f58d211a221bf42b8875b0226344c20283ff080210ac23085df0ae60de203ec59704e601f2089cc09035e04ec5888273003a1d245af4011802201b40cc8377004d039e13b81aa804f009c066872105860ac40734077826a079a008c11300da004403b8c2d00da01d603a8c5e824709840cc82a080ef06641bb80768227188403640778542098203acc5903760c12008c3770a1e01b4014801103061884616402980ee048c014401186ee01b4008807502c6317c2c9811302160b145ba81b7000a2c8a0b1c50f0b2e13b433286ff11aa023c0b14075843601d2008c01100d906ae2cb808680230ddc28781990021060e0cc837700230314150801082c7317462d81af0b222c84139801d03362dc209dc597057903de2c98182816f0b9404986fb01ee02da094c3c1035634da014c16300ee09a401483e3025103e626c84d1086a0afa036c0f900da0c4410b813a84c30314034417587821c043a2817505c904ee07c80230a2e0b4413c827f0276061e0c3826100bd04ee1bb80f90046145c1688275020e10ac188806d04f601a4062813b03fe317c234828c858f164c62f427b81f2008c28b810705a209f406b40e181c209ea15ec5931a0903e6036837701f20aee28981090876185415cc473056f0ffc37b82bb082618442218414848f0ec419640f981f20ddc150811712a103e603680f9055a085e20f82bb086a085a07cc2a10fd6348468886fd11aa0c3407c80a90a06091c0628c7881f30c341bb8069018a03e45d842b598fa031461d4217842e1c84135868483cf0ffc2ee8348821304240f342ad8b26165c67142ab8b2e333a150c2b305421b7c16b82a68543160414ec2b30cde0a1436f40e181c236041b88872851b164c2ac428989a20f4a036c0830a3201b2091c50f024505ce25a836882c704440b1416582e6059201ac50d0069009e10b802685030a4c254406780ce0cc2137c4ef059509a627082b884a7106c2244237846e148208dc4cf023509062cd826e80ef143c03b41678442059a021c3ef0085089628b852e83ef12cc0fb409980020262104c59b0c810776286808e8323172411241818a7e0b3202dc21700b500b61cf802c809b10d402641638352143c086807708720532086c4fb0a1e04340ee414d829a00042648870829b0d8427d814d118904a628780770756228417f860c81f330ec12383c10bb6060410a863316cd0396287819080eb1874621406d86ee01b407c807504a6039203acbe305660a5c03a8163199501d603a839307222e443af8cde80eb013c0e0807519c103e628b802305a209d4083827d06220ddc21580d701ca03140ff8c5881af0acc26a800301ae04a2036c42100d901d637f812080db01b41bb850f00ea10ec20183ff08c2101407780e5026a250c1a48353062e) (ReplayFast.packedGroup 6 0x1b416c407d818e30aa03bc2b30ebd01a6034875e80eb0cec197406d84a217cc2d7406b818e308a034c9c5075e18cc2f3820d09be05da02dc0c9001501160028c3e805b00b4022405387260fd2027c0c71861013619480f4805b152434a85e50059011600286b480830314619400d923e1a32002c00500420e0400640359846073c618400d800a008409e800d0a1e023c002802106e6013426d811b087203e40cd805b0832230417d801901f612641d2806b01020cdc125824f09ae097415784f1002e057422c400d801a085c00280450042066c6b1804f003201040618069006a031403a8c2c806b0ab466a8ccf04e62e5a006c09f000a0114027842b001a013417d806900a600d4036801900fe165c16285ef163901b6287808f00da165c234834707f501b6002850f011e0254010859700fa24141628b20806b014c022804f001a001402682fb00d2136c21c806d012a01ac01a406d808a01a4002850f011e008404a806b0b2e03140368c3680a70114027800d000a013417d806900a601dc47e80c501062c6a03bc045009e0034002804d05f6014c022804f000a003402684db087201a44a1806b8a1e00140108003044608940f0815b014609fc140822d0e09014e022804f001a143c047842b000a345c0a88077053a0eec034805300d617bc61e406b8b2e1b6a029cb8d0556331c1db8ccc809f0014010800308060ffc1b9849309e607e409a847d0696062c42581f6801b01140068005004210ac0278199018601a404a805300fe001402280690042066c0354053808a014c2cb80c5039d014e2cb8469058a344413980c5068e35fc5788b21088e014a03fc5ef184501ae2cb80c504e62d92027c045000a008404a8041018601a412a8005008a003404a80210082030c03581df028e013c669863f1682070c36c406b866e01fa027c045000a008400680950082030c03484390b2e11a42e582731a6e0d1c1c783bb014a01fc122834d09de13cc0628b67186e08342b24045800a008400183cd0a7e16ec6c4804f04e207e4238825f014a02ac03583eb008a2592006c00d000a008405e80b9033210ac04d80c385661b7c16b80d6817b00340cc80050042000c68b829d017a100c1ff8135132e0d2c0c5884a817b10ac0068199000a345c14e809b80d2031461e859708d218fc0ff881b0d950036002809b079a3624006827101de118415686d0813700140108095013602e620183ff06e607dc05a8996813702542158041185e07fc06282750cde31c2020c0050042145c111822503c2010411d822b047a1b3204ac0190009020e2cb82c48103114c11580e304ba0a0c17882db0186028a03fc0050042025203bc0051a2e026a027c53b009d0116002807700420f3429f84a7009610dc2388667077202e4052400f801e1952006c00d0089013e0028021079a199c02740779abe0012036c85710a20eec1a98906809f0e2402589c5074211c416f83a5086a1a4a006c205000a03b423a829f001a032c6c98400808b013c02240538c7e08a2006c00500420032027c4f3000a00841e6804b086e0e2423880a507d60b7c21a841106960dac22d83a5138a09ba022c005079a114435484f10872113c2358417070e1284323402d81020392006c373087210d4002843f01950016022807f000a06640068083009d0016029800d000a00b40418cd480a71724022c00d009e00b600680298a2e008c12d82d104fe061a00dc0230a2e02f40aa400d803600b400d8421000a00a4006801b00da2fec2cb8bd317ea2f7c0dd85851ad234745da400d8052006c002800d00da2fea006c029000a006c28b800d17f22fd42fa82190bb100a600d802d0052006c002804505ea32fa022c045005200140738c228053006c0168045003600140368077005233dc02981bb037e33e203bc01b00da00a4002801b008a01b40918c470b2e018e10d861880a71414006841b1176094c21a8439067a018c12383de808b006c0168005008a01b466a85170046041c29182f3018a0384034402d805a04441188402805304340144045800a011403b8052808b006c28b810700460b4413e80d7022d006e094801b008a01fc5df853f03f201fc2f14045803603dc00d80d101aa036c06c821b185a0354068801b08760e0402283ff18420074613840501d22c6206cc0d90c2a11c40628c6f01e610ec02282b681b7006c06a821b0b2e021c2ed82750776093c0898d8881ab034400d80d501b632ac30a804508ea052206dc01b01a2035465281210cca036c09d8c6081b7034412a80d58036034428b8023020e0b4406a842b04ea07fc0118433185a03660628c6e81a3006c080850f008a034406c853f04e2060444182a308c21c2c06d80c518ba1c7c62f40db99421c7c65140d98a7613dc37a40d1808a143c23a829f022a03542008403086a10e406c812b0516115c06d855d01f6182412582b105050116287843b0c2a0ffc2358045093a260c068410180360404094853f04e207e403f82af056a058c0628c59043606ec10b82c71aa1058e29f81f9193a086c35783f70d7607d46a286e31a9a089c12882ff04ad052615a85130876185423882b6828f1a6435e8644827711d414f81a5080104a600d82710302044e15184610e15040600d80ef8046145c168827904e2059c044405380d200d60628c308037))) (q (q (ReplayFast.packedGroup 6 0x2cc26e4035806a037a013c01305ee041401381d8806b1ab41ee4003800a07a401d8003006a14fc0fc82410b3600ae06280ea800700d4015800300d614fc205818d11bd00ae01a853f0055000e01d8037002a00d4001814f00d6019c036806f00ca0054001853f0b760dbc1e7814b00e901b600a80030a7e0ea4187838b00da02641e7807080cf00d40a78015000601ac0cc808300e60154032801500060a3c2dd8067096a087c212807480e714fc1d4830f0716019c04c84b500e3126410f4065871e0192037c53f0d3e015404e818880db0ea403f830e80cb03241628b33166201ec57940558a7e025201ac03b00aa00d42cd8072806b01540358015006a15c468582c5169634545f9821b0d5e0d646774035806a005468a80c7176a042c0dd8359188d00d6063819900690156035806f0b3603ac01b80e30372021c036859301120a5c159805500ca01c467f81fd174902260628240810f06e410d81c70dd60424120406f806e01ac03780151a4e0054043816502162c340f18bfc810f344437e88c5071e0b140e08b0c80df00dc037806b02d60b14050407d818e083a003c1f9000d01ce2c98cf280cb00543ab82a71b6a0192038c5a9049d01b62c98c0080d70054693801080d3164c2cd8cc280bf0014052400d861a003201cc4d302e5008e002886c803f32a400dc01f00350046008805f111e00460028039002232e420588ec802300e40028011019a0acc47640118072001400d8ca90046004401b8b3a80470ddc0058093004500460128039000a0f0400d8ca904360acc61280b708c204c43ab812f025a2e1c0998143028202b41eb863903ea02fc00881ec8073006c42180390e4209d42cd8086807305ac03580710b36001401c806900da30ac062840b18d901b634884ed0cca1cac2c28d690a7e01b4203869d03360c641c785bb051e0f9c04c83cb01b501b6659819b010e18ac00e827500e6308428780e700da32da01cc0710112006c041807d0b3613b433285710cba16146b4853f018e00dc04884f71842101c18c838f0b760a3c1dd80390ac215f410d85788123309c1a28b1881130e9c2cd85850d0202245c58cb5073a032401b8c6d167a123c2b740898b361a44395801b010618ac064808704ea022404d832301ca2dda044c53f012a318a039ccb1068a2cda038c06b0b3614fc063802b006e086c613882d1631017e0028bd48037001400d4023800a309200dc01b0bfe00dc055801b004601c4039805f195e2cec65c819b07822e1c1488393015a1bec37c8d670cf2024407087e680bf01cc03880ab0036017c2cd8861018e05e46114073811201c600d84bf0036049a02ac0b50aa9006e00280230866015400d8c0300aa006c011851701de2fcc0388121037a066c5ae4055804610cc00d807318a601c4077801b00e602c401185170866008c1e080c50016017c68083910f4e0d4c02a811e8163008c2198cf480e7008c28b807101de006c0398c4501621a1c62785d3024102c603880ef003601cc62280bd189e017c077801b00e63114005819108d21562039c07301de031400583c10162176c2e681b7042a357406c817a817b06442854073803603bc2e481cb01b9006e077801b00e2166c0638bb50192002c011851700be24145dd402d84d6135200dc01b018e03bc0b580230866312a00dc01b005a006c063859902d603bc05e80710f4203bc039401b803603bc05a805a8037006c2cc80ed05fa0cac0e98167049d03b62e4827f01621fac0db8281034635140bd82a903ea07b200dc07101de0c34011801b08560ef419581b303ca13ac6e4805a81d7164c62840e98336043a072c2511b91038e2c98b5481a303440b640a1818e2c0a038c071014202ae011813c81432fb40638bb280e3008c21980ef00e202840554071804610cc0778071015702ac6728ced0b2e02c42c283c10ab206dc6ae85db08ce05ec070c21501b307d436640bd80be016a055c0c702d630f2038c0ef004602ac03880bd19ea34041e080e30b260eb4282852d16ae036407040e3850e0e54070cd49174d01c628b855480bf14f401185170566082c34f81f100e208840b0805f04f2372205ec0e1188a02f46268c4f0782197422040e18b2e037605887eb036e3514062817d02f6002c12881f51b92068c36640ab81de02ac063816b189502ae07780dd0a0214b428085170d0e14f42cc80ab0b0a357405881b702f607d42b18565030a0be417b81e481bb031c2cc85851aba008c6a480b1036e03742a3816b16d503760b58c4881b7051423d40d98e82257407f40d787260e445c440d5808e2cb2039cc4916d601cc62340d1818a0822032c15908ed007e111801f00ca0344279851101ba07bc16082af08b208fc02f827903a213140d640d180ca088c00f874f03c209b413f823701d5001e0648006819703240b640c38b2e33f205ec2090ae102e62cb8ba68143008c28b83610232217443883e9097605344c940898046145c044853f03e615bc045821d02c202846e481890a5102ae01185170946090c25240a5804214fc1e6804b094e195c36a838503ee0c7c693409f856619bc26a8631054e11cc3fd4065844607e433784d50d9a13cc13f806503c101a629e80688137101c18140958d3e17542b740838a7e0bb417c822705810206064809680ff0f3c1f0406d8496) (ReplayFast.packedGroup 6 0xfc67683bb0782144c672853f006e102c1c680390da900460028003001200040078007195e14f419481b100d6018c67340098b36000c00480c9002500260048037001e012c008856f09aa07d438c400980060004003800f002e0024656859b058a00645a240098b36002400b8233006e0084000800f0b0a03246b4800b0cde09d40d082150d9a169c0a980a68037143c34380211a4e000400781990566135433782cf04ca02bc3668139014e028c0ca8156802f005c0018007003600dc5a2401b802e000c003803702d62c2200bc00f0192002c000800f01760042004c0050012008400d8003000e134c26d8477002e0cd200dc00509c2134c26d8001001e066429f8083078a168c06085bb0daa0e8402a401782621fec3374009800a002400784f3016a134c26d847b0b46016a004c0030002001c0078199002e0f241a6836706ca0f1c1f7829b014e08541708d51000a000c003806b07460f0c00480ae802f001426984db003611dc2d2800f00b6005c098401b878a022a00bc27d0cdd0056002831c801b000433782750019004e0028007066a3202004c2f902e1001e00380370011003610d801f1a950026004859b000a0024036802d000a0024023801c8013001400480d5000a003c0048b3b0566009c0668afb16aa005402e8b52801301f401380c7001a002403e81fb056600040078011033215bc08181f5046a03c4013822704a20a146e4400980561fac6a282330012031c006c02f15e100260078b3915f2032400481f909aa14f412884b11699001e009800f0036001c29e8017001a00940088cbb0466166c1818b84804b00040128012801b000400980250026101c00b801b001e32f413584d50019005e0008013002e00962cd82c4802f0014003853d0036004c00780110466035c03c80c901020acc26a80cd1af201a402940078002004c00780070022166c00682b30d3e08542c28d69034209d4124825d002d003600d80650025001e0028007002607e4065800c800f006c009800f0a26001a00dc013004a003c29f804b0022166c00d4013800a00940008035005214fc00d83f9009607e406880050a261c6c0188883002500c60188005089500c6002867711be06e412c86bb0436064c06780a901d100a600280350002003c01882c501d603140144031800a000401a81b90b3a00ec01e82c503aa072c06186770cca0d543b88085077e008c1ed803100de121c019855b00e100f6000803503aa144c343803b000200d40dc86650dfe00f40028035000201041c887710ca202ec6484041800a33ec0118c4e807b0014332867719e233bc1aa80850ce200c42028ba101fa09ac024403b800a00d40008025001e066428781b100760b140ea803d039500ee002850f0d0e06c401a8001004a003c0cc803b07220b140ea806f007b19941e1860103b60b641a98275062e07240f5403b836200d40128001001e066401d803d0786076c1a983150cca075201ec005006a000416281d50cca1bfc18a8353120e00840e080728077000401a81b9011a0eec37f837a806b00140078011004208cc5c3803519720e4c01d835306aa330448383bb06f61be437e86ff1a423444090831900d20bac662403b800a003c01a8cb9002208cc5c38005001e34cc6e7858d005a01a201ac005001e00441198d270a7e010a017c39300ad00ae06380c908162c5a014c0bb0015008e1bb8001001e031401e800a803f35a40ba40038006000200dc01b000100762cd8b2c80371fac0ce8570802b1fac6a281fd073a0c0c0bf85ab05cd00361628001801a00a4000400d80360006006802100ea0004028816b009d0036028800f001a002c0648000801b0014028804f056604f402f80150726003403b8196801b0144027813d00be0acc00a802700190056028804f0002119402c80cd00f50006007800500a2013c00f804100fe0e3c0008d49171e0e5466c80050a0214f438d8cdd002a1404246816f01a6335c1a981a7068200ec03d400180fe0e3c020800f000a007c000801d004623146198b4319ae069c1cb8005052e0cc41a9802b006a00bc0bd407f80a2013c0078005003e01fc00e802318662d0c0628c750382001437c8679005600d43f3407f827a0106002805100fe0102028c08701de0014028408781de09c4159879c8103003c04b405f800a017a03fccc9009e009c2c080b505662e3c00f80cd072601ec01b8b43006a084466b824d011e094403f8cd8806b07d40fe80350a7a3362028cc33018a102c63a402b971e009e028813f0566009c01582a70972040c0cd809d02bd01fe3158550805704fc1598027054e12e423b8493092a07141528263040600aa028c13f0a12066c028809e80f3101c2ca86f280a3157c26a82b304ba014403c407b987200140638cda809f013c0028cd080e7166c0394075800a0f6202fc0751991012e205805e808710dc1e6804b0816195c23d83850972010c298403d89aa00f43374041808231d203ac0c7185d01ce2cb8c0280e3166c05c406f8b2e3402036c59b01c501ae2cd859719d9019e00c8b4680cb003c0404035856607c2015c2b30cde0b3c16e4027856604ba009c02b0481003e4ac826704960b4c007858103ae009c09b400f8026099c0078581049a092c15480df052a00d2007c00f040e196427884fd031e04740f7824b0526)) (q (ReplayFast.packedGroup 2 0x6002800b00060024000800f000e32bc1d182c500cd002e0028003001200040078007195e2fb410d800b0746209c01b8b46801700140008003000e002410d800f195e004428784f900c233941e085db19da01140268093168e002c00682c48023001400180070012004467480010436003c6578ce7024a) (ReplayFast.packedGroup 1 0x58019000a000c00380090002339c005800f195e012c6728023187d0006000800b00060024003801b0029))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27643 : (runProg 6 (evenMask 217) (s27643,get4 s27643 0) p27643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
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
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h61 h69 h74 h75 h85 h89 h99 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u61 (R u55 (R u49 Z2692 49) 55) 61)
  have u125 := (R u61 Z3105 61)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s27643 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5198,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1122 85),Z6004,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z7155,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3080⟩,⟨⟨(R Z298 u69 69),Z5393,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u89 Z1401 89),Z6312,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2347 u125 125),Z7446,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3380⟩,⟨⟨Z590,Z5624,Z590,Z590⟩,⟨(R u96 Z1653 96),Z6729,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2554 113),Z7825,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3670⟩,⟨⟨Z920,Z5798,Z920,Z920⟩,⟨Z1899,Z6943,Z1899,Z1899⟩,(R u55 Z2843 55),Z4734⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z5266,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u85 Z1185 85),Z6074,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u74 Z2177 74),(R Z7310 u75 75),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u61 Z3121 61)⟩,⟨⟨Z346,Z5417,Z346,Z346⟩,⟨(R u96 Z1458 96),Z6364,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2388 112),Z7481,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3452⟩,⟨⟨Z647,Z5698,Z647,Z647⟩,⟨Z1752,(R Z6774 u75 75),Z1752,Z1752⟩,Z2648,Z3769⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5827,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1953,Z7009,Z1953,Z1953⟩,Z2950,Z4848⟩⟩,⟨⟨⟨Z179,Z5309,Z179,Z179⟩,⟨(R u96 Z1244 96),Z6139,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2249 48),(R Z7359 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u61 (R u55 Z3225 55) 61)⟩,⟨⟨Z404,Z5529,Z404,Z404⟩,⟨(R u96 Z1547 96),Z6440,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2435 112),Z7546,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3503⟩,⟨⟨(R u74 Z703 74),Z5739,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u99 Z1808 99),Z6810,(R u99 Z1808 99),(R u99 Z1808 99)⟩,Z2734,Z3823⟩,⟨⟨Z999,Z5852,Z999,Z999⟩,⟨(R u55 Z1993 55),Z7068,(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R Z2995 u121 121),Z4932⟩⟩,⟨⟨⟨Z267,Z5362,Z267,Z267⟩,⟨(R u89 Z1338 89),(R Z6256 u75 75),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2295,Z7398,Z2295,Z2295⟩,Z3324⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5564,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1606 96),Z6644,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2481 112),Z7621,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3619⟩,⟨⟨Z777,Z5770,Z777,Z777⟩,⟨(R u99 Z1847 99),Z6899,(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z2781,Z3857⟩,⟨⟨Z1039,Z5879,Z1039,Z1039⟩,⟨(R u112 Z2061 112),Z7100,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3031,Z5137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5211,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1128 85),Z6024,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2150,Z7164,Z2150,Z2150⟩,Z3093⟩,⟨⟨Z309,Z5403,Z309,Z309⟩,⟨(R u32 Z1425 32),Z6324,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2360 48),Z7461,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3388⟩,⟨⟨(R Z616 u75 75),Z5668,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1657 96),Z6738,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u113 Z2558 113),Z3710⟩,⟨⟨Z924,Z5807,Z924,Z924⟩,⟨(R (R Z1920 u69 69) u97 97),Z6954,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R Z2887 u119 119),Z4756⟩⟩,⟨⟨⟨Z159,Z5280,Z159,Z159⟩,⟨(R u32 Z1210 32),Z6084,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2183,(R Z7315 u75 75),Z2183,Z2183⟩,Z3158⟩,⟨⟨(R Z350 u69 69),Z5476,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z6378,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u48 Z2405 48),Z7494,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3458⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5706,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1756,Z6783,Z1756,Z1756⟩,Z2664,Z3793⟩,⟨⟨Z972,Z5832,Z972,Z972⟩,⟨Z1957,Z7028,Z1957,Z1957⟩,Z2962,Z4874⟩⟩,⟨⟨⟨Z186,Z5332,Z186,Z186⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6148,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2260 48),(R Z7372 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R (R Z3261 u119 119) u125 125)⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5549,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1557 96),Z6544,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2465 48),Z7590,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3512⟩,⟨⟨Z735,Z5746,Z735,Z735⟩,⟨(R u99 (R Z1812 u97 97) 99),Z6842,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,Z2754,Z3827⟩,⟨⟨Z1016,Z5859,Z1016,Z1016⟩,⟨(R u99 Z2010 99),Z7076,(R u99 Z2010 99),(R u99 Z2010 99)⟩,Z2999,Z4993⟩⟩,⟨⟨⟨Z285,Z5370,Z285,Z285⟩,⟨(R u89 Z1342 89),(R Z6270 u75 75),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u61 Z2315 61),Z7405,(R u61 Z2315 61),(R u61 Z2315 61)⟩,Z3333⟩,⟨⟨(R u74 Z511 74),Z5571,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u32 Z1636 32),Z6668,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2485 112),Z7749,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3635⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5780,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u99 Z1852 99),(R Z6922 u75 75),(R u99 Z1852 99),(R u99 Z1852 99)⟩,Z2785,Z3862⟩,⟨⟨(R u85 Z1072 85),Z5930,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u112 Z2070 112),Z7105,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3046 u121 121),Z5160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5234,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1138,Z6042,Z1138,Z1138⟩,⟨Z2165,(R Z7294 u75 75),Z2165,Z2165⟩,Z3104⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5409,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1440 96),Z6332,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2364 48),Z7468,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3395⟩,⟨⟨Z622,Z5681,Z622,Z622⟩,⟨(R (R Z1733 u33 33) u50 50),Z6743,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u113 Z2605 113),Z3759⟩,⟨⟨(R Z931 u81 81),Z5812,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1930,Z6965,Z1930,Z1930⟩,(R u49 Z2895 49),Z4775⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5291,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1219 32),(R Z6108 u75 75),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2208,(R Z7324 u75 75),Z2208,Z2208⟩,Z3177⟩,⟨⟨Z377,Z5483,Z377,Z377⟩,⟨(R u89 Z1504 89),Z6396,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2410 48),Z7525,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3489⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5715,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R Z1761 u97 97),Z6788,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2676,Z3810⟩,⟨⟨(R Z985 u81 81),Z5836,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1962,(R Z7055 u75 75),Z1962,Z1962⟩,(R Z2970 u50 50),Z4899⟩⟩,⟨⟨⟨Z190,Z5337,Z190,Z190⟩,⟨Z1307,Z6164,Z1307,Z1307⟩,⟨(R u112 Z2274 112),(R Z7380 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u74 Z499 74),Z5556,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1582 32),Z6564,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2473 112),Z7605,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3564⟩,⟨⟨Z742,Z5751,Z742,Z742⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6863,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,(R (R Z2759 u50 50) u53 53),Z3831⟩,⟨⟨Z1023,Z5865,Z1023,Z1023⟩,⟨(R u99 Z2021 99),Z7085,(R u99 Z2021 99),(R u99 Z2021 99)⟩,Z3009,Z5053⟩⟩,⟨⟨⟨Z289,Z5376,Z289,Z289⟩,⟨Z1351,(R Z6282 u75 75),Z1351,Z1351⟩,⟨Z2332,Z7413,Z2332,Z2332⟩,Z3341⟩,⟨⟨Z518,Z5580,Z518,Z518⟩,⟨(R u96 Z1645 96),(R Z6715 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2507 113),Z7798,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3653⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5786,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1858,(R Z6927 u75 75),Z1858,Z1858⟩,(R u55 Z2797 55),Z3867⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5960,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u112 Z2076 112),Z7135,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3051 u121 121),Z5183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5253,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u55 Z1166 55),Z6052,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R u74 Z2169 74),(R Z7301 u75 75),(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R u61 Z3111 61)⟩,⟨⟨Z333,Z5413,Z333,Z333⟩,⟨(R u96 Z1450 96),Z6344,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2378 112),Z7474,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3433⟩,⟨⟨(R u9 Z630 9),Z5692,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6765 u75 75),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2628,Z3763⟩,⟨⟨Z936,Z5816,Z936,Z936⟩,⟨Z1941,Z6994,Z1941,Z1941⟩,(R u49 Z2907 49),Z4822⟩⟩,⟨⟨⟨Z175,Z5304,Z175,Z175⟩,⟨(R u96 Z1235 96),Z6120,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u99 Z2226 99),(R Z7329 u75 75),(R u99 Z2226 99),(R u99 Z2226 99)⟩,(R Z3207 u125 125)⟩,⟨⟨Z386,Z5504,Z386,Z386⟩,⟨(R u32 Z1533 32),Z6424,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2431 112),Z7539,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3496⟩,⟨⟨(R Z694 u10 10),Z5724,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u99 Z1797 99),Z6798,(R u99 Z1797 99),(R u99 Z1797 99)⟩,Z2680,Z3817⟩,⟨⟨Z992,Z5847,Z992,Z992⟩,⟨Z1976,(R Z7062 u75 75),Z1976,Z1976⟩,Z2988,Z4903⟩⟩,⟨⟨⟨Z247,Z5355,Z247,Z247⟩,⟨(R Z1333 u10 10),(R Z6240 u75 75),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2281 112),(R Z7386 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u74 Z503 74),Z5560,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1602 96),Z6620,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2477 112),Z7613,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3615⟩,⟨⟨Z765,Z5760,Z765,Z765⟩,⟨(R Z1843 u35 35),(R Z6885 u75 75),(R Z1843 u35 35),(R Z1843 u35 35)⟩,Z2775,Z3850⟩,⟨⟨Z1029,Z5869,Z1029,Z1029⟩,⟨(R u48 Z2045 48),Z7090,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3020 u51 51),Z5064⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5386,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u89 Z1388 89),Z6294,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2343,Z7418,Z2343,Z2343⟩,Z3372⟩,⟨⟨(R u9 Z525 9),Z5585,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1649 96),Z6723,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2550 113),Z7815,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3661⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5791,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6933,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R u55 (R (R Z2810 u51 51) u53 53) 55),Z3875⟩,⟨⟨Z1112,Z5980,Z1112,Z1112⟩,⟨(R Z2104 u33 33),Z7149,(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3074,Z5188⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z5202,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨(R u85 Z1124 85),Z6008,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z7156,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3086⟩,⟨⟨Z299,Z5394,Z299,Z299⟩,⟨(R Z1411 u75 75),Z6318,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2350 48),Z7447,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3382⟩,⟨⟨(R Z591 u10 10),Z5643,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1654 96),(R Z6732 u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2555 113),Z7830,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3703⟩,⟨⟨Z921,Z5801,Z921,Z921⟩,⟨Z1900,Z6944,Z1900,Z1900⟩,(R u55 Z2844 55),Z4742⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z5267,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u85 Z1186 85),Z6076,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u74 Z2178 74),(R Z7312 u75 75),(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R u61 (R Z3127 u53 53) 61)⟩,⟨⟨(R Z347 u69 69),Z5427,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1466,Z6372,Z1466,Z1466⟩,⟨(R u112 Z2389 112),Z7486,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3454⟩,⟨⟨Z648,Z5701,Z648,Z648⟩,⟨Z1753,(R Z6777 u75 75),Z1753,Z1753⟩,(R (R Z2649 u50 50) u51 51),Z3771⟩,⟨⟨Z967,Z5828,Z967,Z967⟩,⟨Z1954,Z7017,Z1954,Z1954⟩,Z2952,Z4857⟩⟩,⟨⟨⟨Z180,Z5312,Z180,Z180⟩,⟨(R u96 Z1245 96),Z6140,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2254 48),(R Z7360 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u61 (R u55 Z3226 55) 61)⟩,⟨⟨Z405,Z5531,Z405,Z405⟩,⟨(R u96 Z1548 96),Z6442,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2436 112),Z7549,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3505⟩,⟨⟨(R u74 Z704 74),Z5743,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u99 Z1809 99),Z6811,(R u99 Z1809 99),(R u99 Z1809 99)⟩,Z2748,Z3824⟩,⟨⟨Z1005,Z5853,Z1005,Z1005⟩,⟨(R u55 Z1997 55),Z7072,(R u55 Z1997 55),(R u55 Z1997 55)⟩,(R Z2996 u121 121),Z4936⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5363,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u89 (R u74 Z1339 74) 89),(R Z6262 u75 75),(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u61 Z2303 61),Z7401,(R u61 Z2303 61),(R u61 Z2303 61)⟩,Z3326⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5565,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1608 96),Z6648,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2482 112),Z7630,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3620⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5775,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u99 Z1848 99),(R Z6917 u75 75),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2782,Z3859⟩,⟨⟨Z1040,(R Z5891 u75 75),Z1040,Z1040⟩,⟨(R u112 Z2064 112),Z7101,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3032,Z5143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5217,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1130 85),Z6032,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z2159 u10 10),Z7165,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3099⟩,⟨⟨Z310,Z5404,Z310,Z310⟩,⟨(R u32 Z1426 32),Z6326,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2361 48),Z7462,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3392⟩,⟨⟨Z618,Z5669,Z618,Z618⟩,⟨(R u96 Z1658 96),Z6740,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2574,Z3716⟩,⟨⟨Z925,Z5809,Z925,Z925⟩,⟨(R (R Z1922 u69 69) u97 97),Z6956,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R Z2888 u119 119),Z4759⟩⟩,⟨⟨⟨Z160,Z5283,Z160,Z160⟩,⟨(R u32 Z1215 32),Z6092,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2189,(R Z7317 u75 75),Z2189,Z2189⟩,(R u61 Z3163 61)⟩,⟨⟨(R Z352 u69 69),Z5478,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u89 Z1498 89),Z6380,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2406 48),Z7499,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3460⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5707,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1757,Z6785,Z1757,Z1757⟩,Z2670,Z3794⟩,⟨⟨Z980,Z5833,Z980,Z980⟩,⟨Z1958,Z7034,Z1958,Z1958⟩,Z2965,Z4875⟩⟩,⟨⟨⟨Z187,Z5333,Z187,Z187⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6150,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2261 48),(R Z7375 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3264⟩,⟨⟨(R u74 Z496 74),Z5551,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u96 Z1558 96),Z6548,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2469 48),Z7591,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3514⟩,⟨⟨Z738,Z5747,Z738,Z738⟩,⟨(R u99 (R Z1813 u97 97) 99),Z6856,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,(R (R Z2755 u50 50) u53 53),Z3828⟩,⟨⟨Z1018,Z5862,Z1018,Z1018⟩,⟨(R u99 Z2014 99),Z7079,(R u99 Z2014 99),(R u99 Z2014 99)⟩,Z3000,Z5001⟩⟩,⟨⟨⟨Z286,Z5371,Z286,Z286⟩,⟨(R u89 (R u74 Z1343 74) 89),(R Z6272 u75 75),(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2326,Z7406,Z2326,Z2326⟩,Z3335⟩,⟨⟨(R u9 Z513 9),Z5573,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u32 Z1642 32),Z6680,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2487 112),Z7751,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3637⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5782,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u99 Z1853 99),(R Z6924 u75 75),(R u99 Z1853 99),(R u99 Z1853 99)⟩,Z2786,Z3863⟩,⟨⟨(R u85 Z1077 85),Z5934,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u112 Z2071 112),Z7129,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3047 u121 121),Z5164⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5242,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1147,Z6044,Z1147,Z1147⟩,⟨(R u74 Z2166 74),(R Z7297 u75 75),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u61 Z3106 61)⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5410,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1444 96),Z6338,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2375 112),Z7469,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3397⟩,⟨⟨(R u9 Z624 9),Z5683,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6745,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R u113 (R u99 Z2615 99) 113),Z3760⟩,⟨⟨(R Z932 u81 81),Z5813,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1931,Z6966,Z1931,Z1931⟩,(R u61 (R u49 Z2898 49) 61),Z4779⟩⟩,⟨⟨⟨Z172,Z5293,Z172,Z172⟩,⟨(R u32 Z1221 32),Z6110,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2211 u35 35),(R Z7325 u75 75),(R Z2211 u35 35),(R Z2211 u35 35)⟩,Z3184⟩,⟨⟨Z378,Z5499,Z378,Z378⟩,⟨(R u89 (R u85 Z1509 85) 89),Z6412,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u112 Z2428 112),Z7526,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3491⟩,⟨⟨Z671,Z5716,Z671,Z671⟩,⟨(R Z1762 u97 97),Z6790,(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2677,Z3811⟩,⟨⟨(R Z986 u81 81),Z5837,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1971,(R Z7058 u75 75),Z1971,Z1971⟩,(R Z2971 u50 50),Z4900⟩⟩,⟨⟨⟨Z191,Z5338,Z191,Z191⟩,⟨Z1322,(R Z6234 u75 75),Z1322,Z1322⟩,⟨(R u112 Z2275 112),(R Z7381 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u74 Z500 74),Z5557,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u96 Z1599 96),Z6604,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2474 112),Z7606,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3566⟩,⟨⟨Z743,Z5752,Z743,Z743⟩,⟨Z1818,Z6864,Z1818,Z1818⟩,Z2763,Z3842⟩,⟨⟨Z1024,Z5866,Z1024,Z1024⟩,⟨(R Z2027 u119 119),Z7087,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3011,Z5056⟩⟩,⟨⟨⟨Z291,Z5377,Z291,Z291⟩,⟨(R u74 Z1353 74),(R Z6284 u75 75),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2334,Z7415,Z2334,Z2334⟩,Z3351⟩,⟨⟨Z519,Z5581,Z519,Z519⟩,⟨(R u96 Z1646 96),Z6716,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2511 113),Z7800,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3656⟩,⟨⟨Z883,Z5787,Z883,Z883⟩,⟨Z1860,(R Z6929 u75 75),Z1860,Z1860⟩,(R u55 Z2807 55),Z3868⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z5966 u75 75),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z2083,Z7145,Z2083,Z2083⟩,Z3052,Z5184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5255,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u55 Z1167 55),Z6062,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2170,(R Z7304 u75 75),Z2170,Z2170⟩,(R u61 Z3112 61)⟩,⟨⟨Z336,Z5414,Z336,Z336⟩,⟨(R u96 Z1451 96),Z6350,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2385 112),Z7476,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3434⟩,⟨⟨(R u9 Z631 9),Z5694,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1749,(R Z6769 u75 75),Z1749,Z1749⟩,Z2645,Z3764⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5819,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1942,Z6996,Z1942,Z1942⟩,(R u61 (R u49 Z2910 49) 61),Z4825⟩⟩,⟨⟨⟨Z176,Z5305,Z176,Z176⟩,⟨(R u96 Z1236 96),Z6130,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u99 Z2229 99),(R Z7330 u75 75),(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R Z3208 u125 125)⟩,⟨⟨Z392,Z5505,Z392,Z392⟩,⟨(R u32 Z1534 32),Z6426,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2432 112),Z7541,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3498⟩,⟨⟨Z695,Z5727,Z695,Z695⟩,⟨(R u99 Z1798 99),Z6799,(R u99 Z1798 99),(R u99 Z1798 99)⟩,(R u113 Z2713 113),Z3818⟩,⟨⟨Z993,Z5848,Z993,Z993⟩,⟨Z1977,(R Z7063 u75 75),Z1977,Z1977⟩,Z2992,Z4916⟩⟩,⟨⟨⟨Z261,Z5357,Z261,Z261⟩,⟨(R u89 Z1335 89),(R Z6242 u75 75),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2285 112),(R Z7389 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3318⟩,⟨⟨(R u74 Z504 74),Z5561,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1603 96),Z6624,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2478 112),Z7615,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3616⟩,⟨⟨(R Z773 u75 75),Z5764,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1844,Z6887,Z1844,Z1844⟩,Z2776,Z3852⟩,⟨⟨Z1036,Z5870,Z1036,Z1036⟩,⟨(R u48 Z2047 48),Z7092,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3021 u51 51),Z5068⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5388,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u89 Z1390 89),Z6295,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2344 u125 125),Z7420,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3373⟩,⟨⟨Z531,Z5586,Z531,Z531⟩,⟨(R u96 Z1650 96),Z6724,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2551 113),Z7818,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3663⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5792,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6939,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u55 (R (R Z2813 u51 51) u53 53) 55),Z3878⟩,⟨⟨Z1113,Z5992,Z1113,Z1113⟩,⟨Z2110,Z7150,Z2110,Z2110⟩,Z3075,Z5189⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z5204,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1125 85),Z6012,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2136,Z7160,Z2136,Z2136⟩,Z3087⟩,⟨⟨Z300,Z5396,Z300,Z300⟩,⟨(R u32 Z1419 32),Z6320,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2352 48),Z7450,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3384⟩,⟨⟨(R u74 Z605 74),Z5649,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1655 96),Z6734,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2556 113),Z7846,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3704⟩,⟨⟨Z922,Z5803,Z922,Z922⟩,⟨(R Z1918 u97 97),Z6951,(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2866,Z4753⟩⟩,⟨⟨⟨Z141,Z5272,Z141,Z141⟩,⟨(R u85 Z1188 85),Z6078,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u74 Z2180 74),(R Z7313 u75 75),(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u61 (R Z3130 u53 53) 61)⟩,⟨⟨(R Z348 u69 69),Z5429,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u61 Z1482 61),Z6374,(R u61 Z1482 61),(R u61 Z1482 61)⟩,⟨(R u48 Z2402 48),Z7491,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3455⟩,⟨⟨Z654,Z5702,Z654,Z654⟩,⟨Z1754,Z6779,Z1754,Z1754⟩,(R (R Z2651 u50 50) u51 51),Z3773⟩,⟨⟨Z968,Z5830,Z968,Z968⟩,⟨Z1955,Z7019,Z1955,Z1955⟩,Z2958,Z4858⟩⟩,⟨⟨⟨Z183,Z5323,Z183,Z183⟩,⟨(R u96 Z1247 96),Z6144,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2255 48),(R Z7370 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R (R Z3258 u119 119) u125 125)⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5547,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1549 96),Z6444,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2437 112),Z7550,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3506⟩,⟨⟨(R u74 Z715 74),Z5744,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u99 Z1810 99),Z6840,(R u99 Z1810 99),(R u99 Z1810 99)⟩,Z2749,Z3825⟩,⟨⟨Z1014,Z5857,Z1014,Z1014⟩,⟨(R u99 Z2004 99),Z7074,(R u99 Z2004 99),(R u99 Z2004 99)⟩,(R Z2997 u121 121),Z4940⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5368,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u89 Z1340 89),(R Z6264 u75 75),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u61 Z2312 61),Z7403,(R u61 Z2312 61),(R u61 Z2312 61)⟩,Z3328⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z5568,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1627 32),Z6656,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2483 112),Z7741,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3632⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5776,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u99 Z1850 99),(R Z6918 u75 75),(R u99 Z1850 99),(R u99 Z1850 99)⟩,Z2783,Z3860⟩,⟨⟨Z1041,Z5914,Z1041,Z1041⟩,⟨(R u112 Z2065 112),Z7102,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3035,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5221,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 Z1131 85),(R Z6038 u75 75),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2162 u10 10),Z7170,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3101⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5405,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1431 32),Z6328,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2362 48),Z7465,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3393⟩,⟨⟨(R u9 Z619 9),Z5671,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1712,Z6741,Z1712,Z1712⟩,(R u113 Z2603 113),Z3756⟩,⟨⟨Z927,Z5810,Z927,Z927⟩,⟨(R (R Z1923 u69 69) u97 97),Z6961,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R Z2890 u119 119),Z4762⟩⟩,⟨⟨⟨Z161,Z5284,Z161,Z161⟩,⟨(R u32 Z1216 32),Z6096,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2199,(R Z7318 u75 75),Z2199,Z2199⟩,(R u61 Z3166 61)⟩,⟨⟨Z354,Z5479,Z354,Z354⟩,⟨(R u85 Z1500 85),Z6384,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2407 48),Z7523,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3467⟩,⟨⟨(R Z667 u73 73),Z5713,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R Z1759 u97 97),Z6786,(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2673,Z3799⟩,⟨⟨(R Z983 u81 81),Z5834,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1959,(R Z7053 u75 75),Z1959,Z1959⟩,(R Z2967 u50 50),Z4878⟩⟩,⟨⟨⟨Z188,Z5334,Z188,Z188⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6152,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2269 112),(R Z7377 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u74 Z497 74),Z5554,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1559 96),Z6552,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2471 48),Z7592,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3515⟩,⟨⟨Z739,Z5748,Z739,Z739⟩,⟨(R u99 (R Z1814 u97 97) 99),Z6858,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,(R (R Z2756 u50 50) u53 53),Z3829⟩,⟨⟨Z1019,Z5863,Z1019,Z1019⟩,⟨(R u99 Z2016 99),Z7080,(R u99 Z2016 99),(R u99 Z2016 99)⟩,Z3005,Z5024⟩⟩,⟨⟨⟨Z287,Z5372,Z287,Z287⟩,⟨(R u74 Z1347 74),(R Z6274 u75 75),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2328,Z7408,Z2328,Z2328⟩,Z3337⟩,⟨⟨(R u9 Z515 9),Z5574,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u96 Z1643 96),Z6684,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z7752,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3639⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5784,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u99 Z1854 99),(R Z6925 u75 75),(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u55 Z2795 55),Z3864⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5942,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u112 Z2073 112),Z7130,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3048 u121 121),Z5167⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5249,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1148,Z6046,Z1148,Z1148⟩,⟨Z2167,(R Z7299 u75 75),Z2167,Z2167⟩,(R u61 Z3108 61)⟩,⟨⟨Z331,Z5411,Z331,Z331⟩,⟨(R u96 Z1445 96),Z6340,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2376 112),Z7471,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3399⟩,⟨⟨(R u9 Z625 9),Z5684,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6746,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u113 Z2616 113),Z3761⟩,⟨⟨(R Z933 u81 81),Z5814,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1934,Z6968,Z1934,Z1934⟩,(R u49 Z2901 49),Z4789⟩⟩,⟨⟨⟨Z173,Z5298,Z173,Z173⟩,⟨(R u96 Z1229 96),Z6112,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u99 Z2217 99),(R Z7326 u75 75),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3201⟩,⟨⟨Z379,Z5501,Z379,Z379⟩,⟨(R u32 Z1522 32),Z6420,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2429 112),Z7528,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3493⟩,⟨⟨(R Z692 u10 10),Z5720,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R Z1763 u97 97),Z6791,(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2678,Z3813⟩,⟨⟨(R Z988 u81 81),Z5845,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1972,(R Z7060 u75 75),Z1972,Z1972⟩,Z2984,Z4901⟩⟩,⟨⟨⟨Z192,Z5339,Z192,Z192⟩,⟨(R Z1329 u25 25),(R Z6236 u75 75),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2279 112),(R Z7383 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u74 Z501 74),Z5558,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1600 96),Z6608,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2475 112),Z7610,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3589⟩,⟨⟨Z748,Z5757,Z748,Z748⟩,⟨Z1834,Z6866,Z1834,Z1834⟩,Z2770,Z3845⟩,⟨⟨Z1025,Z5867,Z1025,Z1025⟩,⟨(R u48 Z2041 48),Z7088,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3015,Z5058⟩⟩,⟨⟨⟨Z292,Z5379,Z292,Z292⟩,⟨Z1360,(R Z6288 u75 75),Z1360,Z1360⟩,⟨Z2339,Z7416,Z2339,Z2339⟩,Z3352⟩,⟨⟨Z522,Z5582,Z522,Z522⟩,⟨(R u96 Z1647 96),Z6718,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z7801,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,Z3658⟩,⟨⟨Z894,Z5788,Z894,Z894⟩,⟨Z1870,(R Z6930 u75 75),Z1870,Z1870⟩,(R u55 (R (R Z2808 u51 51) u53 53) 55),Z3869⟩,⟨⟨Z1095,(R Z5968 u75 75),Z1095,Z1095⟩,⟨(R u9 Z2090 9),Z7146,(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3054,Z5185⟩⟩⟩,⟨⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z5257,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u85 Z1175 85),Z6064,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u74 Z2171 74),(R Z7305 u75 75),(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u61 Z3115 61)⟩,⟨⟨Z343,Z5415,Z343,Z343⟩,⟨(R u96 Z1452 96),Z6352,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2386 112),Z7477,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3436⟩,⟨⟨Z634,Z5695,Z634,Z634⟩,⟨Z1750,(R Z6771 u75 75),Z1750,Z1750⟩,Z2646,Z3765⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5824,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1943,Z6998,Z1943,Z1943⟩,Z2946,Z4843⟩⟩,⟨⟨⟨Z177,Z5306,Z177,Z177⟩,⟨(R u96 Z1238 96),Z6132,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2238 u75 75),(R Z7354 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3211⟩,⟨⟨Z400,Z5508,Z400,Z400⟩,⟨(R u32 Z1535 32),Z6428,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2433 112),Z7543,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3500⟩,⟨⟨(R Z697 u10 10),Z5733,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u99 Z1799 99),Z6803,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u113 (R u85 Z2714 85) 113),Z3820⟩,⟨⟨Z996,Z5849,Z996,Z996⟩,⟨(R u55 Z1980 55),(R Z7065 u75 75),(R u55 Z1980 55),(R u55 Z1980 55)⟩,(R Z2993 u121 121),Z4921⟩⟩,⟨⟨⟨Z262,Z5359,Z262,Z262⟩,⟨(R u89 (R u74 Z1336 74) 89),(R Z6244 u75 75),(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u112 Z2286 112),(R Z7390 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3320⟩,⟨⟨(R u74 Z505 74),Z5562,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1604 96),Z6632,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2479 112),Z7616,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3617⟩,⟨⟨Z774,Z5765,Z774,Z774⟩,⟨(R u99 Z1845 99),Z6894,(R u99 Z1845 99),(R u99 Z1845 99)⟩,Z2779,Z3854⟩,⟨⟨Z1037,Z5871,Z1037,Z1037⟩,⟨(R u48 Z2050 48),Z7093,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3023 u51 51),Z5072⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5389,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1395,Z6298,Z1395,Z1395⟩,⟨(R Z2345 u125 125),Z7421,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3375⟩,⟨⟨Z565,Z5597,Z565,Z565⟩,⟨(R u96 Z1651 96),Z6726,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2552 113),Z7821,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3665⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5793,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6940,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2840,Z3881⟩,⟨⟨Z1114,Z6000,Z1114,Z1114⟩,⟨(R (R Z2130 u97 97) u121 121),Z7152,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3077,Z5192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5205,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u85 Z1127 85),Z6020,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2144,Z7161,Z2144,Z2144⟩,Z3092⟩,⟨⟨Z308,Z5399,Z308,Z308⟩,⟨(R u32 Z1420 32),Z6322,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2359 48),Z7451,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3385⟩,⟨⟨(R u74 Z606 74),Z5652,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1656 96),Z6735,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2557 113),Z3708⟩,⟨⟨Z923,Z5805,Z923,Z923⟩,⟨(R (R Z1919 u69 69) u97 97),Z6952,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2878,Z4755⟩⟩,⟨⟨⟨Z158,Z5274,Z158,Z158⟩,⟨(R Z1199 u119 119),Z6080,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u74 Z2182 74),(R Z7314 u75 75),(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R u61 (R Z3131 u53 53) 61)⟩,⟨⟨(R Z349 u69 69),Z5453,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R Z1487 u21 21) u25 25),Z6376,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u48 Z2404 48),Z7493,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3456⟩,⟨⟨Z660,Z5704,Z660,Z660⟩,⟨Z1755,Z6780,Z1755,Z1755⟩,(R (R Z2652 u50 50) u51 51),Z3774⟩,⟨⟨Z971,Z5831,Z971,Z971⟩,⟨Z1956,Z7020,Z1956,Z1956⟩,Z2959,Z4865⟩⟩,⟨⟨⟨Z185,Z5330,Z185,Z185⟩,⟨(R u89 Z1281 89),Z6146,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2259 48),(R Z7371 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5548,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1556 96),Z6540,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2462 48),Z7589,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3510⟩,⟨⟨Z721,Z5745,Z721,Z721⟩,⟨(R u99 Z1811 99),Z6841,(R u99 Z1811 99),(R u99 Z1811 99)⟩,Z2750,Z3826⟩,⟨⟨Z1015,Z5858,Z1015,Z1015⟩,⟨Z2007,Z7075,Z2007,Z2007⟩,Z2998,Z4948⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5369,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u89 (R u74 Z1341 74) 89),(R Z6266 u75 75),(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u61 Z2314 61),Z7404,(R u61 Z2314 61),(R u61 Z2314 61)⟩,Z3331⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5570,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1633 32),Z6664,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2484 112),Z7748,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3633⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5779,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u99 Z1851 99),(R Z6919 u75 75),(R u99 Z1851 99),(R u99 Z1851 99)⟩,Z2784,Z3861⟩,⟨⟨(R u85 Z1070 85),Z5922,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u112 Z2067 112),Z7104,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3044,Z5147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5231,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1133,(R Z6040 u75 75),Z1133,Z1133⟩,⟨Z2164,(R Z7293 u75 75),Z2164,Z2164⟩,Z3103⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5408,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1432 32),Z6330,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2363 48),Z7466,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3394⟩,⟨⟨Z621,Z5679,Z621,Z621⟩,⟨Z1723,Z6742,Z1723,Z1723⟩,(R u113 (R u99 Z2604 99) 113),Z3758⟩,⟨⟨(R Z930 u81 81),Z5811,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1924,Z6964,Z1924,Z1924⟩,(R Z2891 u119 119),Z4769⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5287,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1218 32),(R Z6106 u75 75),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2205,(R Z7322 u75 75),Z2205,Z2205⟩,(R u61 Z3167 61)⟩,⟨⟨Z366,Z5480,Z366,Z366⟩,⟨(R u89 (R u85 Z1503 85) 89),Z6392,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u48 Z2409 48),Z7524,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3488⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5714,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R Z1760 u97 97),Z6787,(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2675,Z3800⟩,⟨⟨(R Z984 u81 81),Z5835,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1960,(R Z7054 u75 75),Z1960,Z1960⟩,(R Z2968 u50 50),Z4882⟩⟩,⟨⟨⟨Z189,Z5336,Z189,Z189⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6160,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2273 112),(R Z7378 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u74 Z498 74),Z5555,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1580 32),Z6560,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2472 112),Z7595,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3528⟩,⟨⟨Z741,Z5750,Z741,Z741⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6861,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R (R Z2757 u50 50) u53 53),Z3830⟩,⟨⟨Z1022,Z5864,Z1022,Z1022⟩,⟨Z2018,Z7082,Z2018,Z2018⟩,Z3006,Z5028⟩⟩,⟨⟨⟨Z288,Z5374,Z288,Z288⟩,⟨(R u74 Z1349 74),(R Z6276 u75 75),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2330,Z7409,Z2330,Z2330⟩,Z3339⟩,⟨⟨(R u9 Z516 9),Z5576,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u96 Z1644 96),Z6704,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2506 113),Z7797,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3641⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5785,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1856,(R Z6926 u75 75),Z1856,Z1856⟩,(R u55 Z2796 55),Z3866⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5956,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u112 Z2074 112),Z7134,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3049 u121 121),Z5179⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5252,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u55 Z1155 55),Z6048,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z2168,(R Z7300 u75 75),Z2168,Z2168⟩,(R u61 Z3109 61)⟩,⟨⟨Z332,Z5412,Z332,Z332⟩,⟨(R u96 Z1446 96),Z6342,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2377 112),Z7472,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3432⟩,⟨⟨Z628,Z5686,Z628,Z628⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6764 u75 75),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u113 (R u99 Z2617 99) 113),Z3762⟩,⟨⟨(R Z934 u81 81),Z5815,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1937,Z6969,Z1937,Z1937⟩,(R u61 (R u49 Z2904 49) 61),Z4793⟩⟩,⟨⟨⟨Z174,Z5303,Z174,Z174⟩,⟨(R u96 Z1232 96),Z6116,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2218,(R Z7327 u75 75),Z2218,Z2218⟩,(R Z3206 u125 125)⟩,⟨⟨Z380,Z5503,Z380,Z380⟩,⟨(R u32 Z1532 32),Z6422,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2430 112),Z7529,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3495⟩,⟨⟨(R Z693 u10 10),Z5723,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u99 Z1796 99),Z6796,(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z2679,Z3816⟩,⟨⟨Z989,Z5846,Z989,Z989⟩,⟨Z1974,(R Z7061 u75 75),Z1974,Z1974⟩,Z2985,Z4902⟩⟩,⟨⟨⟨Z193,Z5353,Z193,Z193⟩,⟨(R (R Z1330 u10 10) u25 25),(R Z6238 u75 75),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u112 Z2280 112),(R Z7385 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u74 Z502 74),Z5559,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1601 96),Z6612,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2476 112),Z7612,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3613⟩,⟨⟨Z764,Z5759,Z764,Z764⟩,⟨(R Z1839 u35 35),Z6867,(R Z1839 u35 35),(R Z1839 u35 35)⟩,Z2774,Z3847⟩,⟨⟨Z1027,Z5868,Z1027,Z1027⟩,⟨(R u48 Z2044 48),Z7089,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3018,Z5062⟩⟩,⟨⟨⟨Z293,Z5381,Z293,Z293⟩,⟨Z1380,Z6293,Z1380,Z1380⟩,⟨(R Z2342 u125 125),Z7417,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3357⟩,⟨⟨(R u9 Z524 9),Z5584,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1648 96),Z6721,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2549 113),Z7806,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3660⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5789,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1871,Z6932,Z1871,Z1871⟩,(R u55 (R (R Z2809 u51 51) u53 53) 55),Z3874⟩,⟨⟨Z1107,Z5970,Z1107,Z1107⟩,⟨(R u9 Z2096 9),Z7147,(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3056,Z5186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5263,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1177 85),Z6072,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u74 Z2172 74),(R Z7307 u75 75),(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R u61 Z3117 61)⟩,⟨⟨Z344,Z5416,Z344,Z344⟩,⟨(R u96 Z1457 96),Z6362,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2387 112),Z7480,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3437⟩,⟨⟨(R u9 Z637 9),Z5697,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1751,(R Z6772 u75 75),Z1751,Z1751⟩,Z2647,Z3767⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5825,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1951,Z6999,Z1951,Z1951⟩,Z2947,Z4846⟩⟩,⟨⟨⟨Z178,Z5308,Z178,Z178⟩,⟨(R u96 Z1241 96),Z6137,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2248 48),(R Z7355 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u61 (R u55 Z3222 55) 61)⟩,⟨⟨Z403,Z5526,Z403,Z403⟩,⟨(R u96 Z1546 96),Z6432,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2434 112),Z7544,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3501⟩,⟨⟨(R u74 Z702 74),Z5734,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u99 Z1800 99),Z6808,(R u99 Z1800 99),(R u99 Z1800 99)⟩,(R u113 (R u85 Z2726 85) 113),Z3821⟩,⟨⟨Z998,Z5851,Z998,Z998⟩,⟨(R u55 Z1991 55),(R Z7066 u75 75),(R u55 Z1991 55),(R u55 Z1991 55)⟩,(R Z2994 u121 121),Z4928⟩⟩,⟨⟨⟨Z263,Z5360,Z263,Z263⟩,⟨(R u89 Z1337 89),(R Z6254 u75 75),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2287 112),(R Z7395 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3322⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5563,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1605 96),Z6636,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2480 112),Z7618,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3618⟩,⟨⟨(R Z775 u75 75),Z5769,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u99 Z1846 99),Z6896,(R u99 Z1846 99),(R u99 Z1846 99)⟩,Z2780,Z3855⟩,⟨⟨Z1038,Z5872,Z1038,Z1038⟩,⟨(R u112 Z2058 112),Z7099,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3025 u51 51),Z5078⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5391,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u89 Z1397 89),Z6310,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2346 u125 125),Z7445,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3378⟩,⟨⟨(R Z588 u10 10),Z5621,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1652 96),Z6728,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2553 113),Z7824,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3668⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5794,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6941,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u55 Z2841 55),Z4733⟩,⟨⟨(R Z1119 u21 21),Z6002,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z7153,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3078,Z5196⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27643 ok27643)
