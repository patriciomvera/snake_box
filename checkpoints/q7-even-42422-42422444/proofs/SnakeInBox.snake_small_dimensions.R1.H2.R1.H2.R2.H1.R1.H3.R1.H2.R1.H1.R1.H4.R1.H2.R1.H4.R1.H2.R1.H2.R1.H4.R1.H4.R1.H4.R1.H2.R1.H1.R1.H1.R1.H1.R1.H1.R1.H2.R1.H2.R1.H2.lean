import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s28407 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 684626310546522128) (lf 1062939679395774500) (lf 286731)) (node (lf 57727112241189) (lf 7895918118056491204636) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027432133) (lf 725157614459142152) (lf 14027432133) (lf 14027432133)) (node (lf 136355885252788) (lf 9529622542) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 42334217805837) (lf 1135001672419401772) (lf 137454792163436) (lf 42334217805837)) (node (lf 1378133375302656034) (lf 9372026939125384740892) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 102762974726248130400632852) (lf 88520753217558) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105473) (lf 945833994992893966) (lf 2105473) (lf 2105473))) (node (node (lf 14161436819) (lf 1144052852273938499) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 9371729708147047514152) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869901) (lf 97867340365874) (lf 6241869901) (lf 6241869901)) (node (lf 3391773) (lf 7919697940) (lf 3391773) (lf 3391773))) (node (node (lf 33537051025429) (lf 6198817661073102192664) (lf 33537051025429) (lf 33537051025429)) (node (lf 2105533) (lf 9371927869829187059758) (lf 2105533) (lf 2105533)) (node (lf 62129453998121) (lf 801715507442368520) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359063) (lf 7382286362) (lf 3359063) (lf 3359063)))) (node (node (node (lf 882795696314450053) (lf 1134986279256612880) (lf 97863514603558) (lf 882795696314450053)) (node (lf 26941055082509) (lf 7895981168451274506268) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448463) (lf 88520081489932) (lf 14027448463) (lf 14027448463)) (node (lf 140754200461528) (lf 675618017350172686) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 7526974222789667537028) (lf 963869282075574307) (lf 8707809066472044118084) (lf 7526974222789667537028)) (node (lf 93091568025198314593337380) (lf 7822203200455068467230) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426781003799) (lf 17247879194) (lf 65426781003799) (lf 65426781003799)) (node (lf 3285391) (lf 82470754238484) (lf 3285391) (lf 3285391))) (node (node (lf 1252030385236410391) (lf 9371648630159615164432) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8389107757) (lf 9371864816135868874792) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 1157559260491448428) (lf 16980353229) (lf 16980353229)) (node (lf 3260711) (lf 738672810179985430) (lf 3260711) (lf 3260711))) (node (node (lf 34636696870927) (lf 7895981166252251250712) (lf 34636696870927) (lf 34636696870927)) (node (lf 112713432342661) (lf 9371873831031705026614) (lf 112713432342661) (lf 112713432342661)) (node (lf 68726792233005) (lf 6567680478356856487948) (lf 68726792233005) (lf 68726792233005)) (node (lf 3260771) (lf 97863917256730) (lf 3260771) (lf 3260771)))) (node (node (node (lf 9740205152083657228297) (lf 1143997876691820568) (lf 137447141654566) (lf 9740205152083657228297)) (node (lf 1062952877763625100) (lf 9371765730346996776988) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027448525) (lf 738678859104550926) (lf 14027448525) (lf 14027448525)) (node (lf 1144052860663316666) (lf 9529769998) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 87420906365067) (lf 1144016568389754938) (lf 1062964968700084306) (lf 87420906365067)) (node (lf 30239992635415) (lf 7527109338470707314718) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385289) (lf 17247830054) (lf 5973385289) (lf 5973385289)) (node (lf 3178765) (lf 90166933094420) (lf 3178765) (lf 3178765))) (node (node (lf 7896026205551489900690) (lf 7379508356586416799760) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8523341883) (lf 9371864818334892130348) (lf 8523341883) (lf 8523341883)) (node (lf 14967070879) (lf 738665108095533064) (lf 14967070879) (lf 14967070879)) (node (lf 3359035) (lf 134150485868566) (lf 3359035) (lf 3359035))) (node (node (lf 8191210140627843072142) (lf 9371765728147973521432) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117661570236550) (lf 9372080998813587701818) (lf 117661570236550) (lf 117661570236550)) (node (lf 62129856929839) (lf 76968364294156) (lf 62129856929839) (lf 62129856929839)) (node (lf 3506545) (lf 137447141720090) (lf 3506545) (lf 3506545)))) (node (node (node (lf 7379454317793297612932) (lf 1080950779504255006) (lf 134153572876356) (lf 7379454317793297612932)) (node (lf 3288670225) (lf 9371864809538799108124) (lf 3288670225) (lf 3288670225)) (node (lf 118211795902611) (lf 1318932) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664527069) (lf 7748434229762512535566) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 26939175854089) (lf 1144027563506122819) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639541) (lf 7896161313535881281566) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 1319016) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 14093533204) (lf 3162391) (lf 3162391))) (node (node (lf 17044376608779) (lf 9298122862643030704144) (lf 17044376608779) (lf 17044376608779)) (node (lf 17114325151) (lf 9371783754641110941742) (lf 17114325151) (lf 17114325151)) (node (lf 1826977) (lf 6567779555349635563528) (lf 1826977) (lf 1826977)) (node (lf 3457353) (lf 945838392502534166) (lf 3457353) (lf 3457353))) (node (node (lf 1315079681179164706) (lf 9371900836136794882072) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 13893214347) (lf 9372026966613175435342) (lf 13893214347) (lf 13893214347)) (node (lf 140753663525072) (lf 129751768203276) (lf 140753663525072) (lf 140753663525072)) (node (lf 3539321) (lf 11006820388) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1138821) (lf 783705504496336912) (lf 1125990074984349732) (lf 1138821)) (node (lf 57728185999369) (lf 9297870667660967264284) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906480325) (lf 725162012505718792) (lf 15906480325) (lf 15906480325)) (node (lf 69827109511223) (lf 1062927584632930318) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 9887797121271134789642) (lf 837765192699297838) (lf 137455329034356) (lf 9887797121271134789642)) (node (lf 102816485367955) (lf 6715371534432717832222) (lf 102816485367955) (lf 102816485367955)) (node (lf 121510330785989) (lf 10804838426) (lf 121510330785989) (lf 121510330785989)) (node (lf 1056881) (lf 1062927584767868942) (lf 1056881) (lf 1056881))) (node (node (lf 46732801155093) (lf 7379382255796850196496) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004373065261234) (lf 9297978760649094119464) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8389369941) (lf 1157559257807093828) (lf 8389369941) (lf 8389369941)) (node (lf 3408159) (lf 801723200399687702) (lf 3408159) (lf 3408159))) (node (node (lf 85837127663781805736280084) (lf 6862900447727854010392) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1450145) (lf 9298276001523035996206) (lf 1450145) (lf 1450145)) (node (lf 1621357445551554600) (lf 945830695518486536) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3359067) (lf 11945787418) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10134610055) (lf 783709902542848024) (lf 107759119400998) (lf 10134610055)) (node (lf 90673421238059478307602444) (lf 6862972507520915324956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972559) (lf 9395511308) (lf 14966972559) (lf 14966972559)) (node (lf 2056315) (lf 801718802353176590) (lf 2056315) (lf 2056315))) (node (node (lf 7527046286980976582788) (lf 927841584031490102) (lf 107760059220036) (lf 7527046286980976582788)) (node (lf 103915996995749) (lf 6715425577628246376478) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384979) (lf 11006148641) (lf 14564384979) (lf 14564384979)) (node (lf 3350935) (lf 213012) (lf 3350935) (lf 3350935))) (node (node (lf 87421443301523) (lf 7822131135164449013776) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685107357) (lf 9298122875837170237480) (lf 12685107357) (lf 12685107357)) (node (lf 6376087639) (lf 137449758998638) (lf 6376087639) (lf 6376087639)) (node (lf 3457321) (lf 882787994900414486) (lf 3457321) (lf 3457321))) (node (node (lf 52228882882575) (lf 9371729699350954491928) (lf 52228882882575) (lf 52228882882575)) (node (lf 112163609419908) (lf 9150548930943806783542) (lf 112163609419908) (lf 112163609419908)) (node (lf 13429788191944845393964) (lf 9224011624975863758860) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3211625) (lf 107759119400986) (lf 3211625) (lf 3211625)))) (node (node (node (lf 84122371432581) (lf 819740897712562204) (lf 107764085456946) (lf 84122371432581)) (node (lf 104465417232526) (lf 8043618171436002656284) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027432137) (lf 17248141326) (lf 14027432137) (lf 14027432137)) (node (lf 68727732084845) (lf 78072707858446) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 96217938911371) (lf 1117002666804314179) (lf 1126015363751723090) (lf 96217938911371)) (node (lf 93696104730989123407757334) (lf 8855274911780210950174) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973286937) (lf 17247879206) (lf 5973286937) (lf 5973286937)) (node (lf 3244303) (lf 1125990074983677972) (lf 3244303) (lf 3244303))) (node (node (lf 1253401) (lf 9371783738148436525072) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 9298140892434703007788) (lf 4228243487) (lf 4228243487)) (node (lf 17114587343) (lf 74773770174472) (lf 17114587343) (lf 17114587343)) (node (lf 3440961) (lf 8707664925995200561174) (lf 3440961) (lf 3440961))) (node (node (lf 270361) (lf 7822320290746845429784) (lf 270361) (lf 270361)) (node (lf 12101532535098593321028) (lf 7896161336625625464904) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 69826438324303) (lf 1125976880844062732) (lf 69826438324303) (lf 69826438324303)) (node (lf 3277173) (lf 90166933110820) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1006739467) (lf 1144001175226966046) (lf 129756465823826) (lf 1006739467)) (node (lf 11879702697) (lf 9371873816738053865500) (lf 11879702697) (lf 11879702697)) (node (lf 981902380739747986) (lf 10805379092) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9445872513900345000124) (lf 9002812826777043746830) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 82209907429036952849072136) (lf 1080981565829988387) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639157) (lf 8855419026968287068190) (lf 12416639157) (lf 12416639157)) (node (lf 67626072694811) (lf 17248911468) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293463) (lf 16375513108) (lf 3293463) (lf 3293463))) (node (node (lf 50029725442059) (lf 5829873772398985314328) (lf 50029725442059) (lf 50029725442059)) (node (lf 466993) (lf 8855337970971087274030) (lf 466993) (lf 466993)) (node (lf 1810593) (lf 9127116808) (lf 1810593) (lf 1810593)) (node (lf 3490125) (lf 1125982378402889750) (lf 3490125) (lf 3490125))) (node (node (lf 810742502202318980) (lf 9298239960631389061144) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 119860593524874) (lf 9371909876321398472788) (lf 119860593524874) (lf 119860593524874)) (node (lf 2007157) (lf 137448349712396) (lf 2007157) (lf 2007157)) (node (lf 3277179) (lf 801730900605157412) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 1204363) (lf 918813493921603600) (lf 852006) (lf 1204363)) (node (lf 101716168319113) (lf 7379454319987958022172) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906480269) (lf 10805641224) (lf 15906480269) (lf 15906480269)) (node (lf 1684412239320891446) (lf 675618011981463566) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 112711552835723) (lf 954858784151855150) (lf 945853785262669874) (lf 112711552835723)) (node (lf 102266796662930) (lf 8043537107742221467678) (lf 102266796662930) (lf 102266796662930)) (node (lf 134705007206597) (lf 1056794) (lf 134705007206597) (lf 134705007206597)) (node (lf 2105585) (lf 1098956382323769358) (lf 2105585) (lf 2105585))) (node (node (lf 10182981059645553180693) (lf 9297843639466133225488) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 137451705688242) (lf 9371783751342576058408) (lf 137451705688242) (lf 137451705688242)) (node (lf 8389369885) (lf 10805428328) (lf 8389369885) (lf 8389369885)) (node (lf 3195173) (lf 82470754271254) (lf 3195173) (lf 3195173))) (node (node (lf 120957017759884) (lf 8043492068447412797464) (lf 120957017759884) (lf 120957017759884)) (node (lf 565315) (lf 9371765743541136310324) (lf 565315) (lf 565315)) (node (lf 8255299691) (lf 945830696458010632) (lf 8255299691) (lf 8255299691)) (node (lf 3440993) (lf 15838576666) (lf 3440993) (lf 3440993)))) (node (node (node (lf 22541666230281) (lf 900803493190197272) (lf 1062964968028782630) (lf 22541666230281)) (node (lf 103915460010125) (lf 8855220867485170778140) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465225) (lf 141296640262156) (lf 5436465225) (lf 5436465225)) (node (lf 69827243499579) (lf 738668406764765198) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 43432789811215) (lf 900822184887869498) (lf 9224471022924181962820) (lf 43432789811215)) (node (lf 134702859460773) (lf 6863008537417445982238) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976631447) (lf 90170758856740) (lf 122609976631447) (lf 122609976631447)) (node (lf 3514795) (lf 7382188052) (lf 3514795) (lf 3514795))) (node (node (lf 118208171548823) (lf 7600815242275805528080) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091061) (lf 9372026945722454507560) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 630578716367486984) (lf 8523604055) (lf 8523604055)) (node (lf 3162419) (lf 1098960780235423766) (lf 3162419) (lf 3162419))) (node (node (lf 86441664369572614550798350) (lf 7896017195049270280216) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1695945) (lf 9372080996614564446262) (lf 1695945) (lf 1695945)) (node (lf 139104127393965) (lf 9395404812) (lf 139104127393965) (lf 139104127393965)) (node (lf 3244397) (lf 1126007667169984538) (lf 3244397) (lf 3244397)))) (node (node (node (lf 110512261111941) (lf 1116978477548199964) (lf 11946278962) (lf 110512261111941)) (node (lf 104465417232526) (lf 9371783744745506291740) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027399313) (lf 88520216346638) (lf 14027399313) (lf 14027399313)) (node (lf 114852675792889672658288700) (lf 107761669537806) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7600842263877932630150) (lf 1135019264605519939) (lf 137447141720174) (lf 7600842263877932630150)) (node (lf 104465954169010) (lf 7600959365160463040542) (lf 104465954169010) (lf 104465954169010)) (node (lf 16711885015) (lf 17248436274) (lf 16711885015) (lf 16711885015)) (node (lf 3490065) (lf 115454224154644) (lf 3490065) (lf 3490065))) (node (node (lf 84628054252200188107210772) (lf 8043681215233716191248) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325103) (lf 9372080991117006307372) (lf 12819325103) (lf 12819325103)) (node (lf 778333) (lf 7231799291609604079624) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 9224173760060007530518) (lf 3547567) (lf 3547567))) (node (node (lf 1319065) (lf 9371846792941266337816) (lf 1319065) (lf 1319065)) (node (lf 14027399365) (lf 9298122893429356281928) (lf 14027399365) (lf 14027399365)) (node (lf 13503584177088541573198) (lf 9002749775282748817420) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3252619) (lf 1125990074983694372) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597722763) (lf 1080956277062172707) (lf 137453047332946) (lf 9597722763)) (node (lf 11879686289) (lf 8855401011470265925660) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 10805493780) (lf 1744981) (lf 1744981)) (node (lf 69827243729007) (lf 882783599270068238) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 114908697059465) (lf 1117012562409111587) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416622761) (lf 9372026940224896368670) (lf 12416622761) (lf 12416622761)) (node (lf 16846135515) (lf 16375513121) (lf 16846135515) (lf 16846135515)) (node (lf 3424537) (lf 945853783786012692) (lf 3424537) (lf 3424537))) (node (node (lf 50031738740763) (lf 6715317487938654404632) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564861) (lf 8855364992568851546158) (lf 1564861) (lf 1564861)) (node (lf 2105553) (lf 107761266884616) (lf 2105553) (lf 2105553)) (node (lf 3195219) (lf 90166933094426) (lf 3195219) (lf 3195219))) (node (node (lf 98967590576260) (lf 6420178592157042720796) (lf 98967590576260) (lf 98967590576260)) (node (lf 1679437) (lf 9372026971011221946454) (lf 1679437) (lf 1679437)) (node (lf 1675405039931916340) (lf 882782499758440460) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3441021) (lf 7748515306650433257508) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 13221568645) (lf 1080943082922598416) (lf 966694) (lf 13221568645)) (node (lf 101166412497032) (lf 8043537106642709839900) (lf 101166412497032) (lf 101166412497032)) (node (lf 61029271330831) (lf 1157554855733985288) (lf 61029271330831) (lf 61029271330831)) (node (lf 66528306077753) (lf 7748308128972945932302) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 112711552868493) (lf 1116988373153112110) (lf 97863917699122) (lf 112711552868493)) (node (lf 64324987412517) (lf 9371720695450234617886) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098997070630109380) (lf 115459526115354) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3219847) (lf 82465922400276) (lf 3219847) (lf 3219847))) (node (node (lf 30238650343447) (lf 7379400270195359711248) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074925) (lf 8855337967672552390696) (lf 4094074925) (lf 4094074925)) (node (lf 14832853149) (lf 17247944808) (lf 14832853149) (lf 14832853149)) (node (lf 3326245) (lf 90170020102166) (lf 3326245) (lf 3326245))) (node (node (lf 1302559) (lf 6420223625954293252120) (lf 1302559) (lf 1302559)) (node (lf 1459208065542299714) (lf 8043618185729653817398) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 59930564993069) (lf 639588114242846732) (lf 59930564993069) (lf 59930564993069)) (node (lf 3539297) (lf 16778215450) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1188972293469110281) (lf 1080947480969371672) (lf 129749754937382) (lf 1188972293469110281)) (node (lf 846773498580074636) (lf 7379517370382741323804) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436448785) (lf 88520215658510) (lf 5436448785) (lf 5436448785)) (node (lf 139105067032763) (lf 738668411193950222) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 9961593097067841052682) (lf 963872580610580538) (lf 115456640614482) (lf 9961593097067841052682)) (node (lf 1098979476296319140) (lf 9150404802561591132190) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777753) (lf 2105382) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 11006148628) (lf 3260681) (lf 3260681))) (node (node (lf 118209782145171) (lf 7600842263873569800208) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 9371765739143089799212) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 7748272096877392019464) (lf 8523603999) (lf 8523603999)) (node (lf 3326259) (lf 115458787917846) (lf 3326259) (lf 3326259))) (node (node (lf 855771900802154638) (lf 7896026202248525037592) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1761487) (lf 9150566947541339553850) (lf 1761487) (lf 1761487)) (node (lf 138554371571884) (lf 82472767504396) (lf 138554371571884) (lf 138554371571884)) (node (lf 3408241) (lf 129749754937370) (lf 3408241) (lf 3408241)))) (node (node (node (lf 110512261243017) (lf 954849988058832926) (lf 115461874925636) (lf 110512261243017)) (node (lf 3288719401) (lf 8855337961075482624028) (lf 3288719401) (lf 3288719401)) (node (lf 1522263958689046594) (lf 17247191060) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139105067245789) (lf 9530359822) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1187857) (lf 981897974504865859) (lf 1187857) (lf 1187857)) (node (lf 104465887019158) (lf 8043699237328807100446) (lf 104465887019158) (lf 104465887019158)) (node (lf 14564368537) (lf 14093533217) (lf 14564368537) (lf 14564368537)) (node (lf 3227925) (lf 7919157268) (lf 3227925) (lf 3227925))) (node (node (lf 972865490711134344) (lf 9371864802941729341456) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819292319) (lf 7600896323561772761134) (lf 12819292319) (lf 12819292319)) (node (lf 1827037) (lf 74769341038600) (lf 1827037) (lf 1827037)) (node (lf 3260741) (lf 9002893895968383074326) (lf 3260741) (lf 3260741))) (node (node (lf 417827) (lf 8855364980474223640600) (lf 417827) (lf 417827)) (node (lf 14564270217) (lf 9372062994310682837068) (lf 14564270217) (lf 14564270217)) (node (lf 62129856946281) (lf 97865930522636) (lf 62129856946281) (lf 62129856946281)) (node (lf 3408249) (lf 11006705700) (lf 3408249) (lf 3408249)))) (node (node (node (lf 42332338626571) (lf 1144006672785104936) (lf 16778215528) (lf 42332338626571)) (node (lf 16174686353) (lf 9150566931048665137180) (lf 16174686353) (lf 16174686353)) (node (lf 48933972254741) (lf 10805755926) (lf 48933972254741) (lf 48933972254741)) (node (lf 115457138711701987074490430) (lf 945833994053369870) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 7674638256168252850312) (lf 1144046255204073507) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622825) (lf 7600842277067709333544) (lf 16711622825) (lf 16711622825)) (node (lf 16846119123) (lf 2105462) (lf 16846119123) (lf 16846119123)) (node (lf 3162395) (lf 107760058925076) (lf 3162395) (lf 3162395))) (node (node (lf 10404369013426366930954) (lf 7895909108658213191704) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 2105535) (lf 9298113871936450363438) (lf 2105535) (lf 2105535)) (node (lf 876579) (lf 9127706632) (lf 876579) (lf 876579)) (node (lf 3342675) (lf 311322) (lf 3342675) (lf 3342675))) (node (node (lf 1324087979945549858) (lf 7379409283991684235292) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 59928551661581) (lf 88520082333708) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905641074869) (lf 945832895481266188) (lf 136905641074869) (lf 136905641074869)) (node (lf 3359103) (lf 882795694837497892) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 548875) (lf 711647910458277904) (lf 9224434976534976888868) (lf 548875)) (node (lf 57727112241161) (lf 8043492070646436053020) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906513101) (lf 1157503178686709768) (lf 15906513101) (lf 15906513101)) (node (lf 138554908508340) (lf 801718802353127438) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 9887652997286160605194) (lf 1144008871808360492) (lf 16375513198) (lf 9887652997286160605194)) (node (lf 1378133375436873762) (lf 9372062967922403770396) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 102762974726248130400518164) (lf 141297311350806) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1056895) (lf 9224317870850037137422) (lf 1056895) (lf 1056895))) (node (node (lf 115460667523219) (lf 5756068777307456864272) (lf 115460667523219) (lf 115460667523219)) (node (lf 138001394393267) (lf 7379508369780556333096) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369947) (lf 141299190513714) (lf 8389369947) (lf 8389369947)) (node (lf 3440925) (lf 7919747092) (lf 3440925) (lf 3440925))) (node (node (lf 51129237069845) (lf 6346391613663047041048) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515697) (lf 9150666020136072118318) (lf 1515697) (lf 1515697)) (node (lf 66527500509225) (lf 9002812823478508863496) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424599) (lf 134148203528218) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9597689991) (lf 1143993478645571600) (lf 1062947375842476070) (lf 9597689991)) (node (lf 59926403915789) (lf 8043555121041219354652) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448463) (lf 141296639623180) (lf 14027448463) (lf 14027448463)) (node (lf 140754200461496) (lf 738668406630465550) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 7527046280383705464964) (lf 981883680853491747) (lf 945863681269973060) (lf 7527046280383705464964)) (node (lf 93091568025198314593222676) (lf 7895990176750040891422) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12617996333166656897046) (lf 17247944730) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3293443) (lf 82471291109396) (lf 3293443) (lf 3293443))) (node (node (lf 1252047977422454807) (lf 6420178585559972954128) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8389107741) (lf 9371873823335123632168) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 1126029660020228204) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 9224110709665224228886) (lf 3309863) (lf 3309863))) (node (node (lf 52228882915343) (lf 7379481339386699038744) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111478853765) (lf 7896161326730020814902) (lf 117111478853765) (lf 117111478853765)) (node (lf 13429788193594314408012) (lf 639588119879991308) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3309923) (lf 97864454127642) (lf 3309923) (lf 3309923)))) (node (node (node (lf 92918464454791) (lf 711654505380560924) (lf 134148338384934) (lf 92918464454791)) (node (lf 8707709976289488437388) (lf 7379535384781250838556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448521) (lf 88520215805966) (lf 14027448521) (lf 14027448521)) (node (lf 138555311210682) (lf 801718802353274894) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 113809185431687) (lf 954873077803057187) (lf 9224435001823744327762) (lf 113809185431687)) (node (lf 65424633258023) (lf 7600896314765679738910) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901717) (lf 129753177489446) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 90167335747604) (lf 3244301) (lf 3244301))) (node (node (lf 7896026202252887867526) (lf 7822239221555506102288) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228309039) (lf 9371873825534146887724) (lf 4228309039) (lf 4228309039)) (node (lf 14967038159) (lf 74769340989448) (lf 14967038159) (lf 14967038159)) (node (lf 3350935) (lf 10067296278) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 7379535382582227583000) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 9371864833728054919240) (lf 1646665) (lf 1646665)) (node (lf 69826572574799) (lf 9395453964) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539313) (lf 11006165028) (lf 3539313) (lf 3539313)))) (node (node (node (lf 7379454317793767399558) (lf 1116979577059827742) (lf 13154304068) (lf 7379454317793767399558)) (node (lf 7583703081) (lf 7822347314543632957468) (lf 7583703081) (lf 7583703081)) (node (lf 120410819158163) (lf 1056788) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664527037) (lf 801718805977251854) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 44531361882121) (lf 963886874261880867) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825541145) (lf 8043735266125826129950) (lf 3825541145) (lf 3825541145)) (node (lf 51133398278171) (lf 2105448) (lf 51133398278171) (lf 51133398278171)) (node (lf 3211543) (lf 851988) (lf 3211543) (lf 3211543))) (node (node (lf 32437673631771) (lf 9298239956233342550032) (lf 32437673631771) (lf 32437673631771)) (node (lf 516145) (lf 7600959373956556062766) (lf 516145) (lf 516145)) (node (lf 1810649) (lf 7231862342004387381256) (lf 1810649) (lf 1810649)) (node (lf 3539273) (lf 9002956946363166375958) (lf 3539273) (lf 3539273))) (node (node (lf 1315079681447600162) (lf 8855401009271242670104) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 14698520715) (lf 9372081009808703979598) (lf 14698520715) (lf 14698520715)) (node (lf 140753663525040) (lf 9396142092) (lf 140753663525040) (lf 140753663525040)) (node (lf 3187075) (lf 137449960325156) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 810727102260609040) (lf 11945787430) (lf 1204357)) (node (lf 89464347826477860678582280) (lf 9371657643955939688476) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 13758931085) (lf 88519813054472) (lf 13758931085) (lf 13758931085)) (node (lf 66528440148023) (lf 1098956382188765198) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 95117487743115) (lf 900815587818102830) (lf 16778215542) (lf 95117487743115)) (node (lf 102266796671155) (lf 7379454321087469649950) (lf 102266796671155) (lf 102266796671155)) (node (lf 134705007206611) (lf 17247289370) (lf 134705007206611) (lf 134705007206611)) (node (lf 2105599) (lf 9003074035555431710734) (lf 2105599) (lf 2105599))) (node (node (lf 46732801187861) (lf 7600743184681767469072) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004373065261234) (lf 9371765736944066543656) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6241820701) (lf 1157559258746617938) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 882787994900316182) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663781805736280076) (lf 7379409281792660979736) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105521) (lf 9372062977818008420398) (lf 2105521) (lf 2105521)) (node (lf 1621361843598065704) (lf 8707809033486695284744) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3318163) (lf 13153894426) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1171591) (lf 819738698689306648) (lf 1098986069003108390) (lf 1171591)) (node (lf 97318390243469) (lf 7822203199355556839452) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972559) (lf 10805673996) (lf 14966972559) (lf 14966972559)) (node (lf 69827377979483) (lf 945833992576516110) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1171471) (lf 954863182198259747) (lf 1126007667170279492) (lf 1171471)) (node (lf 134702859460787) (lf 7822230222052832739358) (lf 134702859460787) (lf 134702859460787)) (node (lf 119311441748119) (lf 11007172644) (lf 119311441748119) (lf 119311441748119)) (node (lf 3416479) (lf 97859890528276) (lf 3416479) (lf 3416479))) (node (node (lf 100615582834835) (lf 8043492064049366286352) (lf 100615582834835) (lf 100615582834835)) (node (lf 16980091067) (lf 9371909852132142661672) (lf 16980091067) (lf 16980091067)) (node (lf 8523604059) (lf 141304022384750) (lf 8523604059) (lf 8523604059)) (node (lf 3522857) (lf 945838390623125526) (lf 3522857) (lf 3522857))) (node (node (lf 52231030431767) (lf 6715425574329711493144) (lf 52231030431767) (lf 52231030431767)) (node (lf 116561655931012) (lf 9371909859828724056118) (lf 116561655931012) (lf 116561655931012)) (node (lf 139104396091597) (lf 76967558938636) (lf 139104396091597) (lf 139104396091597)) (node (lf 3309929) (lf 107759522054170) (lf 3309929) (lf 3309929)))) (node (node (node (lf 110510650499205) (lf 837755297094647836) (lf 115460666966066) (lf 110510650499205)) (node (lf 12752126127) (lf 8855274910680699322396) (lf 12752126127) (lf 12752126127)) (node (lf 16174948557) (lf 801729253887852558) (lf 16174948557) (lf 16174948557)) (node (lf 68727329366109) (lf 78073244729358) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 113810124955787) (lf 1144024264971190339) (lf 9224471030620763357266) (lf 113810124955787)) (node (lf 101717107957911) (lf 9150422816960100646942) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901657) (lf 17247944742) (lf 8120901657) (lf 8120901657)) (node (lf 3408145) (lf 311316) (lf 3408145) (lf 3408145))) (node (node (lf 13745439023113) (lf 7600959357463881646096) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341871) (lf 9371927868729675431980) (lf 8523341871) (lf 8523341871)) (node (lf 14966972575) (lf 1098953083653881864) (lf 14966972575) (lf 14966972575)) (node (lf 3473729) (lf 801723204426416150) (lf 3473729) (lf 3473729))) (node (node (lf 270353) (lf 7896107267041817853976) (lf 270353) (lf 270353)) (node (lf 12101460473106039078920) (lf 8855392028460266979400) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 69826438324271) (lf 90169349013516) (lf 69826438324271) (lf 69826438324271)) (node (lf 3309941) (lf 90167335764004) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1812045835) (lf 783718698635870248) (lf 14093762642) (lf 1812045835)) (node (lf 11879702673) (lf 7896161312436369653788) (lf 11879702673) (lf 11879702673)) (node (lf 117661972979858) (lf 17247830036) (lf 117661972979858) (lf 117661972979858)) (node (lf 9445872513899808129212) (lf 801718806916775950) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 82209907429036952849055752) (lf 1117010363385823267) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639145) (lf 9150566932148176764958) (lf 12416639145) (lf 12416639145)) (node (lf 12765696389844770185298) (lf 901153) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3326231) (lf 966676) (lf 3326231) (lf 3326231))) (node (node (lf 50031738724379) (lf 6198808653873847435288) (lf 50031738724379) (lf 50031738724379)) (node (lf 1056825) (lf 9150485876150976970798) (lf 1056825) (lf 1056825)) (node (lf 1777873) (lf 882780298319020040) (lf 1777873) (lf 1777873)) (node (lf 3457359) (lf 1125982378402955286) (lf 3457359) (lf 3457359))) (node (node (lf 98967590600869) (lf 9372026936926361485336) (lf 98967590600869) (lf 98967590600869)) (node (lf 13826097290) (lf 9298239993616737894484) (lf 13826097290) (lf 13826097290)) (node (lf 68727597867093) (lf 7748434228663000907788) (lf 68727597867093) (lf 68727597867093)) (node (lf 3375485) (lf 8707664933691781955620) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 80273610948740) (lf 927820693310562320) (lf 15838576678) (lf 80273610948740)) (node (lf 828759099802157192) (lf 7600815248872875294748) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 114912724033677) (lf 882794046778015752) (lf 114912724033677) (lf 114912724033677)) (node (lf 1684415537855774774) (lf 82472901722126) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 112709673787525) (lf 963865983540813870) (lf 8707809056576439468082) (lf 112709673787525)) (node (lf 1482805) (lf 6420241643651337650206) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 2105370) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162371) (lf 1125977980356444174) (lf 3162371) (lf 3162371))) (node (node (lf 1243039680132481045) (lf 5829873768000938803216) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4094124077) (lf 7600959370658021179432) (lf 4094124077) (lf 4094124077)) (node (lf 14832853205) (lf 17247879272) (lf 14832853205) (lf 14832853205)) (node (lf 3227941) (lf 82471291142166) (lf 3227941) (lf 3227941))) (node (node (lf 120958896832669) (lf 8855148807692109463576) (lf 120958896832669) (lf 120958896832669)) (node (lf 680003) (lf 8043618184630142189620) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 9224317867551502254088) (lf 1941613) (lf 1941613)) (node (lf 3473761) (lf 901146) (lf 3473761) (lf 3473761)))) (node (node (node (lf 40133852274697) (lf 963853888912646168) (lf 115456103563302) (lf 40133852274697)) (node (lf 130304812884133) (lf 9371729701549977747484) (lf 130304812884133) (lf 130304812884133)) (node (lf 7583965263) (lf 1157554856002420748) (lf 7583965263) (lf 7583965263)) (node (lf 13946306041455445884986) (lf 90169483231246) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 43433863553039) (lf 918836583665786938) (lf 1126007667170394180) (lf 43433863553039)) (node (lf 846777897163571364) (lf 7379517371482252951582) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430134423) (lf 311329) (lf 14430134423) (lf 14430134423)) (node (lf 3547567) (lf 134148203429908) (lf 3547567) (lf 3547567))) (node (node (lf 118209782161559) (lf 9371702673355143708688) (lf 118209782161559) (lf 118209782161559)) (node (lf 12684992669) (lf 9372080988917983051816) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 76974940848136) (lf 6376054815) (lf 6376054815)) (node (lf 3195187) (lf 1125982378402299926) (lf 3195187) (lf 3195187))) (node (node (lf 86441664369572614550765582) (lf 7379517368183718068248) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 13893181575) (lf 8043699252721969889338) (lf 13893181575) (lf 13893181575)) (node (lf 138554573168844) (lf 801717702841499660) (lf 138554573168844) (lf 138554573168844)) (node (lf 3211631) (lf 115455700910106) (lf 3211631) (lf 3211631)))) (node (node (node (lf 92919001391241) (lf 783713201077731358) (lf 134152364916786) (lf 92919001391241)) (node (lf 12752117902) (lf 7600959364060951412764) (lf 12752117902) (lf 12752117902)) (node (lf 16174948497) (lf 88520216395790) (lf 16174948497) (lf 16174948497)) (node (lf 114852675792889672121417788) (lf 115458251046926) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7600842271574581174410) (lf 1144026463994478659) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 855785096552530070) (lf 7822320294045380313118) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14564384921) (lf 13153894433) (lf 14564384921) (lf 14564384921)) (node (lf 3522833) (lf 6979633172) (lf 3522833) (lf 3522833))) (node (node (lf 84628054252200188107210760) (lf 8855337954478412857360) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325087) (lf 6863008546213539004462) (lf 12819325087) (lf 12819325087)) (node (lf 778329) (lf 7748308125674411048968) (lf 778329) (lf 778329)) (node (lf 3178821) (lf 7748515298953851863062) (lf 3178821) (lf 3178821))) (node (node (lf 1319057) (lf 9371864807339775852568) (lf 1319057) (lf 1319057)) (node (lf 14564270277) (lf 9298239987019668127816) (lf 14564270277) (lf 14564270277)) (node (lf 13503584177088541573166) (lf 9395552268) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3277175) (lf 97867541135396) (lf 3277175) (lf 3277175)))) (node (node (node (lf 1155211) (lf 1080956277062393896) (lf 15838576744) (lf 1155211)) (node (lf 16174686381) (lf 9298122869240100470812) (lf 16174686381) (lf 16174686381)) (node (lf 64327135158341) (lf 738678859641421846) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827243663423) (lf 882783599672721422) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 6493974569610265067656) (lf 1144034160575987779) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416622745) (lf 8855211866882985787432) (lf 12416622745) (lf 12416622745)) (node (lf 14967070931) (lf 17248977012) (lf 14967070931) (lf 14967070931)) (node (lf 3473689) (lf 97863917256724) (lf 3473689) (lf 3473689))) (node (node (lf 50031738707979) (lf 6862891440528599253016) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564857) (lf 9150512897748741242926) (lf 1564857) (lf 1564857)) (node (lf 1712289) (lf 115457848393736) (lf 1712289) (lf 1712289)) (node (lf 3227987) (lf 90167335747610) (lf 3227987) (lf 3227987))) (node (node (lf 30239724216359) (lf 6641539521041959993372) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162629) (lf 9372026973210245202010) (lf 59928820162629) (lf 59928820162629)) (node (lf 1675407238955171892) (lf 945832894541742092) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3473789) (lf 882795693897973796) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 11074117765) (lf 1080943082922860560) (lf 16778215462) (lf 11074117765)) (node (lf 101166882300040) (lf 9297915703657241051164) (lf 101166882300040) (lf 101166882300040)) (node (lf 1504262754990161999) (lf 1157559253780561928) (lf 1504262754990161999) (lf 1504262754990161999)) (node (lf 113643749955258445950812216) (lf 675618016410648590) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 112711552835717) (lf 1135002771931029550) (lf 1125997771565629490) (lf 112711552835717)) (node (lf 64324987412501) (lf 6715398556030482104350) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364932) (lf 10805379098) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3227907) (lf 10066509844) (lf 3227907) (lf 3227907))) (node (node (lf 47830836387863) (lf 7822122127965194256400) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094074909) (lf 9150485872852442087464) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 137449758998632) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 6567779563046216957974) (lf 3162407) (lf 3162407))) (node (node (lf 17044242358287) (lf 6715371531134182948888) (lf 17044242358287) (lf 17044242358287)) (node (lf 1459212463588810818) (lf 9371783759039157452854) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 68727060930637) (lf 6051171644292049518604) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162467) (lf 882803388063301658) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1188989885655154697) (lf 1116976278524944408) (lf 129750291808294) (lf 1188989885655154697)) (node (lf 1062952877965025444) (lf 7822239228152575868956) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7583965257) (lf 725162012908371982) (lf 7583965257) (lf 7583965257)) (node (lf 140204578660539) (lf 8707601871202370748430) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 9961593105863934074890) (lf 1080966172667043898) (lf 1126015363751673938) (lf 9961593105863934074890)) (node (lf 1098981675319574692) (lf 9297978755151535980574) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5973401685) (lf 141299189956646) (lf 5973401685) (lf 5973401685)) (node (lf 3293449) (lf 801730896981164052) (lf 3293449) (lf 3293449))) (node (node (lf 118209782210711) (lf 7822203192758487072784) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341815) (lf 8043618180232095678508) (lf 4228341815) (lf 4228341815)) (node (lf 14967070935) (lf 639585920856735752) (lf 14967070935) (lf 14967070935)) (node (lf 3391797) (lf 10067181590) (lf 3391797) (lf 3391797))) (node (node (lf 999887088878010510) (lf 8855256894083166552088) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 14430101639) (lf 9298140900131284402234) (lf 14430101639) (lf 14430101639)) (node (lf 1135039063399170220) (lf 7231799293808627335180) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3441009) (lf 1126029657402867738) (lf 3441009) (lf 3441009)))) (node (node (node (lf 6198790635083801870468) (lf 963857187447529502) (lf 13154189380) (lf 6198790635083801870468)) (node (lf 3288719377) (lf 9298059818845317169180) (lf 3288719377) (lf 3288719377)) (node (lf 1522266157712302146) (lf 10804838420) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 139105067245757) (lf 134149948997646) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 9346855575561) (lf 1080977167783411779) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655861) (lf 9371864810638310735902) (lf 3825655861) (lf 3825655861)) (node (lf 16711885001) (lf 14094180434) (lf 16711885001) (lf 16711885001)) (node (lf 3277077) (lf 137447141064724) (lf 3277077) (lf 3277077))) (node (node (lf 972878685320454294) (lf 7822347307946563190800) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 17114325175) (lf 8043618181331607306286) (lf 17114325175) (lf 17114325175)) (node (lf 1827033) (lf 9127018504) (lf 1827033) (lf 1827033)) (node (lf 3293509) (lf 882787998256103446) (lf 3293509) (lf 3293509))) (node (node (lf 1351717) (lf 7896161310237346398232) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 9372081008709192351820) (lf 119310502109321) (lf 119310502109321)) (node (lf 111225898279995991998988336) (lf 107761535320076) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3424633) (lf 129753378816036) (lf 3424633) (lf 3424633)))) (node (node (node (lf 24740957921293) (lf 783720897659125804) (lf 15838593132) (lf 24740957921293)) (node (lf 1466419) (lf 9298140883638609985564) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 17248206870) (lf 51132995510293) (lf 51132995510293)) (node (lf 140754603163870) (lf 8707809036785230168078) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 7674638256168252833928) (lf 1144046255204073539) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622809) (lf 7895990182247599030312) (lf 16711622809) (lf 16711622809)) (node (lf 1126021967399051474) (lf 16778215457) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3244315) (lf 115455700910100) (lf 3244315) (lf 3244315))) (node (node (lf 10404369013426501148682) (lf 8043483061248158040088) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1548473) (lf 8855401021365870575662) (lf 1548473) (lf 1548473)) (node (lf 194620672196642) (lf 134149546344456) (lf 194620672196642) (lf 194620672196642)) (node (lf 3391829) (lf 97859890626586) (lf 3391829) (lf 3391829))) (node (node (lf 1324087980348203042) (lf 7526983236581629083676) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 12249124504285802504260) (lf 10805583898) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 139104664330421) (lf 9224317869750525509644) (lf 139104664330421) (lf 139104664330421)) (node (lf 3383707) (lf 945846088681275428) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 141841429446666) (lf 756683906732064784) (lf 90167873224740) (lf 141841429446666)) (node (lf 57727112224777) (lf 8855148809891132719132) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432077) (lf 88519813005320) (lf 14027432077) (lf 14027432077)) (node (lf 1135043461982617780) (lf 945833992576466958) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 9887797112474236461066) (lf 810743594935025710) (lf 966766) (lf 9887797112474236461066)) (node (lf 102816619602099) (lf 9372080982320913285148) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311307530437) (lf 141297311465494) (lf 119311307530437) (lf 119311307530437)) (node (lf 1056893) (lf 78073245270030) (lf 1056893) (lf 1056893))) (node (node (lf 29139004497941) (lf 5829855753602429288464) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001528610995) (lf 7822239234749645635624) (lf 138001528610995) (lf 138001528610995)) (node (lf 6241869853) (lf 945863679390810145) (lf 6241869853) (lf 6241869853)) (node (lf 3490077) (lf 82465922433046) (lf 3490077) (lf 3490077))) (node (node (lf 33537051025421) (lf 6420178589958019465240) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515681) (lf 9298239972726016966702) (lf 1515681) (lf 1515681)) (node (lf 1621361844068098120) (lf 7748515291257270468616) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3473751) (lf 7919157274) (lf 3473751) (lf 3473751)))) (node (node (node (lf 10134560903) (lf 702645107102547992) (lf 97863917256742) (lf 10134560903)) (node (lf 11068316686594672459788) (lf 9297933718055750565916) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1827023) (lf 88520081588236) (lf 1827023) (lf 1827023)) (node (lf 1153058410180837560) (lf 78067875921934) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 7527046286980976582794) (lf 1116991671687872547) (lf 945863681806843972) (lf 7527046286980976582794)) (node (lf 101716973740197) (lf 8043564129339985739806) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151126) (lf 141304022384666) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 1125982378402168852) (lf 3318163) (lf 3318163))) (node (node (lf 1252047979033067543) (lf 6862900443329807499280) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685107381) (lf 7896161319033439420456) (lf 12685107381) (lf 12685107381)) (node (lf 16980353181) (lf 10805493870) (lf 16980353181) (lf 16980353181)) (node (lf 3326247) (lf 10066640918) (lf 3326247) (lf 3326247))) (node (node (lf 52231030431771) (lf 7600842268271616311320) (lf 52231030431771) (lf 52231030431771)) (node (lf 117111747289221) (lf 9371900852629469298742) (lf 117111747289221) (lf 117111747289221)) (node (lf 13429788193594314407980) (lf 639588120282644492) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3342691) (lf 1125997771565187098) (lf 3342691) (lf 3342691)))) (node (node (node (lf 110510650499207) (lf 711654507528044572) (lf 1126034055449444390) (lf 110510650499207)) (node (lf 1433647) (lf 7527109337371195686940) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 9529729038) (lf 16174948559) (lf 16174948559)) (node (lf 139654822838458) (lf 945833992576614414) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 96217938927759) (lf 1080973869248479299) (lf 1098993765584846930) (lf 96217938927759)) (node (lf 65424633258007) (lf 7822257243650597011486) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973385241) (lf 141303082745894) (lf 5973385241) (lf 5973385241)) (node (lf 3326221) (lf 1098968476816801812) (lf 3326221) (lf 3326221))) (node (node (lf 7896026205551489900678) (lf 9371765723749927010320) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228309023) (lf 7896161321232462676012) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 9126969352) (lf 17114587351) (lf 17114587351)) (node (lf 3375425) (lf 137449020801046) (lf 3375425) (lf 3375425))) (node (node (lf 270367) (lf 8043618169236979400728) (lf 270367) (lf 270367)) (node (lf 57730333745221) (lf 7822347338732888768584) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826572574767) (lf 801717702841548812) (lf 69826572574767) (lf 69826572574767)) (node (lf 3178869) (lf 801730896981180452) (lf 3178869) (lf 3178869)))) (node (node (node (lf 7379454317793767399556) (lf 1116979577060089886) (lf 137452107808836) (lf 7379454317793767399556)) (node (lf 7583703057) (lf 8043708243428550230044) (lf 7583703057) (lf 7583703057)) (node (lf 120410953375891) (lf 2105364) (lf 120410953375891) (lf 120410953375891)) (node (lf 9445872513900345131228) (lf 8707664921597154050062) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 82209907356971112272592904) (lf 1117009263874179107) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8120639529) (lf 8855401012569777553438) (lf 8120639529) (lf 8120639529)) (node (lf 67626206978075) (lf 15838576673) (lf 67626206978075) (lf 67626206978075)) (node (lf 3227927) (lf 15838576660) (lf 3227927) (lf 3227927))) (node (node (lf 50029859676187) (lf 9372026932528314974224) (lf 50029859676187) (lf 50029859676187)) (node (lf 499769) (lf 7822320302841473335342) (lf 499769) (lf 499769)) (node (lf 1810641) (lf 7748371176069194350600) (lf 1810641) (lf 1810641)) (node (lf 3391821) (lf 82471291781142) (lf 3391821) (lf 3391821))) (node (node (lf 99517413531813) (lf 9298122867041077215256) (lf 99517413531813) (lf 99517413531813)) (node (lf 14698537099) (lf 8855401042256591503444) (lf 14698537099) (lf 14698537099)) (node (lf 140753663295664) (lf 134149814779916) (lf 140753663295664) (lf 140753663295664)) (node (lf 3219847) (lf 7231925407792333471780) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 837748700024881168) (lf 13153894438) (lf 1138823)) (node (lf 89464347826477860678565896) (lf 6715371533333206204444) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15906611405) (lf 738678858701897736) (lf 15906611405) (lf 15906611405)) (node (lf 69826975031351) (lf 78073244581902) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 95118293049483) (lf 918829986596020270) (lf 882803390882021426) (lf 95118293049483)) (node (lf 100067639189650) (lf 7600815249972386922526) (lf 100067639189650) (lf 100067639189650)) (node (lf 134704470319301) (lf 270362) (lf 134704470319301) (lf 134704470319301)) (node (lf 2105597) (lf 1062927585304739854) (lf 2105597) (lf 2105597))) (node (node (lf 1243022086335823893) (lf 7822104113566684741648) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 137451705696443) (lf 7379535391378320605224) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369933) (lf 141301337997394) (lf 8389369933) (lf 8389369933)) (node (lf 3522847) (lf 945838390623027222) (lf 3522847) (lf 3522847))) (node (node (lf 85837127663781805736230924) (lf 7600770210677578252312) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105505) (lf 9372080992216517935150) (lf 2105505) (lf 2105505)) (node (lf 7449976939) (lf 945830695921139720) (lf 7449976939) (lf 7449976939)) (node (lf 3375457) (lf 14093533210) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1237127) (lf 837753098071392280) (lf 107760058925094) (lf 1237127)) (node (lf 130304007577765) (lf 7895990175650529263644) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 17248124940) (lf 1712209) (lf 1712209)) (node (lf 69827377979451) (lf 78072305106958) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 17043571204107) (lf 981884780365135907) (lf 1098986069003452484) (lf 17043571204107)) (node (lf 134702322573477) (lf 7896017198347805163550) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564384919) (lf 17248321572) (lf 14564384919) (lf 14564384919)) (node (lf 3449251) (lf 115454224056340) (lf 3449251) (lf 3449251))) (node (node (lf 118207768879251) (lf 6420223621556246741008) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685058221) (lf 9150566937645734903848) (lf 12685058221) (lf 12685058221)) (node (lf 6376087583) (lf 141304022384758) (lf 6376087583) (lf 6376087583)) (node (lf 3391789) (lf 1062931982679588886) (lf 3391789) (lf 3391789))) (node (node (lf 86440483642843358226989070) (lf 7379508360984463310872) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 116561924366468) (lf 9372026953419035902006) (lf 116561924366468) (lf 116561924366468)) (node (lf 139104396091565) (lf 738667307118788620) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342697) (lf 1098986069003108378) (lf 3342697) (lf 3342697)))) (node (node (node (lf 92919001325701) (lf 900805692213190684) (lf 11946229810) (lf 92919001325701)) (node (lf 11812593806) (lf 9150422815860589019164) (lf 11812593806) (lf 11812593806)) (node (lf 14027432081) (lf 882794047180668942) (lf 14027432081) (lf 14027432081)) (node (lf 68727329366077) (lf 1125977980355788814) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6420178585566483398790) (lf 1080976068271767619) (lf 1126015363751788626) (lf 6420178585566483398790)) (node (lf 105015642841239) (lf 9297996769550045495326) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384981) (lf 11945787425) (lf 14564384981) (lf 14564384981)) (node (lf 3440913) (lf 97859890626580) (lf 3440913) (lf 3440913))) (node (node (lf 31337759301653) (lf 7822320286348798918672) (lf 31337759301653) (lf 31337759301653)) (node (lf 8523341855) (lf 9150666019036560490540) (lf 8523341855) (lf 8523341855)) (node (lf 17114587295) (lf 74774709698568) (lf 17114587295) (lf 17114587295)) (node (lf 3506497) (lf 9002812831175090257942) (lf 3506497) (lf 3506497))) (node (node (lf 1319071) (lf 8855337958876459368472) (lf 1319071) (lf 1319071)) (node (lf 12101532535098593320968) (lf 9298113886230101524552) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 61030076637231) (lf 6567779557548658819084) (lf 61030076637231) (lf 61030076637231)) (node (lf 3342709) (lf 1098968476816818212) (lf 3342709) (lf 3342709)))) (node (node (node (lf 1812062219) (lf 837761894164414504) (lf 134154512400466) (lf 1812062219)) (node (lf 16174686383) (lf 8855392004271011168284) (lf 16174686383) (lf 16174686383)) (node (lf 119860996235410) (lf 10805428244) (lf 119860996235410) (lf 119860996235410)) (node (lf 9445872510601273245884) (lf 9224173755661961019406) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 79724190736521) (lf 1144031961552699459) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639129) (lf 9298140884738121613342) (lf 12416639129) (lf 12416639129)) (node (lf 14832853203) (lf 1319022) (lf 14832853203) (lf 14832853203)) (node (lf 3375385) (lf 16778215444) (lf 3375385) (lf 3375385))) (node (node (lf 32437673615371) (lf 6420169582758764707864) (lf 32437673615371) (lf 32437673615371)) (node (lf 1056817) (lf 7822347324439237607470) (lf 1056817) (lf 1056817)) (node (lf 2105561) (lf 945830694041731080) (lf 2105561) (lf 2105561)) (node (lf 3490127) (lf 90162503909402) (lf 3490127) (lf 3490127))) (node (node (lf 94569275629700) (lf 6198817663272125448220) (lf 94569275629700) (lf 94569275629700)) (node (lf 14631403658) (lf 9372026969911710318676) (lf 14631403658) (lf 14631403658)) (node (lf 68727597867061) (lf 9002812825677532119052) (lf 68727597867061) (lf 68727597867061)) (node (lf 3391869) (lf 801730901007810596) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 9463472261) (lf 954842291477438480) (lf 901158) (lf 9463472261)) (node (lf 101166882300068) (lf 7822176177757792567324) (lf 101166882300068) (lf 101166882300068)) (node (lf 8707854109071898083468) (lf 945844441561317384) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2039929) (lf 6567716508253387145230) (lf 2039929) (lf 2039929))) (node (node (lf 95118293082253) (lf 981880382318731310) (lf 945853785665323058) (lf 95118293082253)) (node (lf 33538661834773) (lf 6862963501421172195358) (lf 33538661834773) (lf 33538661834773)) (node (lf 990910679573217476) (lf 97867339808794) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3187075) (lf 82465117093908) (lf 3187075) (lf 3187075))) (node (node (lf 1243039680132513813) (lf 6198808649475800924176) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4094124061) (lf 7822320299542938452008) (lf 4094124061) (lf 4094124061)) (node (lf 14832853197) (lf 141303619682408) (lf 14832853197) (lf 14832853197)) (node (lf 3260709) (lf 1125982378402201622) (lf 3260709) (lf 3260709))) (node (node (lf 990895282853224588) (lf 9297870665461944008728) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1613893) (lf 9371864822732938641460) (lf 1613893) (lf 1613893)) (node (lf 68726792478797) (lf 74774173515784) (lf 68726792478797) (lf 68726792478797)) (node (lf 3490145) (lf 16375513114) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40134926016521) (lf 981868287690563608) (lf 1098993765584617510) (lf 40134926016521)) (node (lf 130303739076749) (lf 9371756723147742019612) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465169) (lf 88520082178060) (lf 5436465169) (lf 5436465169)) (node (lf 13946297033705294348346) (lf 7231862345302922264590) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 25840603750411) (lf 927843783054745658) (lf 115456103743570) (lf 25840603750411)) (node (lf 9002857885867424759972) (lf 7600878300367170224158) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038103) (lf 1318950) (lf 14967038103) (lf 14967038103)) (node (lf 3178761) (lf 7919058964) (lf 3178761) (lf 3178761))) (node (node (lf 100615985488019) (lf 9371720687753653223440) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091053) (lf 9150368781461153497132) (lf 16980091053) (lf 16980091053)) (node (lf 8523604047) (lf 630578721601978376) (lf 8523604047) (lf 8523604047)) (node (lf 3277107) (lf 97866601611286) (lf 3277107) (lf 3277107))) (node (node (lf 105014031999119) (lf 7600878297068635340824) (lf 105014031999119) (lf 105014031999119)) (node (lf 1761481) (lf 8043735281518988918842) (lf 1761481) (lf 1761481)) (node (lf 138554573168812) (lf 1098955282677137420) (lf 138554573168812) (lf 138554573168812)) (node (lf 3244399) (lf 115456103563290) (lf 3244399) (lf 3244399)))) (node (node (node (lf 110511187435657) (lf 819741997224189982) (lf 11946344498) (lf 110511187435657)) (node (lf 1450033) (lf 7822320292945868685340) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1098966829294845966) (lf 1728595) (lf 1728595)) (node (lf 114852675792886373586534460) (lf 9530310670) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7600842271574581174406) (lf 954876376337989699) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 101167352135830) (lf 8043681222930297585694) (lf 101167352135830) (lf 101167352135830)) (node (lf 14564368585) (lf 13154656324) (lf 14564368585) (lf 14564368585)) (node (lf 3178773) (lf 7382286356) (lf 3178773) (lf 3178773))) (node (node (lf 84628054252200188107194376) (lf 9150485859658302554128) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325179) (lf 7896026214343152943150) (lf 17114325179) (lf 17114325179)) (node (lf 761937) (lf 675614717875765256) (lf 761937) (lf 761937)) (node (lf 3195205) (lf 882787997316579350) (lf 3195205) (lf 3195205))) (node (node (lf 303139) (lf 7822347312344609701912) (lf 303139) (lf 303139)) (node (lf 13490495625) (lf 9372026963314640552008) (lf 13490495625) (lf 13490495625)) (node (lf 13503521126143666798638) (lf 801717702841647116) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3309943) (lf 107763145932836) (lf 3309943) (lf 3309943)))) (node (node (node (lf 1171595) (lf 1116985074618007587) (lf 901224) (lf 1171595)) (node (lf 11879653521) (lf 9371909845535072895004) (lf 11879653521) (lf 11879653521)) (node (lf 46734814781461) (lf 141297310810134) (lf 46734814781461) (lf 46734814781461)) (node (lf 115457138711704186634616894) (lf 882783600209592334) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7674566190327676371080) (lf 1117024657037197379) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622837) (lf 6715398561528040243240) (lf 16711622837) (lf 16711622837)) (node (lf 138003676356819) (lf 966689) (lf 138003676356819) (lf 138003676356819)) (node (lf 3490073) (lf 97864454127636) (lf 3490073) (lf 3490073))) (node (node (lf 10404224882845128286218) (lf 7379400274593406222360) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564849) (lf 9371873826633658515502) (lf 1564849) (lf 1564849)) (node (lf 9445732885817342951584) (lf 9127657480) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3277139) (lf 1098968476816801818) (lf 3277139) (lf 3277139))) (node (node (lf 10846928735012546469922) (lf 6715326497336932417564) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 44535388872717) (lf 9372063014101892137072) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104933028053) (lf 8707809035685718540300) (lf 139104933028053) (lf 139104933028053)) (node (lf 3506557) (lf 882795694300626980) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 13221601413) (lf 1116971880478433296) (lf 882803388063301670) (lf 13221601413)) (node (lf 828759099802157192) (lf 9371702679952213475356) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1504262754990153742) (lf 1157503178955145228) (lf 1504262754990153742) (lf 1504262754990153742)) (node (lf 113643749955258445145505848) (lf 8707538820807587446798) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 112711552966797) (lf 1144009971319988270) (lf 1125997771565678642) (lf 112711552966797)) (node (lf 31339638464533) (lf 6862972508620426952734) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269854716100) (lf 17247830042) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3252619) (lf 882787994900283412) (lf 3252619) (lf 3252619))) (node (node (lf 47832447000599) (lf 7895909104260166680592) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107765) (lf 9298059825442386935848) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 141304022384744) (lf 16980353237) (lf 16980353237)) (node (lf 3211559) (lf 7231862349700968775702) (lf 3211559) (lf 3211559))) (node (node (lf 34636696870935) (lf 7379454317788934766616) (lf 34636696870935) (lf 34636696870935)) (node (lf 1459212463857246274) (lf 9371846809433940754486) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 68727060930605) (lf 639588115450806284) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195235) (lf 945853783786012698) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1188989886728896521) (lf 1116976278525206552) (lf 1126029657402867750) (lf 1188989886728896521)) (node (lf 1062946280693858444) (lf 7896026204447548293148) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436416017) (lf 88520215707662) (lf 5436416017) (lf 5436416017)) (node (lf 139654890217690) (lf 738668411596603406) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 9961593105864873607183) (lf 1116994970222805027) (lf 1062964968163213394) (lf 9961593105864873607183)) (node (lf 1098981675520925860) (lf 9371765731446508404766) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401673) (lf 107762944606246) (lf 5973401673) (lf 5973401673)) (node (lf 3326217) (lf 882795691481792532) (lf 3326217) (lf 3326217))) (node (node (lf 6715326495144419672198) (lf 7895990169053459496976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228341807) (lf 9371783753541599313964) (lf 4228341807) (lf 4228341807)) (node (lf 14967070927) (lf 639585921796259848) (lf 14967070927) (lf 14967070927)) (node (lf 3424565) (lf 129752439291926) (lf 3424565) (lf 3424565))) (node (node (lf 999903581619609750) (lf 9150404799263056248856) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1695879) (lf 9371927876426256826426) (lf 1695879) (lf 1695879)) (node (lf 69826572574827) (lf 7748308127873434304524) (lf 69826572574827) (lf 69826572574827)) (node (lf 3457393) (lf 134148204118042) (lf 3457393) (lf 3457393)))) (node (node (node (lf 7379382255801213173892) (lf 963857187447791646) (lf 129755526299716) (lf 7379382255801213173892)) (node (lf 3288702993) (lf 9371846795140289593372) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157846519874) (lf 17247289364) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 139105067180253) (lf 9530425358) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 26939175854093) (lf 1117005965339246659) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825655833) (lf 7822347315643144585246) (lf 3825655833) (lf 3825655833)) (node (lf 14564270233) (lf 17248698450) (lf 14564270233) (lf 14564270233)) (node (lf 3293461) (lf 11945787412) (lf 3293461) (lf 3293461))) (node (node (lf 7969822190145161576584) (lf 8855391997673941401616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819226783) (lf 8855274920576303972398) (lf 12819226783) (lf 12819226783)) (node (lf 1827025) (lf 74773770223624) (lf 1827025) (lf 1827025)) (node (lf 3342661) (lf 9224254824853300346902) (lf 3342661) (lf 3342661))) (node (node (lf 29140078370853) (lf 8855392002071987912728) (lf 29140078370853) (lf 29140078370853)) (node (lf 972891882211803272) (lf 8855392031758801862734) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 111225898279995991730552880) (lf 115458116829196) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3449251) (lf 11006754852) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42333143965709) (lf 918828887084392492) (lf 134156257230956) (lf 42333143965709)) (node (lf 32439284441139) (lf 9371927859933582409756) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 1157522970835828758) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153061709118423230) (lf 945833994456023054) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 12013723795) (lf 1135043453861691427) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 8855220874082240544808) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 16778535034) (lf 1810525) (lf 1810525)) (node (lf 3277083) (lf 115456103563284) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 9150287705672744402968) (lf 1286173) (lf 1286173)) (node (lf 1548465) (lf 9150548926545760272430) (lf 1548465) (lf 1548465)) (node (lf 66528037642313) (lf 9127772168) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424597) (lf 6979633178) (lf 3424597) (lf 3424597))) (node (node (lf 1384489) (lf 7600770212876601507868) (lf 1384489) (lf 1384489)) (node (lf 12249124504285802504204) (lf 725156514947497992) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 138555110105300) (lf 76973733691404) (lf 138555110105300) (lf 138555110105300)) (node (lf 3506559) (lf 945846089083928612) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 1106053) (lf 774698305241579536) (lf 1125990074984284196) (lf 1106053)) (node (lf 57727649128457) (lf 9150296715071022415900) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832738501) (lf 141296371138568) (lf 14832738501) (lf 14832738501)) (node (lf 69827109511255) (lf 78072305057806) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9887797121270329483274) (lf 819750794189783086) (lf 16778215534) (lf 9887797121270329483274)) (node (lf 100617462112403) (lf 6420223629252828135454) (lf 100617462112403) (lf 100617462112403)) (node (lf 134704738771155) (lf 90170758299674) (lf 134704738771155) (lf 134704738771155)) (node (lf 1056889) (lf 1125977980356329486) (lf 1056889) (lf 1056889))) (node (node (lf 46731190542357) (lf 6420151563962208682000) (lf 46731190542357) (lf 46731190542357)) (node (lf 104466222637234) (lf 7896026211044618059816) (lf 104466222637234) (lf 104466222637234)) (node (lf 6241820749) (lf 945863682545041476) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 10066542614) (lf 3359007) (lf 3359007))) (node (node (lf 51129237069837) (lf 6641539518842936737816) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105529) (lf 9372026949020989390894) (lf 2105529) (lf 2105529)) (node (lf 1621361844068098088) (lf 882780300735184904) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3539287) (lf 137447141064730) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1122439) (lf 756688302966595608) (lf 945863679390810150) (lf 1122439)) (node (lf 11068532865974057410572) (lf 9371720694350722990108) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1695887) (lf 141296639721484) (lf 1695887) (lf 1695887)) (node (lf 140754200232120) (lf 9529671694) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 7527046286980775231620) (lf 837769590745808950) (lf 107759522349124) (lf 7527046286980775231620)) (node (lf 134702591025331) (lf 9371729702649489375262) (lf 134702591025331) (lf 134702591025331)) (node (lf 12618104422856315822102) (lf 90170758316068) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3326211) (lf 2550349844) (lf 3326211) (lf 3326211))) (node (node (lf 1252047979033116695) (lf 7379409277394614468624) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685107373) (lf 9371900844932887904296) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 17247944814) (lf 1826911) (lf 1826911)) (node (lf 3424553) (lf 801723200399786006) (lf 3424553) (lf 3424553))) (node (node (lf 34636696838159) (lf 7895990173451506008088) (lf 34636696838159) (lf 34636696838159)) (node (lf 116561924391109) (lf 8855401025763917086774) (lf 116561924391109) (lf 116561924391109)) (node (lf 13429734148749316948012) (lf 639588120819515404) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3178857) (lf 945863679390810138) (lf 3178857) (lf 3178857)))) (node (node (node (lf 110512261111943) (lf 783712101566103580) (lf 137447141720102) (lf 110512261111943)) (node (lf 61026049777679) (lf 7822257242551085383708) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448465) (lf 10805690382) (lf 14027448465) (lf 14027448465)) (node (lf 2072701) (lf 78072305205262) (lf 2072701) (lf 2072701))) (node (node (lf 113811198713999) (lf 1117002666804314147) (lf 115456640663634) (lf 113811198713999)) (node (lf 65424633159703) (lf 8043618172535514284062) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901705) (lf 10805428262) (lf 8120901705) (lf 8120901705)) (node (lf 3211535) (lf 90167872618516) (lf 3211535) (lf 3211535))) (node (node (lf 7896026205551422750854) (lf 8043618164838932889616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523341879) (lf 9298122878036193493036) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 801715503818244104) (lf 14967038111) (lf 14967038111)) (node (lf 3408193) (lf 801723204023762966) (lf 3408193) (lf 3408193))) (node (node (lf 270365) (lf 7600959361861928157208) (lf 270365) (lf 270365)) (node (lf 57729259970569) (lf 8855365006862502707272) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856700463) (lf 76972793479180) (lf 62129856700463) (lf 62129856700463)) (node (lf 3195253) (lf 882795691481808932) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1138699) (lf 1144001175226703902) (lf 14093713490) (lf 1138699)) (node (lf 11879702701) (lf 8855364982673246896156) (lf 11879702701) (lf 11879702701)) (node (lf 119861130461395) (lf 107762944606228) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445872513900345131196) (lf 801718806379905038) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 82209907429036952849072140) (lf 1144030862041055299) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639513) (lf 9371909846634584522782) (lf 8120639513) (lf 8120639513)) (node (lf 67626341195803) (lf 15839010924) (lf 67626341195803) (lf 67626341195803)) (node (lf 3277079) (lf 901140) (lf 3277079) (lf 3277079))) (node (node (lf 32437539397643) (lf 9372080975723843518480) (lf 32437539397643) (lf 32437539397643)) (node (lf 499761) (lf 7896107279136445759534) (lf 499761) (lf 499761)) (node (lf 2105565) (lf 9002749773083725561864) (lf 2105565) (lf 2105565)) (node (lf 3457357) (lf 1125982378402840598) (lf 3457357) (lf 3457357))) (node (node (lf 99517413499013) (lf 9371909843336049639448) (lf 99517413499013) (lf 99517413499013)) (node (lf 14631420108) (lf 9298122900026426048596) (lf 14631420108) (lf 14631420108)) (node (lf 1153054011597390000) (lf 9396207628) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3244411) (lf 7748434241857140441124) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 1204359) (lf 900799095143686160) (lf 14093533222) (lf 1204359)) (node (lf 97318121808009) (lf 6862945485923151052828) (lf 97318121808009) (lf 97318121808009)) (node (lf 14832738445) (lf 9127075848) (lf 14832738445) (lf 14832738445)) (node (lf 1684415537923153974) (lf 1125977980355641358) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 112710479093899) (lf 927837185984978990) (lf 882803391418892338) (lf 112710479093899)) (node (lf 102266662445202) (lf 7895963155152276619294) (lf 102266662445202) (lf 102266662445202)) (node (lf 134704738771141) (lf 1318938) (lf 134704738771141) (lf 134704738771141)) (node (lf 2105593) (lf 9224434964440348983310) (lf 2105593) (lf 2105593))) (node (node (lf 1243039678521868309) (lf 7895891089861657165840) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 137451571470514) (lf 8043618178033072422952) (lf 137451571470514) (lf 137451571470514)) (node (lf 6241755165) (lf 141303082745960) (lf 6241755165) (lf 6241755165)) (node (lf 3178789) (lf 82470351618070) (lf 3178789) (lf 3178789))) (node (node (lf 103364831715468) (lf 7822131139562495524888) (lf 103364831715468) (lf 103364831715468)) (node (lf 9445588753034933305504) (lf 7896026217641687826484) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8255283307) (lf 9002956938666584981512) (lf 8255283307) (lf 8255283307)) (node (lf 3408225) (lf 851994) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 900803493189935128) (lf 115455700910118) (lf 1122313)) (node (lf 130304007577741) (lf 8043564128240474112028) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465229) (lf 88520082128908) (lf 5436465229) (lf 5436465229)) (node (lf 68727731871803) (lf 78073244631054) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 25840603766799) (lf 1116992771199516707) (lf 107760059269188) (lf 25840603766799)) (node (lf 134702591025317) (lf 8043591150937750011934) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967038163) (lf 882795697723179044) (lf 14967038163) (lf 14967038163)) (node (lf 3482023) (lf 6979534868) (lf 3482023) (lf 3482023))) (node (node (lf 100615985504407) (lf 7379454313390888255504) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685058205) (lf 9371927866530652176424) (lf 12685058205) (lf 12685058205)) (node (lf 6376054863) (lf 5239505895649074839560) (lf 6376054863) (lf 6376054863)) (node (lf 3506477) (lf 82470754369558) (lf 3506477) (lf 3506477))) (node (node (lf 86441664234464075638292494) (lf 7822230218754297856024) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 14430101705) (lf 9372062982216054931510) (lf 14430101705) (lf 14430101705)) (node (lf 132507057627309) (lf 76968364245004) (lf 132507057627309) (lf 132507057627309)) (node (lf 3178861) (lf 107760058925082) (lf 3178861) (lf 3178861)))) (node (node (node (lf 110511187370117) (lf 963856087935901724) (lf 129754318340146) (lf 110511187370117)) (node (lf 104465417232526) (lf 9297996768450533867548) (lf 104465417232526) (lf 104465417232526)) (node (lf 16174948553) (lf 945844441963970574) (lf 16174948553) (lf 16174948553)) (node (lf 114852675792889672658419804) (lf 97866064740366) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7600770206283894702214) (lf 1117004865827602467) (lf 137447141654632) (lf 7600770206283894702214)) (node (lf 855785096552530070) (lf 9371783745845017919518) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14564384969) (lf 11946696754) (lf 14564384969) (lf 14564384969)) (node (lf 3457297) (lf 107756703236116) (lf 3457297) (lf 3457297))) (node (node (lf 48929945346069) (lf 7896107262643771342864) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819325111) (lf 9372026947921477763116) (lf 12819325111) (lf 12819325111)) (node (lf 9371950412022486253726) (lf 82472499068936) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3522881) (lf 801723204963287062) (lf 3522881) (lf 3522881))) (node (node (lf 1319069) (lf 9298059816646293913624) (lf 1319069) (lf 1319069)) (node (lf 99135754527527676485861384) (lf 8855401035659521736776) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69826438094895) (lf 7748371178268217606156) (lf 69826438094895) (lf 69826438094895)) (node (lf 3211639) (lf 90167872634916) (lf 3211639) (lf 3211639)))) (node (node (node (lf 1197971795471335435) (lf 900812289283219496) (lf 14093828178) (lf 1197971795471335435)) (node (lf 11879686313) (lf 9371900838335818137628) (lf 11879686313) (lf 11879686313)) (node (lf 119861130453138) (lf 141303619682324) (lf 119861130453138) (lf 119861130453138)) (node (lf 2089087) (lf 7748515294555805351950) (lf 2089087) (lf 2089087))) (node (node (lf 97316511015049) (lf 1080983764853276739) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622839) (lf 9371927861033094037534) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139091) (lf 2105454) (lf 138003542139091) (lf 138003542139091)) (node (lf 3408153) (lf 882803388063301652) (lf 3408153) (lf 3408153))) (node (node (lf 50029859659787) (lf 6641530511643681980440) (lf 50029859659787) (lf 50029859659787)) (node (lf 96718788214909369626001440) (lf 7896134300734210031662) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777825) (lf 97865662087176) (lf 1777825) (lf 1777825)) (node (lf 3162451) (lf 11006148634) (lf 3162451) (lf 3162451))) (node (node (lf 98967322140804) (lf 6346391615862070296604) (lf 98967322140804) (lf 98967322140804)) (node (lf 14631420042) (lf 9298239994716249522262) (lf 14631420042) (lf 14631420042)) (node (lf 66528305913909) (lf 7748515293456293724172) (lf 66528305913909) (lf 66528305913909)) (node (lf 3416479) (lf 801730901544681508) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 11074084997) (lf 963849490866397200) (lf 16375513126) (lf 11074084997)) (node (lf 96768365985928) (lf 7895963154052764991516) (lf 96768365985928) (lf 96768365985928)) (node (lf 1695823) (lf 141296371826696) (lf 1695823) (lf 1695823)) (node (lf 66528440393833) (lf 7231799294908138962958) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 112710479126669) (lf 1080959575597277230) (lf 9002956961756329164850) (lf 112710479126669)) (node (lf 29140480991253) (lf 8043555122140730982430) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269854716114) (lf 107762944606234) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3195139) (lf 738672804676943892) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 6862891436130552741904) (lf 1237015) (lf 1237015)) (node (lf 8389107771) (lf 8043681228427855724584) (lf 8389107771) (lf 8389107771)) (node (lf 16980353243) (lf 10805493864) (lf 16980353243) (lf 16980353243)) (node (lf 3309861) (lf 738672804811276310) (lf 3309861) (lf 3309861))) (node (node (lf 990895282853224588) (lf 9371657641756916432920) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 46734412161093) (lf 9372026952319524274228) (lf 46734412161093) (lf 46734412161093)) (node (lf 68726792478765) (lf 1125974681821446152) (lf 68726792478765) (lf 68726792478765)) (node (lf 3514795) (lf 966682) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926082057) (lf 1080947480969109528) (lf 115456640434214) (lf 40134926082057)) (node (lf 130304812884109) (lf 6863008536317934354460) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436448841) (lf 1157559254048997388) (lf 5436448841) (lf 5436448841)) (node (lf 13946306040904549089338) (lf 7748371179367729233934) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 43433863667727) (lf 954865381221621818) (lf 1098993765584797778) (lf 43433863667727)) (node (lf 1098981675520925874) (lf 8855256897381701435422) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 999917878962176150) (lf 1056806) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3211529) (lf 90162503909396) (lf 3211529) (lf 3211529))) (node (node (lf 118208171532435) (lf 7379481334988652527632) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091037) (lf 9371729710346070769708) (lf 16980091037) (lf 16980091037)) (node (lf 6375989279) (lf 78074452492296) (lf 6375989279) (lf 6375989279)) (node (lf 3309875) (lf 107762206408726) (lf 3309875) (lf 3309875))) (node (node (lf 122606218043535) (lf 7822239225953552613400) (lf 122606218043535) (lf 122606218043535)) (node (lf 1646727) (lf 8855419042361449857082) (lf 1646727) (lf 1646727)) (node (lf 131957301805228) (lf 675616912469835788) (lf 131957301805228) (lf 131957301805228)) (node (lf 3285391) (lf 7919697946) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110512261177481) (lf 837756396606275614) (lf 137450899849266) (lf 110512261177481)) (node (lf 3288719405) (lf 7896107269240841109532) (lf 3288719405) (lf 3288719405)) (node (lf 50033618231379) (lf 10804740116) (lf 50033618231379) (lf 50033618231379)) (node (lf 139105067245805) (lf 129751902421006) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 7600842271574514024582) (lf 963883575726948419) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 104465954168982) (lf 8855337962174994251806) (lf 104465954168982) (lf 104465954168982)) (node (lf 16711885013) (lf 17248583748) (lf 16711885013) (lf 16711885013)) (node (lf 3195157) (lf 134148203528212) (lf 3195157) (lf 3195157))) (node (node (lf 119307280507017) (lf 9298059812248247402512) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292335) (lf 9150404811357684154414) (lf 12819292335) (lf 12819292335)) (node (lf 106390194915959185433296928) (lf 675614718815289352) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227973) (lf 882787997719232534) (lf 3227973) (lf 3227973))) (node (node (lf 319523) (lf 7896134288639582126104) (lf 319523) (lf 319523)) (node (lf 14027399305) (lf 9372026965513663807564) (lf 14027399305) (lf 14027399305)) (node (lf 13503584176538449985582) (lf 945832893064986636) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3342711) (lf 115459727441956) (lf 3342711) (lf 3342711)))) (node (node (node (lf 1155085) (lf 1116985074618228776) (lf 966760) (lf 1155085)) (node (lf 16174686377) (lf 8855419025868775440412) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158293) (lf 10066599958) (lf 64327135158293) (lf 64327135158293)) (node (lf 115457138711704186097745982) (lf 9224254820455253835790) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 7674638256168252850316) (lf 1135039055815114819) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416524441) (lf 7379481348182792060968) (lf 12416524441) (lf 12416524441)) (node (lf 16846151899) (lf 1056886) (lf 16846151899) (lf 16846151899)) (node (lf 3522841) (lf 1125997771565187092) (lf 3522841) (lf 3522841))) (node (node (lf 10404368998033204142090) (lf 7822122132363240767512) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1564833) (lf 7896161322331974303790) (lf 1564833) (lf 1564833)) (node (lf 876611) (lf 129751499767816) (lf 876611) (lf 876611)) (node (lf 3293523) (lf 90167872618522) (lf 3293523) (lf 3293523))) (node (node (lf 1324083581899038754) (lf 6862900449926877265948) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 59929625468997) (lf 9372081028500401651824) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104933028021) (lf 945832894944395276) (lf 139104933028021) (lf 139104933028021)) (node (lf 3539325) (lf 9002893903664964468772) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 13221798021) (lf 1116971880478695440) (lf 945853783786012710) (lf 13221798021)) (node (lf 1417261) (lf 6862963500321660567580) (lf 1417261) (lf 1417261)) (node (lf 1712335) (lf 1157507577001721868) (lf 1712335) (lf 1712335)) (node (lf 113643749955257345633878072) (lf 675618016813301774) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6346382602072256233604) (lf 900818886352863267) (lf 945863680867319876) (lf 6346382602072256233604)) (node (lf 64324987297813) (lf 7379481342685233922078) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 10805428250) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 82470351585300) (lf 3260675) (lf 3260675))) (node (node (lf 47832447049751) (lf 8043483056850111528976) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094009373) (lf 9371846801737359360040) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 141303082762348) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 738672809643114518) (lf 3227943) (lf 3227943))) (node (node (lf 52228882915351) (lf 7895963151853741735960) (lf 52228882915351) (lf 52228882915351)) (node (lf 117111747322053) (lf 9371864823832450269238) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129722466349) (lf 78074720927756) (lf 62129722466349) (lf 62129722466349)) (node (lf 3228003) (lf 97863514603546) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1188989886728962057) (lf 1134990677302861848) (lf 7919747110) (lf 1188989886728962057)) (node (lf 1062952877965025420) (lf 8043600157037493141532) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7583965201) (lf 141296773840910) (lf 7583965201) (lf 7583965201)) (node (lf 139654890217658) (lf 738668412133474318) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 9961593105864873598986) (lf 1116994970222878778) (lf 9003074072938827055186) (lf 9961593105864873598986)) (node (lf 1499191) (lf 7379535385880762466334) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 115459526115366) (lf 8120901719) (lf 8120901719)) (node (lf 3358987) (lf 945846087204503572) (lf 3358987) (lf 3358987))) (node (node (lf 7895918115861830975622) (lf 9371729694952907980816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228341791) (lf 8855337969871575646252) (lf 4228341791) (lf 4228341791)) (node (lf 17114587355) (lf 675614712372822024) (lf 17114587355) (lf 17114587355)) (node (lf 3522871) (lf 10067230742) (lf 3522871) (lf 3522871))) (node (node (lf 999903581619609742) (lf 9297978751853001097240) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1761415) (lf 9372026955618059157562) (lf 1761415) (lf 1761415)) (node (lf 62129856929871) (lf 675616916899020812) (lf 62129856929871) (lf 62129856929871)) (node (lf 3482023) (lf 137447141654554) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7379454313395251101828) (lf 981871586225709086) (lf 13154238532) (lf 7379454313395251101828)) (node (lf 7583703085) (lf 8043699236229295472668) (lf 7583703085) (lf 7583703085)) (node (lf 120410953392339) (lf 270356) (lf 120410953392339) (lf 120410953392339)) (node (lf 139105067180221) (lf 137448483930126) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 44531361898509) (lf 1135020364117164099) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639543) (lf 8043708244528061857822) (lf 8120639543) (lf 8120639543)) (node (lf 16711884953) (lf 852001) (lf 16711884953) (lf 16711884953)) (node (lf 3326229) (lf 13153894420) (lf 3326229) (lf 3326229))) (node (node (lf 972878685320454280) (lf 9371900831738748370960) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325167) (lf 9150422825756193669166) (lf 17114325167) (lf 17114325167)) (node (lf 2105567) (lf 90169080578056) (lf 2105567) (lf 2105567)) (node (lf 3424585) (lf 945838392099880982) (lf 3424585) (lf 3424585))) (node (node (lf 1315075283132653602) (lf 9298113859841822457880) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 14698537165) (lf 9298239990318203011150) (lf 14698537165) (lf 14698537165)) (node (lf 111225898279994892218925104) (lf 9396092940) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3473785) (lf 134151425392676) (lf 3473785) (lf 3473785)))) (node (node (node (lf 42334217707533) (lf 1080958476085649452) (lf 15838658668) (lf 42334217707533)) (node (lf 1378131176279400482) (lf 9298239962830412316700) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 102762089264516544363790356) (lf 882794047717539862) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140754602934462) (lf 9002956941965119864846) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 14161207443) (lf 1144050653250650179) (lf 14161207443) (lf 14161207443)) (node (lf 67623924949019) (lf 9150368779262130241576) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241869909) (lf 17249026170) (lf 6241869909) (lf 6241869909)) (node (lf 3375389) (lf 115456640434196) (lf 3375389) (lf 3375389))) (node (node (lf 15944730714125) (lf 9371648634557661675544) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548449) (lf 9371909855430677545006) (lf 1548449) (lf 1548449)) (node (lf 66528037642281) (lf 137448081276936) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539285) (lf 129749620146202) (lf 3539285) (lf 3539285))) (node (node (lf 22542605918217) (lf 7822131141761518780444) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114897932) (lf 1157502079175065608) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 138555110105268) (lf 78067070566414) (lf 138555110105268) (lf 138555110105268)) (node (lf 3539327) (lf 9002956954059747770404) (lf 3539327) (lf 3539327)))))))
set_option maxRecDepth 524288 in
private def p28407 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe341c391c10b3a166c59c8b9f2346470c8dc841500e601dc04c809d128a29040e582650a220c8c8d986cb0d561c040c5818d236a125425f84cb1756270423091bb2276056a8d1c68b0d1e2ebc2b6838d070e0b9c8df91a2a3871a2c3478baf174a1a345d885eb238617f460d51c38d161a3c5d78ba509861a345d885eb0d02187c3ef86af0e521f6c35686cd0d222eb48e0859b173e167459c804707160e048de91b30486076c68a820d0c0a079458551b380ee02644a281cb236547060238d0ea37f0b941738b0b00b227028dec26304ca2c2c02b8944a37715b41c6838702bd46e6023868b0d222eb43468bb1073e46de5cf859b1a1d46d6023868b0d1e2ebc3488bad0d1a2ec434085710ada159c1c68381093a064c2f48a410c3e46b40bf87db0b3a166c3568b39173e1b3420a8099128a09948d9c43f01d546c6132843f0bbd46be18e8654a35b0c8c288861f0caa1f648d5c7ef0fd9011e0238ce2a353342c4a280312347057c4e04d0b8ae20e341c5809901f51d6e38b82b58f161d6a023c68b0d1e2ebc3488bad0d1a15fc58591a9008e1a2c3478baf0d1a2ec43488bad0afe2c2c1c385b5056a468c5c840479a161a2c3488bad0d1e2ebc2be8b9d0afe2c2c080828d0d221a341c583870b6a16cc0f2821d008e0144009809122b9342e3458691175a1a3c5d7857d173a1a348d585b50b66342c1cf919d8d1a1a2c5d8868f233a2eba685c68b0d222eb43478baf0afe2c2c1c383811a16079415e46f78d661bda685c68b0d1e2ebc3468bb1172217b4685856d0ace124c6848ba508ea31ba8d5c68b0d222eb43478baf0afe2c2c34691a98b6a469e347868d07160e1c2ff81e5042946960288012a34717b467951a182d618bc65247538af61d4c8cfc7e30f3546765d285eb19e5466e348868d0b6946662b6838d070e056c012815ea32f159c1c68381032d46561c083790f420c2a8c9c6910d1a16ca3bac45d0d3f00143ba87b70d3d46462b8856d003a00541ee518f807a463638d86b58fc61ad28c5c29f03c5462634585490ae9461e1a981be944b461c18b83131449461e50f8321149d46161bc855f037d460e1979181839e064a8bfc1cf06520d3c1c7517d816602c44c2517b84ce08fa8bcc4d5092d2b4629e917315a145de26a83ac8bcf1a4422785e6a2eb1a442f351738a2614541d65171931a02bc4d24b638e8e0dba2eac5d90ba92b4622183d30ae92a7e56880b301622a7a568cad1015e2d8a8b0d16106dd45be0f2821c87670ecc009516d8d661e628b5c6ad0fb545a6585834b15e9459e3f7872ca2cb073c291809d032911fe2ab847f0f1e458e3f7877a8f2b1ac43ca85568ed30c84397c50d0b4208a41ff872f0f2e1da28b0c7450ff31fec3fc46e38fca1b8a8afc4db0c4d1bee3e886faa2bb09bc19681e504711cf60c682a30e061f7439e42b583ca0cb415a515b89aa11248acc39f07b9317662d8c5d071d455e290866ca2ab07340e88980a2a732d465c838ea26344c43714c6598c231941c7415d83a205720dcc1cd06a606e28a8c71f0fa21b2233cc6830a6219e23a0c7fb0e81453e3418678a29b1a242ee914b86de1ef43df874aa2931fbc3dc51478ee645163e887e68f031fec3c047af8fc61eba8a1c71d03ed1e763ce857aa2831c84373c7b70dcd44fe1238c48a27b159c2af838d06f213ec07f81bca27715c42b380250026006400a8414a2730e2c1c0801f226f00741215135a20a1c6a889c69b0df51cd603891128d531aa439246c78fca1b1a34cc4b3005a051a0fdc1d70d3207ea350c7350d4244ce34f8004a2631f943b847a18d1a1a2c3d0863ca25f01ac885c39d0d2b1d4c34a86938d26001286bc7530fc61cc266ec1d722151c6635487188f4313e43d08cdc99af007420583ac8f431a3488f856709f21384348868f0ada0e341c583810f4217f42ff90f508e20a4c0c9849519ae08e42da81d7195a116c6168ce90ede088c34a870f03c5335e348868d07160e04039801d081616cc11d80a688b70e4c22d47a199de33cc1c984e103ae335c86b857b0f421a843ba845b08ee319266bc3930d221a342d983f10812335c239845b073a44b6877876ea1cf01ac87346d58fc61b520bcc06b02fe05e22dfc5bf0af544660eb9118a25700940095129872617b42f582812236116a3bbc78b0eed4496892857aa24f15ec22d91258f42448e3db87748e3b15ec38e87e50f39448620485b2a23f1a34345838106f20c1c31f511d87261174141911b8eee1e2c39b5119848e07ea88bc20103f144560eb82c321ff15ec87f8282a227007400946998e3a1a643998282a22305fc08a510fa1b61cca13fc27f0e661a6438e81f8990b0b04642510d891a17f2885c2c3050544263d0857aa20f1cc4882c7e30e1d440e88190ff0af5440e14c82808d831f8c36051018af60a0487fc7a121fb1edc39a469b8fa21a6a87dc0ed004643e603880d0a1ef18345c550f58d1e1a3415685fea1e701c40158012a1e31a6c00250ef8fc61d4a86fd0df0e391a962bd87a30d471a943518004a1d315ec3d186a50d4643a2876c0fd21d700a400950e983ae0012873c17f0111439603890e38046004a870c0710025437e34c86978d2e001234ec69d0f3f1e7c2bd50dd896611ba86dc7e50e3943660eb8cb8a1af163467450d583ae07ea869c1d904fd) (q (ReplayFast.packedGroup 6 0x332a12fc59b0b422d3a114c6b30da50146114805123262512028c22923261a2c3478bd90d1a2f6c3488bd707160e1c5a0859d1a1e15f42bf8bc31642087402b805112b21f7c530919700e6028a114c68f0d162f643488bd716722e4403b81db0d161a3c5ec868d17b61a445eb868105462f0c21d857d04522d040f28b950bda1eec68a422984be167419082290bbe0c768a4872c85472e4403b81db0d161a345ed869117ae0c74017805712b2072c132843f01d61b2c355872d05462e540f28b410b3a0c8411442a38d160c7402c89d300ae25643478bd90d1a2f6c2f682a2863b2e4400d868b0d1e2f643468bdb0ace0e341c0831d0bda2e540f281930ae20e341c580a9014e01c407c431d9722006c03b81db0d1e1a2c5ec868d17b615c42b6838d07160e1c18e895901f201c456d8a61014e144419181e5172a0b8439e810516151cf60e3873c95b70e342b3838103250c765c8801b0ace0e341c080d9063a07940c980a8863b1a2c2b6838d070e2e5458582a38d16159c1c68381054604140c98a6085471a3c3458bd909960b843468bdb063a1a445eb843f04ca072c5c8807703b61a042af838d06f20a8c39d86ab0d961bbc3a380e702a20dbc0558117034e070456d4b91a3260e2c1c0823f0d161a3c5ec869117ae2e442be8bc30afe2c845cf895923261a345ed8567071a0e045a0859d186601ec5ce4b9f8ae20e341c5805701f52e760cb8a6097230e048c9838b0d161a445eb868d17b6343c2ce823f16811e6e3cd857a96732c842bf8ce28fdf1c043f786ee8f7b1abc3de4b0b82be274a520c387070228d62f482bc928b0e2c1c0823a8fbf05f410f859d00f602a461947db8b6a33a21e7c61f079e1f7c3b0c7bf0ec11eee347868d0bfd1ee6084810714690f363dd86ad0ebe0f320d5c043002502761c58387042a086c00b90e2808f1a44347868d0d161a042b6856717622eb45d78c19173a10ec263857d174a30dc04e8b3904be16742ef87bb0d5a1d7c02381ab079d011e02380770d1644e44e08c19173a15c41c6838b005e00cc07d8944808f1a2c3488bad18322e7421d868f175e15f43468bb1013a2ce42ce868104be177c3dc86ab0e5a30dc0238d210bda2e441908387070208a43b1c1db057902763458691175a1a3c5d78c19173a15f4023868d176202748db41ab872a127204ec68b0d1e2ebc89c89c105ce072460c8b9d098e1a445d6843b1a161d8c04e80991482251413291b30d9a1b3c35686af0de21d2c3c981ab02a51d8e685868b0d1e2ebc3468bb10fb617b45c8913913820b9c3488bad18322e742be84c70876011c2b8856707160e0420a8243072a076c0f283cf16161d8c131820d0e571acc39547db8d161a3c5d7913913820b9c61b8691175a30645ce857d098e10ec023868d17621a042b885671a42187c2cd87df173e1abc3b08d0b079e1f6c1ca84149a171a2c89c89c118322e7401780331a16251289ccc3719e646b461b8ba51832011c345868f175e1a345d8856d0ace0e2c1c383810bda2e4424e82b7227246a41d48091047d46b63458691175a1a3c5d78c19173a15f4023868d17622ce42ce8d0ea33b079411d47db80ee1a2c3488bad0d1e2ebc60c8b9d0afa131c21d868105ce187c3ed86ad233a07243668a41012a251413280eaa33b01dc3458691175a1a3c5d78c19173a15f4263868d17621a048d6919d0b36251404c8b9ea35315b41c6838702b6466489dc0fd002530de3458691175a1a345d880470d1e2ebc60c8b9d0afa343c2cd8b9f0b3a2ce42f484c70ada0e341c38381186e01dc04c809d01222514520919d0bfe0b941738b0b138207940af815b056603f489d4c378d161a445d6868f175e30645ce857d0d1a2ec40238d0f0b3a2ce41c58381047d2e96345868f175e1a345d88ba50bd646d46794c19808e1a2c3488bad0d1a2ec461b8b9f0b363064017868f175e0e2c1c38d0f0afe086c5854c37983200bc2b8856d22b21a2c3488bad186e2c2c60c802f0d1a2ec42b6838d070e46e42ce91a9167146e6346868b17621a3c5d78ba50bd6011c69091b58d1e1a342fe51a3873e12728cec68d0d162ec419185110d222eb421f826503961a3c5d78681071a187c3ec87db0d561ab438086cd0f22062c0738557034602ac8c28abc986f30640178c1b87160e1c10d4c19808e1a2c3478baf0d222eb43468bb10ae215b41c58387234615fc5858c3718320f7410e859d0b362ce45cf81e5073e2e4430285ed183530de3458691175a1a3c5d791a30afe2c2c3468bb1237a016402b89c1128a072421f8c37173e14342cd919d00ee03ac36583fd8d561d941fe519d8d161a445d6868d1762166c0238c3300fa46e261bc68b0d222eb43478baf234615fc5858057128a01644e091bf237a011c2b88567236a10541cf8c37233a2ce403d91b9a32e29028cec68b0d222eb43478baf0afe2c2c023868d07160e04121919d03ca181261bc68d0d162ec43478baf174a17ac0238691175a0e2c1c08c33186e16743028b3903ca090a8dac68b0d222eb421f868f175e132c0e4868d176201dc07586cb0d9a1b3c35586ad0d5e1cb4378874b0f26054c0d58a41013a2ce42ce8321044d06ae08b868d0d162ec4340855f071a0de428883230aae0dbc0d581bd1579468e023868b0d1e2ebc3488bad0d1a2ec42b8856d0ace) (ReplayFast.packedGroup 6 0xe1c5ff80330193057c4f5404f8d1a1a2c3488bf70646071c021868f17ea15c42b6838d07161bbc06e8b97009e27ac26582e702a60544017810701f62fb44b2803100662cc45ea80c903b607945a7807b07ba09741ca839f00a210e439740c987160e1c10e404f8ada0e341c3815b0fb2010c345868f0d222fd43408571071a0e2c0728bf1097e013c4b280fb0e92014c59882e5186231ac30e817f01bd013e345868f0d222fd40728bf101ba2e5c070804f05ca0574598404f8d161a4406e8b9701ca2fc43a381c70d1a1a2c3488bf706461a043ec868f17ea12fc070836f0f1e15b41c683870702057c0648017009e0af42f4861e819346641c3868b0d1e1a445fa84bf0d020e040648013235204b415b85e90c350326345868f0d222fd425f868d17ee14440e380430d020324578853304b6155a064c6910d16157c1c6812f008e0cec1a18bbf170e03248c3415d871a0e1c2b6815f005e1a2c347869117ea12fc3c786cb0d1a2fdc28881c70d0201645ea843d0aae03a429980ab230a2bc2072c68b0d221d1c3468bf70646071c3478bf50d0204c40998af1008e0b7c1a2836f0d161a4406e8b970e12071c021868f17ea15c42b6838d07160e1c0af80e112ca03dc3a480ab18d630c40bf81ac81c3010c348868b04c20974598915d169d03763a387090dde1a34345869117ee0c8c0e380430d1e2fd43408571071a0e2c170872913d603942a984bf098e2fc45ea8b41026204cc5788047068a0dbc0d980ab01ee259407086910d1615b41c3836304c2037459881b300b22bc4098815c81c31a2c348868f17ea03942638bd5097e2fc42a986ef0e5227ac17087470e121a345fb8323038e010c3408c1f026204cc5788047068a0dbc0d9826101c22cc402c8bfe81cb1a2c348868f17ea1bbc39489eb05c21a345fb85ed0fb21b2c0e386810ada0e341c3861b0c3e057c8cc815b005e013c0968013035e1d244b287ef01ca03aa3f7c04304b710e459c8b9081cb00bc348868b07160de4130825b16622e1c02c8bd5087a039405582488e93014c02a87de835f0e341c3868b0d221a3c5fa86ef0e5227ac2b6874902b60b843468bf70bda1a043ec861b0e8e1c2419181c7008615c41c5817f01be2fc4098813315e2011c1a281ad06de02ac06e87ee81bf1e3c384868d0d161a445fb8511038e010c3478bf50d0215c41c6838b0c16011c0978af10a66155c0d780ab01be1fbe07b8964825b1a2c3478691025a2fd23a4c68b0d1e1a445fa868d17ee17b414987bb18dd04b6096812b17e2182c023404f809e01343ef472985c2071c265810502a11bc63df8728859f07243f742878d1e1a3488641938fba1bc2094c55f071a0de407e81bc808b1d241b7404380861a44345868f17ea01141438073002603f40948af1026a04dc0238bf10c16328c6658d030f42465469682ff177d04a6346868b0d222fdc1c08287008a010c03980130ace0e340c98a81064604a44f582cf0bd203f408b868f17ea0b9c26581c90d020e2c1c3837911f21aac37787470fb2054c30f802f04360b445988047040e2c8247cc68d0d161a445fb8381050e011402180730026159c1c6819315020c8c288812913d60b3c2f480ff039201dc340855f0e021fb40c5865102ca18a43dcc4fb17e50ece02885bb04be33a2167c68d0d161a445fb868f17ea15b42b3838d070e0e0407e80ff056e125c0c98b9717da1ee42f68c6e850f0114021868b0d2204a44f5855f071a0e1c1c0837918f601cc00983b311f20b3c14382b6859f1a44347868d0d1615b42af838706f243d416785fd008e04745f88461096d23e6348868f0d1a1a2c5cb85ff0d1a1a2c3488bf70d1e2fd42f68567071a0e0456d43b38d161a4409489eb18f601cc021804500261a345fb868f17ea159c1c6838107662e5c2f688f915b731bc0828193150123e60948c7b0d161a444f580730086011400987bb07671a44345855f071a0e1c1c0837905660a1e1438047037a0464578404582520e2c1c3801b002a084c8c886d280870ecc015868b0d1e1a445fa8571071a0e2c07c804500861f7c67143b3804e306c345869112ca003c0068007025227ac0e48077166200c413080270da623e435686cd01d610d41d98be091f300c4345868f0d222fd417384cb03921bc40a98117001e003400386910d16157c1c68379076600ac5f08c03038202c4578473f8392055407582c98de21f743664129a3322d045a881170d221a2c47c868d17ee1a3c5fa868102522b6c096812b01fa03fc5788a8117e2011c25f860b05be0d146518d0d1a0605940b19129177e186c8ca87e105921acc39f4b5196a22e760398012972b1e848a94b518ada0e341c3801502bd2d061c683870ada056a59cc6910d1615c42b3838d07160e041f1807507c22fcc07b8195230a2f844b28a8115e202c40b28c3e8deb1e5c37a4b21868a0dba58fc323031925162f691ae8fbf1a4434587df0afa25123efc6910d161f7c5ea4b0b8e0e1e32367c5570de21f743c846af8d5e1b3a383c7fb0e0d1fbe0aa87ef0319298639987cf8fca1f3a4e9c2ff21fd1cf61c3837905a109fe0eb827e84bf1a44346868b04be1cf45fb495981f625924a2c58316611f7e2bf8b1e8e7b167c5a8425f8d221a2c12f46d38d221a3c3458bf513d62cc45ea8583006e305a151cd03190a))) (q (q (ReplayFast.packedGroup 6 0x2f0459e859d233633a2094c56707020e340ca82250d1615b42af8379043a04b487a8c9304b62ef45288165013a2b3c0de8129236a0adc00983a50929096e1c08567071a0654112868b04b629f40ae82df2309096e346868b02d6096c542412d8ace0e041c681950d1615c41c5837904be0a845de830b01ee46144a48acf02ca30fc057824902590c2e11282df884e0fba15bc0ff21b90a866498cff05fe334212fc68d0d162a1453e8a5104b718bc67f422580ea014210ec68d0d161902072c6b30e1901462b38381071a0654348868d0ae20e2c1bc80f701ca013c1f183e1049e1f6c2b38381071a0654021868d0d160144542859d144d01461c691850ae20e2c07b80430d1a1a2c028859d12ce2e345f1807b01663072028c0430d162d0c59b8a991696171c0b28ca0809f1a4434680510b76097c02741afa296177a0d6ca830afe28720c4c3d500bd05760b5816315dd03962b38381071a06541bc838b047243d418386910d1a08fc2d983e30d161904127812d0e7a011c07281f3197103963dd857107160e3407b868b22ba0394499412d8d1604b451940e587160de41c0823f0d221a342d983e10d160f8c11c90f5060e19048ae873d008e010c132843f0396159c1c0838d032a0e2c1c38379049e0394616812d02ba322c0bf8c5c82bb1a3434581f3227e2cbc5998b110c5e34aa096c68d0d162e345c091a116c10396021868f0d1a1a2c5418a8514a228745348a3305be0c5c19d857f0b8e4532027c68b07160e04619823f009e24840408934809f01f403f8a2680871a443458567071a0e04021804f032e2a02071c01901bf009c009404f809e045c02186910d1a1a2c2af838d06f206f457880df17e605942968c23035a27ac08c804701c604145cb80e50c7a3292072c68d0d161a445fb838106f218a43178bbf050a0c2a071c68b0d1e1a445fa82e709961a345fb83230a22071c02186810ae20e341c581890e021aac377878f02aa155c01780e312b1037e02781170d161a442b6838d070e04b4345869101be03945f6810718b1037e345869106f2157c0278117071a06f45788381033e058c5df815d17da06b44f5810701be18a418641ad809e045c5a0415d8d161a440278117071a15b41c380e5025b056c4f540e58d161a441bc855f009e045c1c681bd15e215b408d8bf101c3117c25b40df8d1a1a2c3488bf7064614440e380430d1e2fd43408571071a0e2c2f584c30ca21fb43f887f50d561ab435886ef0f1e1df4382855709062c7c1fa8b9107be2f8421a843112ca2f5407d8b9f00aa00bc59889eb05ca0552064c45f092902761c0838b04721a4434683b2809f1a34345869117ee0c8c288868f17ea1a041c38381009e1aac3f6809d0192164c4a28655146a2e5a064c043185a0324345869100860e041c5809d04862d3c1118cac81931a2c348809d009e1aac3f6868d17ee0c8c288868f17ea1a044a2865514822e5a04ec68d0d22032404e85b281bb0404009409d8d221a2c3468bf70d1e2fd4191804f0d561fb428886810192164c32a85eb17da17a404e856d0ace468a064c09d0192005c02786ab0ef61a34345869117ee1444021868f17ea15c42b3838b0702037420a8395073e2fb42f584c30906041c4f58059047e07b206ec05100860e2c1c080df01ba30ca06fc0430d221a2c1c583810102039206ec23f04bd02760648017009e1aac3f6877b0d1a1a2c3488bf706461444021868f17ea1a042b8856717aa131c04e8bed0bd619542c983ab082a01441cb825f1a12120c30281e501bd02760ed804f0d561fb439d868d0d161a445fb83230a221a3c5fa868101ba037c04e8b970bda0b8432880e10541039611f8b4e81c309ec314868b0d220e041bc830b177e0bfc64940df80861a44345868f17ea1f7c618817f193902760ed804f0d561fb4396868d0d161a445fb83230a22010c34085710ace07945a780df013a17a487a86510caa164c12f8b91082a1234314868d0d161a445fb85670abe0e041bc8309177e18bc3dc409d8ada159c1c38381056e125c08080750139037e346868b0d222fdc19180430ae20e341c580f712ca01ec12e822481bb0e2c1c3838106f23192064c04f0d561a34345869117ee1a3c5fa80e10bd217b45cb80dd01be010c34586910ae20e2c1c680fb12ca1a345fb8511038e013c355870101c217a43478bf50bda2e5c06e8b1f00fa2e440648bed0ada456206ec6910d1603245f6857107160e3402180fb12ca1d943468bf70a2215b42b3838701ba057c24e89eb072a0e7c028807d087203941ff40e18d221a2c02786ab01922fb42b8838b071a010c07d89650fda1c043468bf706461444340856d070e19542c980e102be27ac0828b9701ba0f741cf805100fa039612f8bff03ca00c459840dd8d161a441c683870ada057c4f58105172e15c41c5804301f625945ea86d301ba079403d8b4e81c31a2c348857107160e3402180fb12ca1a345fb8511038e159c58f807d172210541cf80df97aa1a2c348857107160e3402180fb12ca15b41c3815f180e00cc4f540c98d161a442b8838b071a010c07d89650fda1dec380868d17ee0c8c28881c70d1e2fd434085670bd6130c32a859301922c7c241807d072a10545c840c98d221a2c2b6838d070e041c06440dd8d161a442b8838b071a010c07d89650ada) (ReplayFast.packedGroup 6 0x155a353c7910aad1a7e3c785568d1b1e342ab436f8e9a0dba345c74b06dd01be35f806e800b1a9c00244598726116222ec39308b906c60e281b081d3072c074428183b20a020fcc1d703f107d60eb81f483ef075c0fb41b3838a06ca129c59104a510ee21d86ac8d031a2c34044bf8d1a12fa347c68f22bd1a760e986aa8987074c261425b803a096a348c01f075508760e5821c8cff1a248d8467d83aa462a33dc68d22ad03ee0e980fa81eb074c07a40f383a603ca07cc1d301f103de0e980f68323073c0c8418f839e063a0e0c1cd038106f60e681bc8bcb1a442f245e38d22178a2f0c6910bc1057e0e8815e82b307440ac415b83a2056a336c68d0cd919ae345867e8c4f1a3c31346258d1e1892311c68f0c4518863478620837707340dd41bf839a06fa334c68b0cf9199e345867a8ccb1a34335461d8d1a19a22eec68d0ccd16fe34686648ae3074c2ee428783a20a1a2b6c5192305159e199916487471f74393438b8c8e190a1c3c36f0aae45b43a743818e8a0dba1bcc36f0ea21d3a151c2010e110a860eb911684a71634840424d849a0dd412940bf83b24472032c06d0d3d01462c886710d39012e01291a4808f0754387404387160e1c1c08379009602ac028825100860b44151911f0f660c1c1508b528087011c02180ff0f7101460218101008e01441c58387042a086c01386d2809f01b405f404799c633e41c58379009602ac1248387009e0b443d9873b076a011a027c38b06f2012c055824900860144348868f0d1a15c42b685670702040430e87b30e7616fc1db83b500261cbc235919107460f7400b849d0472013c2da873d0c0e019468f461d87160de402580ab04920ec43d9873a8abf185c308438d8f6e1f4a0f1c1d503c504e63db87e88087012c055838b06f2094409c849f0f661eec021838706f20b4430e82d6808733e402580ab06f20e2c12881390f6633bc1c680430d1e1a2c6608ccb0b7e1cf42af45bf8d221a3c57c8b730afe2dc2021c38d19de012c3d990d90272127c0558379071609443458047057e446439287430f4a1cb439e8043113a16fa39ec6910d1e181c2e18b828e5b1a3c3458b750c0e2dca2afc043171615fc580438d80961ecc0558379071609441d887da8273012c055837907160944028868d0d1615b42af838707021ecc3ef82150436009c00b8013071a1cf41dc84b702721874183863f05421cb239ec04b0f6602ac1bc838b04a21e8439e438d871a46123d0c04b01560de41c582510d161ecc5bf868f16fa1a445bd83b116ce15f43d047df80961ecc05583790716094439783b50fb51cbe02580ab06f20e2c128868b16fe1cbc3d0ccc11a26346433887a11a391f6e671873b8d1e1cea3ddc04719f11ee6028838b070e085410d801722551cf605586910d1e1a2c1c6857107162dbc5bd8b7f16fa2a8c2e180b11a2624f4397857d01f2015c5b3473b8e761cf457f857d15ed1ed6596857d162d1ece65c824719dd1876028838b070e085430e821a85070764141470f83c615ec8cf870e8ef7163488447658fa21ed23a4d0db0ea91a7631b869d0fcd1d1e0ec90fe8e771a44347873a8e1b07644e9404b80960e2c1c3838106f22e52151c70d18ea0a8c1628cba80970e2c1bc8c490496012a397c6910d1e1cba39ec57f0b022daa39dcb8315fa160c5b4472f96fa2bec2bf8b7a809701441c685710ace157c1c58379084e00ac1f783eb01a2035c27d81bd227a12cc00983c10126012a396c6910d1e1a2c5ac8b6116be2d745a986090b86349a394d12508b91c3615182c3058e31f2384c71d03f1187600b825e808f1a3c345861d008e18243038b54808f1a2c347861d008e182c5bf47058fca1eca380c7a50af51b4e00b80128da300741d446cb967618b45a446c983ae450a359c3b1075101460398ce30d1e1a2c1c5838707020de403a8cef049e454c67c913f0f4233fc3388b8b00a2185c679469b953e252a05fc19b017e001434d86c880cb1a445c1868d17120e2c1c085930b3a090c59a406380ca001c03146b1838e041c17181548d5b1a2413185810bbd1aae13880f68d0314fc33f461d96ae43dc5be461b859a0a441a9813c8bbb114c13c80f88b77112428a85748aa71a242ee44c388a203da25fc5fb0a3a19a20cbc1cf032d118e080846e87ff0c8c329428782660bb414343f5899e150c2218574879f0e0c1b98248879700a406643b38aae2c2c0d9436389820e5c1e5433b839601f4287818c8617071c18f807b03190b96002911302e90a1e269815a84bf009489d420d85ca083212dc40b00e60282112c7970da10876132843f01cd06b621d857d098e0f3a0cac4b3027d057600c83d5075104b63cb870482530f54030404f87020de4027830d00861e8409486910d1a16d409641298f42330402187a10d1e04a42b38381071a0654345838b070e0de48d38c2718ba05fc0d6412d999233042ec8cc4825304a43d08c8a82530de41c0830d009d027604e8a7d14a205c4505409d82ba2b3c0b28bbc809f159c1c0838d032a0894347868d0ae2157c1c58129013a096c27d82a1025a17fc2fe84630026005c0f3821d01f6013a12dc68d0d1618fa04ec1290d1a1a2c31f809c8097012c07d409d87020e2c87a82390ace157c27d809d043b15c42b3919b050e1052096c381071608e4021868d0d16)) (q (ReplayFast.packedGroup 6 0x206640c8ca110e133ce332860299df07640eb900a818f09ac06380f699d311cc6374ce38a7e18ec3344cd189b6135c3484ccb803e0eb41f68b5709aa14f428984430621328e29d8ca2913f148c0cb484d913e20bc082884c85e307c417881ec9993005c10881ee998b0f1c1cc4cc181b600f265dc44f0bc932e628d83108a93152433446bd8d7a1d72656c14b007d016626e8058994b13e42374ca3899e16ea650c031106d327619491809927101c1e9831099170bac6414c8586b204ec2a381c0990709bc193830e9903116c36f877898fb0e240eb8377070a0dfc8a94c7b82fe3012637cc6f073931d61f8839c98df44b422d4c6b888a09b42f24c598b7216d422585e49893113c2f04c3f8a8e06ea61bc4cd1867150c1884c3189f20fb2616c3530a8206f2613c2ad051519ce0eb82c10ce5308e1999180983f134431340e1899a038260ec2f90c49306e8b38226983315141ad8668982f10241f54c07866a16c43324c0389be0bec0af4bff84f203ea3d6c2030b161eb40fc4bf7899e13740a14bf589be056a0a2c4df0c4905060a0800f02892bf627c83ed002211b2568c5150a3611b2021c04315f913d602184f48b77010c2dd43f580860fd22bac04315a10e3e021917e8623010c2ba430f80860e3a15dc30f06e20c4215cc2bb06f60ae25ebc0150052055c5eb4bf38d2a0e6a0fdc24703f52ef65de8aec949f05945274bf180d21a8a5f6c5f308b61ddc3e547a18f42116a5f1c39b0eb71d6c0f04be189c20b7a5edc3910d492f6608090dc8ed711cc3b547538ea60e725d9c79d0da61fba54bca01023225e24b8c9f5023625c254aca5f15b2058c5d949ef93de2a5c0b58a9497af03b402e475383aa1d4a384c1d70e112f5610181f69787007c0f64bc18582434a5dfc6170bb223d25decbbb02c629ea5d8c6c701752ebe88281e0975b11cc1cd4ba5a2122e7e87e90d2972f16040ef4b9583ae1c7488c472989421ca2567c62b159d24ce039840b07d516a649985a88313009c0c44b91840207da5c6c29f03c12dae5b58280971708040ef913503ed2e260fb87ad8d521eb25c3c2bf05260a32528c1fd14a12e0e0ec879e96e707545b94b81884e18625bfc71703bd2df609c863696f7091c0fb4b738ea60e6a59ad1ab0d3d2ade1c98b34937726ec08d8ab696e30b043a34b6f856a0e62043c069010d1e4e03487928b7b16f42bd4b6ba236116a5b3c1df0e231c4486d81f88ce7437c0fc461980e610441f545df84ca10fc1918511038e1fd43e086530caa176c2ef86190ce60dba5b0c2ef0c4d2d7e0e586ab0d4e1abc0c980e906d205525aec00d001203dc07a827500c12d6603a801296af007c1d44b5186ba06fa02cc05905ee057a5a7c48f07a62d2e00e83aa9693176449985a6968719bc2e84b4181ae033c59ec26b01f52ce617482d2966f320c640838e966b12843dc4b2fa3562d8a596c4a108b12c8616181f8963f03fc7a54b17858e07e2588c26f047d2c2e162828295ff06f406b4afd865a099c1c74afb8c2e162a578c4730be52b6e16190d2953307f40fb4a85a1b607d2541c4731dad2a0615487b094fb13640ad4a6984e645d2528c29303dd29061c687208fcf12843f34a35a2c219da513c2ad0519282e15781ee93d7006c87040a982020a42052c0a9001202924e9c6430c7e0d6c34049678c8a18f4195866c92cb0cc433642d982020a3a16ac2d906e60b524acc6470cde18f24a4c2c7128b080c0fc493d858e0b0c70a4921924211b227ac4ef09ea15d249ac6430cda0dc433549338f5e1e6a490c00b075923e634a83988ff71adc01d47ef8bb216223f6c47708b11fa616287d08fcf0b1c09346c58d8a1d723f2c01907aa0eaa3f1c2e7070d1f7e33786408fbb07fc0ef47db858e4352385c70b06dd1df63be87d48fa71d1435547d18532434a3e4c1ff0d911e2e3c586768f8b11c41d647bf8c2e17c23ddc77d0af51ee60a581250dce44ca3dbc6a30f671cdc86947b186060a3a292c29b21a50cde2928337032d021e06d80868f5311cc23b8ebc8f4f3fdc23a8ec48f4b08140ef47a383fa077a3d0c7770e2d1e6619a866c8f230a5c3c8479788ea1daa3c9c0db21e21b0c0434791a1a6441c0f1478f8e1e16a23c6c327047d1e2e3ca87fc8f13007c1d64783872600123bec77708b11db600f81f08ed711643b3d12d07391d7e1ea8751804e01723a7c0fd05211d362ed87bd0d5506b634381ac8e9745f48b846b1898a1ac230dc0fd0c350d8e21b8362825300640944189803206221ffc68507fd0e761c8839c8c3f1a1c30f418b838e062a0c6c1c7031919d634186748cef1a0c33b439b87220e6a1ccc3910731077e0ea81de83c307540f040eb839603aa073c1cb01cd177e34485de82ab07240aa4151839205420a9c1c902a5194634286508cab1a1432a464f8d0a193a329c6850ca5176e34485da8e871e5c3b6470b8f2e1c2a002c74300091ce63a187388dd71d0c37546df8e861b7a362c7430d891af63a186bc8dd31e2c37446dd8f161b7235dc78b0d751d163df876a8e7b1efc3b3473b8fba1e0a397c7dd0ef91cb63ee875e80df1fec03747278ff61e22392c7b70f911bf63db86fc8db71edc36d470f8fa21ec2361c7d10d851b4e3f287a88d6f1f9435b46bf8fc61f12356c7e30f4d15ee3d1857a8aaf1e642ab46ab8f26) (ReplayFast.packedGroup 6 0xcea0c6c1c30716058c51a8315008a064c4c88105031a055219dc107067623e424145ed87160c540b186a7039a073c1bf838921c62bb41ff86510bda1674557919d13dd29ee019843d14f305540bf80ea946b073434490f515d106360e6838b02c615cc1c4818d0d120c2e8ba8ae8831b0e2c0e6816310be26440e9892b00662b540178105062a15bc0e181cf0ae60dbc096833b152a06348ac8ae2831b0cec63e81d3039a142c185818d0f2630e437fc0750dfd0e2e1c587e18ac20ddc335438b839e0e2c53d856906fe192e3228664871707340e78a03067e264418b911714f20b9c265838b0d0a073c0e9891f039a280c3538561038615cc1c483771a4619a404e85390c9645d453b82650bb228d2325c1cd039e280c29c868503a6247c0e190f514ee099421f8379070e1f84325861ea22f15bc1c286268d97190c33446a78ac20ddc31486690d951296353873b0949293e0e981cd124a09945644a4d839a073c5658165149926260e681cf149d25ce0e681cf03a225cc0b28988a22708740bf8150a1ef29e40b18aeaa1c7058c2888aec932307340e781d11322058c4bd46cb8ad20dfc314866503a607340e78573013a438c566894721ee097413286cb14d22eda87bc1cf149215a41bf86290cca2eec2888323039a2b1c29c834d0d0615cc1c490ff21ee441e8ba8bb6a1ef070c0e889c503a6251c2b78385087e0e1c26590f6a1ff07444e2856f070a0b9c87bc627177143d62b9838922e94396357868aa1c707340e786310c5a2ef2566c1cd039e18ac527ca4f15994386205801d12660fb42ba83a88f530ba416b410b82160e723d3c7a90f4d308e28c8c229b0b0e4c1c88d84a1b30e4c1c8909e80ab071c0e581c5122601544fc4ff78df605da75ec2f309b2057a65ec13b0a8e06f22fcc2f50bf21892658c27101f532be03680049957123c2488310993310241f64c9783ae001264ac5970be505660ac84d309b2119a645c3ed08820fba63fc6570c8531ce22285e4986f15343344c198ab615741ee83c0981b0d3c0f88c8b03dd30261e983aa97e71104568846f186e11b25d5c47508b52e9e2c6879a966f1b6c38a4b15802a4392586c45b228e18d23a9c3910ea5198619a851d0a4219841d68789226d2c0e60b853d07d92b9e3cf87650ba92b961c9912693a3088c0ef49c388ea2daa4d6c385039a0ddc0e8802d05a204f24bac2ad03dd255e1c281d3071207441e183c717fa009c4aac06300ba005c10a49518b1a2d224a0c1cd03a22e9c572811913c520c60e681d117562b9c08c89e6817f128405f4741985601a4623470383a6073437fc02b084e033a350c301188e0dfc1c48067191e01ac61586a10dfe2e0411d46ff83a607340e7809f014a001c1ef80ce8d43019c647806b1856074c0e781cd003602841ef802b019d0c060368c8e83630ddc1c4824a832b07340e880ff0329062e1568602819319242d440ad8ade074c0e681cf0ad20744003800b1d7a30ac00d8015015a2464484892718c2041c082894d128212742fc85fb0bd225544ab82e709960c8c28881b1019225440b2818b192e302c64387031fee45ac102861e8363074c0e6892703a224240e78919070a0dfc1c48377027e253c08d8c73181231fc7fb8205166d058629c834d036102b66308ebd19aa30ac00d8cab1856005460881d1039a1a844c581cf12ea3af4615883102c202b418086ff07361d5435b803f040a326a37fc00703a600240e681d10d42262c0e789751d7a30ac4188161015a30f4067801b00160e141bf837708e2142c0858475135a3264159846d050a26cc1a286ff03160c8c4e7863906191bfe0e881cd13160ddc37f8707036214e44e8863b0a910c060e881cd1316073c4ba8c2b0036002c1c2837f13860cfc18a8b0308e2142c0858475031626b464c86ff056611ac383874104f60a440d883010a7218a460c89d096070e6c3ae86df02260a4c14b828f192920c600d8015160607440e78975106231f4586810b17e52c360e8883118fa1a4c35a9105161a2c546068ca71827080c6584b1598fa1a4c88281d3039e23e40f183f1043e0292586c03f03c23032581c1d1106231f46098caf0d261ad401f81ff19791a86615801500363af40058007039a07443508c13029600c463f813f1826052c63f856f070a073c2b483890426284408384b3092a2c52350c007001630ac00d80150d4200c460846a18d420e140e783891fee2c0a350c385039e0e2460680310d422c0e1098a108d4330340a58c7300620e141c481050d42084c58146a183a2073409e838506fe0e24159828504262c345458163190d0a0e35082829fef041c0828be2819315bc2b480c89d7b007461540c7888e031a696c3c70c2e0e6c686858a81ab006c11a81f081a7034c00680d49a5713a422e42418a32065a11ec23d06fa0902693c2e903dd154e132843f0aa5348617384cb02a60b2616480e89a3f10e428386a69a3b0bac134821a838315340e04d19804a051a642c101190a0a440dc8353037e12c468c4c8582020d6464281bf1a33150423746d189d2116a119c40b0da108c6119822d061d08ae1158231061d34561ad8d138a8a19aa687c331097d343615a87aa9a1701d421383ea9a1313443104d038dbe1d7267fc4450bc133e600d8411046a028a650c3610a9a06fa438c5170cc9)))) (q (q (ReplayFast.packedGroup 6 0x4564521418783a6073c03e8c8f01ce059448b873f149610fc132852d014a25cc17384cb0d0e070c0c98557141e08a40c2818701d1064e0188261031b061c2ab822901d106060e981cf122e164c0e18555087229142d785ab144a26241bc87f70ca5039e2b9838901ce01f40e681cf13ee14140e98925014a323c4b982e70d0e04b42c981c30fc202740c68181087210fc21a8ac115922b0c2d785ab18d627bc4c48a9d063e194c1a58b2e8303323c03e81cd039e02740c6852b13ee1414052897309961a1c096859303860dfc2b487950fea0ffc0c08988831b0dfc2b486290c3a2b320b1c033087a05461d1855681cf179452740a580fa323c0528165039a05ac88b8aca814b01f46479117039a073c5268171140d01f62b7838500fa189c378407d80fa039c0e7815106d2073450181d112f60e141bb84cb014a058c0a940a580fa039c51a8763039e074c48f825d144604b46478a4904ca1f8c2d78a5f0a1a0d9c2c986ef2356029432941878336068c367815282a3073c0e9891f04c2061a073c1cf00fa073450181d3123e05440e881cf00fa25ec0e9891f01ce00c40c3ca19030b00bc0c1c3850712086a073c31b039e074c03e891f01ce073450181d112f60e141bb8d2102c7045c08c82d7147d054605781b1145d0296314856106ee07340e78c8f0ec601f40528a4881cf073c03e8a4903a6247c6478389087e10d43f18c7314c902963168669013901f6647815102c6060c03e80e7039a0cf40d88aa480fb074c0e68c8f02a2058c495812d039e1a2434287e315da16ac2d68ad9014a01f45fc418383a60734647815102c624ac0968561039e0ddc12e826513de1f8c2d686cb03a60734647815102c624ac13287e3025a073c12e89ef0b5a1d8c320819319f9039e647815113220d9464781511322131407341818c8a1872073c1d3039a323c0a8816312560c544c8856f0386073c2b9868b16c60dbc3de86f5031a2b540c380e703020e1c28781830a162a540aa818515c50606647815102c6073456a812d0b2615cc1c481810bb617943f14181839a323c0a8816308320ec456f40e78386054418a8b63030e0de43fb868b0d5e074c0e68c8f02c624ac09685930ac2073c1bb818101ce154403d807d13de2a542d887630ca618a43348192830f074c0e68c8f02a2058c4958315025a164c0e78439087e2a543f185af13de01ec60d41818d160e1c357818701cd05460e889c5222e1bc4265868721fe06040e98947039a2b1c64781c30e7e2edc132843f02a206840ce8349068a34845ad81a50d991cfe2b983890bc91316173831a86cb132c18dd1170de1061601791588303323c096836506ce0c7c0c2831b03020c8c59d8b93177616b45db8a7703a6251c21f81d1138a15bc39f84c509962ed42fc86f094ef2cec5c981d3128e07444e28385071200bc018916f161d28de32a8439166906be132843f035d28d60e781d3123e2924647812d04ba099451185ad0fc5217e2d58acc87fb10e403e83fd0d3d1f8e0e681cf14ee058c574477f8ac20ddc33446f1991e1bc45dc4763991e07340e78bbc8e9b443c0fc46f3a2221b5434946f1839a073c87b46cd991e07340e78b991562059451b46a78d7e17ca328c07307d9192e1c48377049117de13285da8bdb099421f874c8bbf132c3f145538ce2184a264c07308220fb225fc10105b212fc236433ba22e17fa185c7050ba508363388649120103262c780c88327064c317862d15dd064e5678ac6825b323c2b083770cd6073c096820d02e207340b590f5140a1a9c3228192841b074c0e6857307120834492833b0ae60e248ba812d12e6445c52684cb038607340e7820d13ee141418587e1013a14ac3ca87c102d2074c492885718fa2b2435184c90b7a154a264c1cd03a60834492812d12e6073c4fb9117149a132c185850503861f8404e852b15921e54353837f0ad2192c0e681cf013a262432085df0bb234a21d1c6f7045229e21c5c66d0c850c2e0e6820d0ae60e24344830a867710fc185d175159108361bf85690fc2192c0e7812d02ca43d452587e10d4e19040c9cd231a52176468d412d825a15cc1c4910703a204b44e291171772132c1738193039e29240e98947039a2b1c0e1837f0712099421f820d02a20c6c18f8181030a2e4c59d873f00624674587420d83a227140e98947039a2b1c0d0819d06920d146908b5b1732069601780311a3a2c3a0a8c1a5087e09941c3836f0306061c11286f5043a066c0a841a584ca06940d1819f06de089437a9112832704b42b983890d12441a0c6c6f5044a132453d412d839a26441c58163025a132c0c6412d839a0e2c0b181d3125626441c2837f025a2a44018826105c643d4574843f222e2bac2bf81930e7e03ac08286cd155e45ac1d1861f041a17a43b1419385c6098401881cd039e0dfc1c4807700f605fc4f7815504861bcc0ed86f1041904b60e6838b02c6264409682e7031b445c575412d839a073c096834102cf1f8404e412d8716058c0e981cd125615cc1c4812d04ca0c2a096c38b02c628d40e683150d4e15bc0e183790fee0634557812d15d630742f485f721c61944576412d8716058c0e6818d155e26440e9892b038628d418a804503260dbc1128a7b21ea2ba409683790efe1fdc42f816718fa0dfc2b485ed0cda17a42fd8ae30a16) (q (ReplayFast.packedGroup 6 0x176a504cbab07461de2503c1fd1641280e274858f15c9280616081f893fb01b488549fba09e27e62c690508b2b11cc14c859493ef3fa41018fc493eb27d42c68591200527d6800858f200d27be58f9094928f163482f45a78af61e7c3cd82b50e1e44144a383988b3316642d349c585fe163c88049b1853e11dc4d8464b8536044a1ffc2ff0b1e0ffa1a2c3450c9526c60898b37171926ae38c8b8c831b063402f4991801e00444ab49898b1a41a24b9d18d0071256610082051ad919ee33d864292af03b448b8541019d00fe0a583c703261af401f4917801e004448b4947972e169a495c0fd1d35249679f858d1e79247e23984751dd11a5634a81928e0b0e743aa87570e0a1c3c48f45db8af6176c572491f8ba225642d1491781da43ec06788f986ba06f242fc4cd0929211610081ff1a751f8e039840f0622107c1f547e1884a103a3ecc2f50c491c4e1e3820517c5027e0e781d3013d19fe1f5853d09f5177e33f879a8b331c3c38942b982020ae22cac5990b2a177a2b6c56d014d1ef61a7830e881f101420747bb87de322c619477f8ab2156c24e45658aca15ac24e4763971e2aa408d89aa8e2b15040dd46ef8dde2ab408c89b08e0716342c88e8e8de30bb40ad46ef823e04744c346cf88d61b3c237468b8d16382c14b8e688d9f144c24e46cd83c22e7c38a46cb86be19a211bc237045e0c3a345c299053e380a33fd10521de1afc0f0839b0b0617c22fcc3f10bf119de22c913102491956080828c8c971c5c0f0464183fe07e22e4c4e10b9118b6289851b07d9155e10085568c3f0afc0a84557858e07e4520855e8a03155c2808e7e8aaf11cc2ab45f989c219422fbc4f9186217b65f983ee89370a645e044998936158c24c45df873a1d743ac87190e4a32540f1459983aa0e4488487010ea61c9438c85f30b42078a2cac5990b2a078c57887250e29176e27082b50b9331d41f6440f881e0c422dec2ff09d22daa2d5cca307dd155e23e8e048aab01cc27c8c310992103c4b3455187d60fbc1f884e118dd13961f584e507dd14ae3bc86d08a1f1384282c3f107d9140e1e184468a0311cc23a8e0a89cb13841f88ce8899707242ef44c583b22e9225fc58d15cd120e1c987ba888f0e4447c41af839606ba20cc1d90ee90ffe0ea910284bb16345d9409d84ba02721fec07321c10e8e0ec8cae86df072c68f436992ae30ba1b3c3d119250d9666583ea869b07543bd434583aa1a8a0b3c44102cd0d061758d26867b10245814219887e17da10bc2190706085a18dc07319f1038629d80e08253009c09443178a220ffa18ac35919790c4e26b85f8832b00b40ca426180ea1c0a114c361186d07061b081c0844f136c60e414585f60512112c45317fd06c6080846a834b0bec5fa41a386aa338a0d0c521180d064e1e3839a831b0bdc0ad4187888e03da0c2c335030314743324169881205720b3c44307510596246846b02c7002c1d5415181fa0a32096c267049103a613b8c7281cf006c11a81ec814b10041d4844307d5027603f822680fb323c0e781cd02ce0294647807d013a05ac0e681d1039e05c44b482e70996074c4898687025a164c0e186310a560d040738a090a060c5c32987f50fee1e541bc8439087e09744fd8a050b5e27ba073c09d068201f42958631014a323c0b581cd03a2073c0b8896905ce074c4898687025a164c0e180e70a0227ec2d585b1140a27bc1328313035e0de42be87ff13f219dc33a85c30c0e27f41d78a0081cf04b4647807d013a05ac0b880e9068214ac31880a5039a07440e78969099605cc34381c301ce27e434687f90cee19d43038a01039a073c4228c7d075e27f42e486a481d3073c0e981cd122610e421f89fb0b562812073c09d068201f429586310cde0294647816b039a07440e7817112d20b9c26581d312261a1c2b78561070a070c1bf8377006610f434685570ff21bdc33a81530c12181c08b89f5140212dc1698645097d0276052868700fa323c096859303a607340e181cf12e6132c17380e70bd231fc07481650a0a24943bf809d0a5605a4019843d02c605443ca836704ba1fd432a89ef0b5a26220b4c07d039a073c647812d01ce31fc07481650efe027429581d3124a1414052897309961a1c2c981c307fa01f464780e902ca07340e7812d01ce31fc3bf809d0a5605a428285e9014a25cc17384cb0d0e164c2b98389030217940a8c1cd03a624940e18ac9149e10fc0a84181839a2b0455f885703a624942658c7d0ade15cc01780310d4623e40c083dd0fb20e7c8b18ac5020e120a0c0c7ab05ce132c3438c7d0386187c2c485bd0bd903a60e781d3122e323c03e897301d200c40c28a0e81d307340e78c8f025a039c63f877f013a01f44fb852d03a6245c2f480a512e60b9c26586870b26070c0748187149606041b3825d143e16bc2d68a45146e26220c0c1cf038625cc0e98917039a27dc296818714960d340c684390302217c522418784ca10fc0c640e9991e04b40738c7f00fa139467e40e7839e01f464780e702ca25cc0c3850109fe291c0c9812d191e01f40c380e702ca073c2808a4509fe291c0e989170e7e292c052859301d202ac057864b1451064e0e78193148903a60e981cf122e10fc132856f0ad203a411287c10cfe15f424e839f1485064e0e981cf122e15bc2b9802f0066) (ReplayFast.packedGroup 6 0x17442d182470cde191c31e8e9285e3174c239858d183a0e4451783910b1a1e6c774907705e2380260ecea90ba6307465e81d71ef132f62c68c6b88ea2c3a2edc47500220e440ec85da983b30740eb9014983b174c7548bff88ea2d6c5874bf38fce1f6c05a8004961f00441c885da958f1b9c0934ac189d22ffa3ffc58f210d03968a781b301ca1ffa50cc06b00da36922d5c261084e16ac685470582960a4c08946bd878e080c0c986bd1959174e2e9870520cd271630081850bfd1c3606c81990dfd1c162e98a19020233bc2e9800b07221c140808cef01fe174c00583910f361c048778b9f0e1a28bc731470d8e1a0e8c70d470d874638e43868e468e0b1e747be8ac71f3e3dc486d8c1c8ba7174c382858d1dfa1c142c685d3138a2c3a382c5d30e0a3b8238ec1d90e1b1c7460e47058ba63ae40808cef00160e4438086a9158204041c880ff001631ac2ec8e9b0722002c08080ff18d633bc38086a90f3643bc3828ecd1dea1f6c1238b9f1c051c161c8800b020203fc6358cef0e021aa40088c1d1db20b14386870517e52b065608eab183a3a9a64ac63d19270d543354c6b99de1c043548ea11daa30747794bf399de1c043548ef71db630747524b498a4210524c8c2c320dd0bc62ec87af21de003c0058391084e342c1f88399073a2d242d183c308e2087c32383c105e22fca2e9c9910ba63e32158c2b103e1307616084c514a207e24c8c5d318d6174c4fe83910f3643bc09bcc1d0b26003c008842704c2342c1f783f10a2a0e641e183c7078214ec4c884ad026e0c4422686fe932314ec28a8395096e15ac20a89911ae531d617a8c1e98d716348354c1d945e394a60dccaf1c892e5e0eb8a2e93fb075c80745d38ba63e4c4e2c9c50b1e040467780110722421c61884f907e20fbc1dc842708ce396423889fc938b040467783910f3643bc5cf8701195e39622e9c10119de03fc00883910b1a17645d387010f3e43bc35487650e0a27145cf85d318363e8c7bd8b97048e1f6a60dc10101fe16342ec8cef0f3e1d9460d85d39e9e3c9c7a88e150ce2091c2e94c1b99de16343808caf20aa30cc7214b9f801e00442138d0b07de0fc4232839907860f024e2c0ff138a3dbc7838391020233bc2c687010e721aa45d387af0d5a17640058f97058a1494262829303e207bc10f81fd0b4a07e42c3864717ea3e0a4e2c0110b1a17643828391020233bc380873901fe306c4e28c1d138a03fc7a149c5802216342ec87050722040467787010e721aa40058caf138a2c2c16282ff098a0a4c0f881ef043e07f45a481f907e2342c72649c587220404677858d0e0232bc0058b9f05fe27145b882931c9630de0f88d0b043e0fc45a44c1b98363c5c7908f2305fe445260dcc3718362c2a61bcfcf20120bfc5b84c3399de16343808caf0d520b1c3ed81f9148a0914101806b1c9e35bc6ec842721f530767a282ff19ba3c9260dc2ff1fc5301e149860297ff0bfc0284bf987e2342a382cc3107e21c125cfc0ff00220e442ec8b9f07e2422c382c4f907de105c1dc846708e21c125cfcc311a160fac8238f6b1f822e7c7494bf58c2a17fa5f9cc1f0bf92f8e39886bf0f7d2f6e3e587be978311d40c987830eb911e60ea820108f12ef674b80fd1d7527be4f781011ec115261af85489777340c8884bb9a0ce03fc79d4bb7a01e03fc7924bb59e7e03fc8354bb3a20a1e922d3c39107f2088c2d34ba58722075c8854a9587222a523dbc2c10f6d2e7e20b8a4897332e3c836428385820a0a5cbce2b020238a2194c329031d2e4e1e38446971f0a6c26245d58b1a17522efc47d053e07541c885de971b052c0894b89878e32b25b5c31109ea122c2334479a1be2dea211c42b08460c421e2c3c508f20e6a5b1c1d517b52d6e2c68f9296871de48858b3b8a1e2eaa044c3f902fe02241ce4b378e4607e258fc39107f201a48854b0f8b1a3ac2076c0ed01411f863f084f709e21f8a581c3912215290e5218eca8efb1284162877d0abd2bc63bb87d48fc30fbc3f083ec95df16347734aed8942120a575c011056a1ddc574c39d0a1e116a573c2c122312b8e2c690148fa711c41c88ba70f5e1ab488285d904ba161c0f083970c2a0a4c57185a288371f4c20d4ae38c8e181256fc16f08b92b66111879295ab11dc22d4acf8bc63124566c27904ee017a39ecf4d01fe425a355c73d0d552b2e74d80ff1dc12b2674c80ff1da1070638a81b9837207043224ac79f6603fc7874ac5838e07240864ac3a0d203fc79e4ac19d5a03fc74a4abf88e611f47704aaf80d6372a362d09101fa3d7a044c6c501112ab60358f8a95532804100871b220a28fa552c0fd1e6d1bce03581d5053e1bca54ecf8901fa3c1a54ac3f9225d2a46035800494f71b543984a798b1a3f7253bc05d00c2061e13a81868987016c26180608f871bdc3fb472b852e36d2105c20b0e561f0a532c299052e3ba252fc06b0d451b1e80982231ba517262e48baa8937126c8878a0081731b1c05c4a4f802226441f74a4d83fe1c463888a3e9497086c0f44a49848e013a523c5d904062e242c44a458b1a1a92521c71d140128fe14b81e0946f0b040ff8a358e220782517c06d0d4928a624384668e1b163c386416b82d60452512c4171685288e10081e0928f251c82e4a018402280250fd0731433163483a4a0f8b1a))) (q (q (ReplayFast.packedGroup 6 0x91421380d707de15042e545998e461c6c575910508e216622e5c00f002209142e585cd01ae1c3c31f8b2317420d4c3cfc2eb05a11c3e1b0866a85470b0c0ec839105463b8a1f9c6e90eee0fca386c5cb0c251a760428eb88b47180c2ff862d0b4510662388c0682e3128416281d92266106437390fd024e05c458545db858a0764352874702e61ca22e8c117020516f6042813700223b2c23a8f791f8616f43b38aef084a404c80d8e4116b60e4450445c9822e2b7a042c1d9026e0e44007800b0022174423a8adf0bb61e7c2e4808518d62bbc3b385910762107c212870d14f639746238e5f05862b1c27084f117560c443b8877921b61ce44a28adb0e1e34dc149807702ae07c434e805c958f00441f68b0f07e2396c1ce90d70a4929ee23a81d90722004403683a316851c360ec8e57158e41fa042c1d9072241dc161808514f63952042c13720e600442138d0b07de18641f884e11bbe2eac0bf806b0ee61b0c37d80850e1a05da2e4c47500223e5c1618aef1c4e446439182b50eee17223cfc0110f3e3e4a2edc475026e0e4400890131ef2176c577876713de39042128b5b141313845044b5b89920fb45878dd307e2405c1ce829b17752c3e32b8c9518fd1d9e23a876707d52bbe23a84271a161d9e1f783f109c21d9a56fc27b020517460ec83911d962b7c09b8ee51d96109c75486191dd617446d84adf9d523b9c7758e01158f0b0c53dc06d144929e61ec83c0949f195c3014a438336091c54d4a2f85864462512d0df2231174603585d0941f135c31347678ece2eaa387ce5d1b3e1c3c56d4a03829604924fcc2ff0da2446c66e45d1858607641c8800b0d461c8c39b85d093df406c2c89014932340f42c89038925716446bf48e987222e6242dc1fd19591f4e53d90d28f1741c42c8906a8f031c0c744475387da01f4206831085070764141473d80d2371a387c29301a91b163c084a68b7b0a5c23a85bc8bbf16447a245a7856a064a2d1c4d70929166660381e0833b12b41e0416f8cd618f20a7c59903bd04de0ce870f026e04042d18137020203fc22a870f033a053c0ea839113de16345d38a2f21de2e7c70a4137833a05bc0a781d507221e2c2c6870118d61aa42ef8117195e169c522806b026e42e473c8df3058e109c0fc8a4f03fe362209bc14f03aa0e443c5858d0af60ad40b78c6b026e06722d3c5df022e053c0ea83910f1616342bd82b502de31ac380819d205e306c2d384271a16375c52783f1198a35b22efc14f03aa05bc3c5858d18d61c3c0ce83910d8a177c42d80fd203e1cf451782010fa61d4c730485b8b1a07541c88f2b1ec628bc10087d31c321d4e5fc87528f17053c0b7870f0f1603f479f901520d6421483a8475058e08045758b368f17075484a847513f22c3a387c70f01fe11540a7816f07221e2c2c68bb5202a2aa483a478b852e075438084c50e3228fc3c5820105822ee23c5cf25058a4062387c16f033a09ec0818117029e0a5c0ea801102d616343cf8bb482d709ec081811707221c042628739050205ac4c88bb682d70e4438086df08ea05ac572419d833a04047c4816f029e0e440ce80ff03aa1c3c5ad8700833b06747c6470f9e0e0a5c39c90d30ba70b047bc419d82de053c0ea8bfe82df05bc0ce81011db90676770814f03aa2bbc58784731dce3b2c0ce8ee28b470e44828900b20aa30cc826459592563b720b7c14f072205bc0ea8aef14863b8a1fbc2ff161505be0b78aca87e72b7c3f3419f80da066c563913282df053c0ea8595033e3b9c2c68b0f1dd216340a7816f1dc5067e0a781d5033e1654775845504f60e4476a8ed30b1a2b042d38b0f1dae1f4c76d800f001600440fe82050206316c6d78d430fc20f640ab8060833f053c2ca81d51d4e3acc7588eaf0b1a05bc587419d9dd205be0ea82010fa5053e0b785d308ea053c0ce81d714f22c3a0cec19f02de174c23a814f0b2600447e58fcf1f923f140ce85d901fa3c5c250879707e20fac1dc841f0bc223a20cfc16f0ba6053c53c85da833b3f2c2c68b0e82df053c60e85d3072206745de8ec31d8e12842c68eb703ae4424373912302dd06760a78c1d0ba63b1c0ec801107223b0c760858d0bb22e0c5d391090e1e1d9435690fd22463adc88a8adb05fa0bfc1498ec9033a116c27083ef144a19120cec47108e63b1430086030c2a191c2c283970b45053e60e85d3141e11d40a7858d033a067c08b847500222c3c178d01909421e5c1f883ed07d6342c38a83b910b6066c720419d829e16342e98a0f08ea06740cfc1d7161d06765878cef01fa3c920a7c5d3141e11d460e82f1202a075c5018be1210a1284163879708b20fcc1fb87710dc61f3c3f381250c2607140ce819f029e1a0c3c54be1a0a203f479f4a0f983a174c7738ecb141e0e442c681d72212448c3738eeb094205be3f3845d02de2912507c92b1dba0bc62e98011072207641788475141e30742e982f100221e7e23a83910f3e0e741f883ed1a1613845048e588f3f0e443ae87590746448c72c8be117550bc6773858d072207643ce90db221243f400582f11d960b0c56d91191dc60a4c61b8e008ba307e45288ada85e307642e9801107220bc423a8a0f21090bc60ec8f030ba6163460e83910f3e1d9438780111db23c042ec82f114062b9427083ef07da105c21383f1097e) (ReplayFast.packedGroup 6 0x244c029896884570ccc046818e8113087c07f81c306b204ec118822b08d62e646728c2908e20224669410d857e0a1c0868ccc8df30a1c66682bf0526043662f81c9038e1f4c086432f8dc6048218ac32f032d0a1e62f86f905262b1436c86fb020207240e381c5191a31ac0bb84e108c6301c18a828712d20cbc5e046f98202071c0e282d905fa323463581750df21b5462d8c9d0a3230da635c06b00da30a458a8c4498b7317c0808c6b062a316a635cc5f020207240e381c512d20a1c62dc46b08e21a02120c197048230de28f8c068917122c23647bd85d21ef2619c3930d452e2623b8c8122211ee64a28203231a2e223b1c65505b207bc0f882cb059a320a382c1010f7244cc15f86db0e0a0a32377c6ef0ec53076289853f0621219e28f819090ab2154431860910cd306e00f81ee980f04042364b838c5a2e0a5ffc2ad03d51ea605487a905b12a0e5419027205611dc7674a8397fe2a0c7684bff88fa11d481a4bf9a2e613ea5f9c2f302792f8607e81bc97b70d641484bc18a3e46025dec27901ed2eee0078007055a2ee61468bb7981a0a3a5dac6030bfa136c17a8626974300b4256815f02792e7e2db85b3066a187628e861c9733123423545ed8bda0fb25c1c4cd0f752dbe28984cd0a760c42554caa907552d6e645918907dd2d0e14b8eca9597328c20383f507dd2aa61d68ca308d929ee29e831094930eac1d484cd19711d6e3ad8398944b102c1d446cda0be091c806427f83ae01a45124115848e414205acb43072202d4339820303fa1edc149827f02da29246ad40b584fe019c5a182c100ca02d45748013004e1b343548a0f08ea0452366c94521aa34dc1238d78822b0e440eb8ee71a8a1b3410183c7022a097477240b596860b040b68017003602d46a286cd0d7b0f1c4a28d0b0e460fc45b740b588ea02d435e8d7c8d9b2b2c6d8427f87222d0c0b6827f0ce608047b7427f80ce2d0c13f849b08e61544507842714f509fe5ad806707222d0c0b68455072a075c5c187010b22163413f8eb9016a3f8213fc2c104022aa43668ee91dda09fc7724b8396861aa45008eb915de29ea5adcb431fba2aa47734b5983fa07aa5a1c16d20ee3b8c05ac39108ea02d253dc6a914f52b660ea8ad895d7075c5e041af8d1206ba2d5c0750b551e0e0eb87828ebf00643af4ae980562d6256fc0691cb52b2e0348e00958f01b472a450580ce1412053c1f1014e07b2561c26f066a08fa560c327060d2a4632b863c8bb725143a4819283b30f1c1028cc082e305fc36d810e82db05b40ec8a5f02e10766213839102e201ac80c90151ba6176c2c68619202505c61c88171203105b60ec8391058205b483b8a911fc22b0472e806d0d2e436c88c90849583019403a802b0026005c7758d7d08ea1af2548caa91dd529ee7198ae71fb929862c68e5694bf01b47204115858204520b9c02316b105b625081d9054605c439b8b0b02da05cc371877108b905b63f3816d02e11ede0ec87b69493005c0f74a0f8ef21d745744a098a7613ea474c6570b711e4626c80608adb002c008856c8eeb3b9c2c68ee48e17191c385473186ea0c1a386c7790eba11cc574470b843e16e2375c6030bfa0a4c30a90d314c2184234ec6190822195c2d985b904e631ca340c1c70392043a33bc1c5039204822e5c6eb0d522fca2ccc391152102fe16280be80cb115403243f380d62e92178c6570b650a8e1f986a280cb0a8c08b80110cee172c03281d705e1019623a839100221a040328c6b15de1d9c20b8a491cba128416384590ee2436c3e7859880cb11d41c8801120322bbc2508e4100ca1162340c3910022421480a84a1058e2bbc0cf8e588b9704dc1c88ee51d963bac0eb84a1058e00440cf8e01084e18641f785cb1b6119de0088ea91f263de47cb847509420b1c22c877121b62bbc88c8e268b97138403587748adb132420882350ada03522e4c27501f116f62a286668b2b11d40a58676867f44c422c42a38722004419f80fd010a3a6c783847515de0a8c709433f81020e440088cef0b2a11d454e8aef1c9e0a8e036800516850a5632b816b98fe18fc62c814d86ea1a02042c1d71e49020613d85d1029a0214040906f058605ac7eb829721a61cc48828a3f0402419a0b5c14d010241bc1618f3919b63e3409b8ac3010a003c0088bb502d61e2c14a87330e6e436c15a91191ca6342c21383f1080610341f7839909ee0f0c0ce8310852b0e54008852521a641b413fc29304b3195c2d1416ba0ce41bc16181d9072223a40b591150e020a4c17f86a920e2251432b8d730c0605f62ff8cc9141d05862389110829b020480741258722297a042c5c90109045606a80e7014f0a4c0fe827e810b2b2c040c2a30b7a021423a800f001600440928297029a0b0c56d87910e6e1cc410f86dd056a441408a8113073a0e6c51f817d010205241f883c303fa07fc10080a700c234d20a6c14d040241da0a6c475147e2bac38b41259ede00445778a7b1c6502d616081d9094211643b887790dc6436c3e78739000a1f9c09287db03f2184c56d8b0b038a0cfc0a680b504b21a0c0b082950e150a8e2de82a30d39166638687da87e712841f942a39dd60b0c754827b03b20e441518ee71dc62b041008eed0b323ba4239829915d62f6a2ccc1371dca3b9c00780110cae16645bd81f51c02)) (q (ReplayFast.packedGroup 6 0x27f46778c7d0bd2087414982a90626454c76590190c2e1efc3e387cb0da61b740898333201a007c24485e7118e162c2c2839f03fa233c0f682310f32404c2cd88fc8bcf05240eb81d51f860f0c1048d69006600dc40e827510e90cce10e829303ae33bc0ea8fc31d96081c238901103d240643df87cb0dba044c0a482b501f20aa48a9839b03260f0c6b48017004a083c030421d8bd2081c0f481d7202207547e18cef13fa040410e9019071e403430b833308c6179c2898017093a35a426a83c7118d179e0f48cef13fa075c0ea8fc318fa1d8a199c4b313f9081e0f48cef13fa12cc0d841e981f2075c0ea8fc319de27f408083330caa0a4c15682a922a6056c2f381d7202e3b2c806847d202207a41e1839b0eb21c943df901883d302140eb901103aa3f0c1038d69002e07a22f3c1d719de07547e189fd0caa0aa405480850202179c231846b090a186c326c3d108022d5a30dcc7d09ea0c322f3c1d703aa3f0c00f8cef1d960ab480b89fd020231f455483130c360e7c2f3815d1ad1179e0eb85e72021186e0eb901103aa3f0c1048d690bcf052c41d861720310cce07c82d684830ab430042258afe20da10ec1d703aa3f0c07c89fd19de31f433682d88413007c0f4c20f03d2018a103c14b078e20ba07cccef13fa040407c8207059a056a103c9fd19de040407c832f043a056c0af84b31a3103e667780f9010a00b430d40f986e2075c0ea8fc319de27f408083331d9603e41038d69162a005c6e98241044a063c104433399de27f410e837103ae040476580f9040e35a458a8dd3031e0894421421d82020d4c5ed420983ae40440ea8fc319de27f40808c7d0232046c424884f011a307c80c90170c2e2142103c1d71c8207547e180f91ad2005c67789fd020231f47bc8c850336082404682068413066c0eb81d51f8627f46778655055a081e80b81d7202233bc4fe810120320e3c19940f986ea075c80881d51f8600bc0a5821b104e03e44008035105e081c72080db1ba6039c80985e71032176480a4207904e03e44008035105e075c808820704120dd41b88339196607547e18cb713fa33bc055824100ee006c07389752026124c2f39017107e206432690e5043909061b889fd19de075c6e9822504822092112c1d702fe3de207cc1d7202200bc1ba81d51f8633bc4fe810101f200ac4f580fb044a19da07cc57101f219de41b84510b0220ba0adc32f02b519b600f8c1b190607c2304c82b10761824420453f82963b2a291c53f08c5124e2ee866d09de1474603445780ea035a1c7c627183e135c23543338c2e218a197c4d309b211aa18ac5d920d10a1e08c8854827733bc63e8bb8826b14640df8371230104be266851d062104ae1ac8143037504465f0808f837a06fc014814281170a1459c4089804a04f202dc2710471015e226805706fa03da02bc097113d01562298bbc80a70cbc36b404b811233641438c77004a014c238808b009604bc62f847519a600641d583ad078601542918013011e0642025c08919b20a1c63b805308e2022c0e481c70386317c23a8cd300320eac1d683db00ae04ec025897908ae25ec2a085ba809700942918191012e012c02d40578392071c0e581c512d2241429180970ace015c18a81ed130626044c381dd1951022e0e481c7039607140058065026a04ac6698969120a0eb429180970321014e1438c770392071c0e2808b00a604d4095898f10ce25a2029c08b1852022466c8111050e31dc0128393057e014c65481d51966004c66f8201012a01d4622409597e22cda029c11100a607240e381c3057e023466680950526434c1998c5e812b04440458c29050e31dc01281c7039607c410f801300ce317c34080830d861b62046c2ad176d022e1438c770116333465980fd022200940448cd918be075c1c986810db6004c03391328097009402e80730095022e088828718ee00940e381cb038a0afc6598095025604bc62f838f1952004c053808b011a244a04accb304f604441438c77004a07240e381c5057e124c62f838f1952029c04a808b12d204d400944938392072c0e2890500b60d643cf438f852e1f4c340411181123364004801918be334c34086df141d014e0448cd919e2014c00b8c5f195211dc14f811119e9014e678808919b2014c23b8c5e83d309c40f6405399e233d40f480530526317c088c1c9038e044436e87cb0f7e337a0f4c28718ee02240e381cb038a0e3c0978157122607a4494438f850e31dc01280890392071c0e5805d1206243426a851f0ebe124a029c28718ee19dc67a80250112014c654838f19e233640e481c718be0a7c4d889af12de07f428f917900c10e3e678828718ee02240e381c5025e055c62f829f13e62aac0f4c51f092d014e07e82cd0596071c0e181c503d20c3c540838f0df204bc02989ff1836126237cc1c9038e07144b4813b045225e44bf86070c4625f21c7c38f051d19de67882bf199a19dc62f41e984e209d40f446778392071c292829b06671cdc36e8110850f022466c82bf18be19dc37086d50d0211c423a87e519a5043623886911951022615f8287199a1be4086808918ee317c14b8ca9002e07bc65981fd0cee1b9c39081f8811304341438ccd18be0a5c654801701fe009400980670df20a6c6788cc903e207bc0e481c70396071464680890456) (ReplayFast.packedGroup 6 0xc260008ab6860300044a8405180020142172c0010d2d0a1e000869284cb0004878423b800244ca113c0010e0108960009108835f00043cd4183800215ea096c0010f3900160008004809f000402740f980020b92043c56106fe0e241bb8091047e16c404383df0305026e10d81ee810f021c04d8091043e0fc40e981cd01f200440678391188e00046158793182103e6043837f0712024411f85b1047203e4096800903ce0e541c285a3071e17fa096c37f06ee004c1f1807d060e0ab419d40f9810e074c0e681af0012033c1bb812d06fe0e24048823f0ae60e5404d85af0b62164c2b7838507ba189407c820798220f1c67041e9806e24320ebcc43180230e46288aeb189d06be043809107120dfc11f85b10ac20ddc00983e3030701f40b7830c81f30e141c4821b01f2060a082c3f10275021e1f88087077a00341f786a1027503e61bb812d01f2310c6288203180103e60e981cd0209021e1bf8389012208fc04d83950ade0fc42d880f9001e087c01583bf0d9e00041c887410d261b041b4910b0a02247c0438c148307074c0e681cf03a22c644ce8a8b14222c7458d892f15ee1a2413282e70a220c8c21f8349099606bc29685370f6a0f7c589413b8002111a07cc00707120dfc11c823f072a15bc2b48377030625d407c8495027613e401f413b8ade11c4006856106fe15cc1bb83090ea61a840cb40f98ade0e1431385fc8137024407c83f1013503e60e981cd07120ddc03387410046092c066409b80020e241bf82390a06005c0e981d10ea1024607c809101360fc41bf83770276075c1f7807d060e118c08083bb0025075e11a800109f21a841c8838506fe0e241bb8ce722a633f42c790e883ab0004351419780022c0a09dc26100020e441c2837f07120ddc6238cdb18ca11d4180910a820b2a7c0828937016e249a082c1d3039a1a6a07cc37f0712104411d408589c20bf403e403f860e01f2000c1d703aa33bc01f80f91f86000415f8105054a0bac16582ef1836021480c813b201a12842ca8d68820b075c0ea8fc3032e07a4103847103ae07547e18197003e4064000803f19de31f42bc8105055a02344ba85ff03e203f4323821f04de021419984a116ae11641f885b10ee61e3c809410583ae406480b81050c2e4042082c1d703aa3f0c0cb801f203200fc677810516ae089447584a1010a03f4016801307c20f02082c1d7202e081c23881d51f86065c00f901900020afc07c803f08aa33bc26a917907aa057c8b9851f0a3a404441d88f110a223f408288a50f7e0a143e388bd0f9e18bc30787df2035081e0cb81d7203207547e180f9007e33bc80881e90482405c23b8286832f00fc0eb900d00ca03e423a800103aa3f0c6778c7d2022081c156828f181a005c6b483c7032e2d8434784d71185065e0eb81d51f8633bc156800118fa00fc8068065051e303400d80f908aa17fc120851d065612540cb84d909aa2132103c1d720224064311853e8003081c0eb81d51f8603e401f8cef000211c423a8477201a405c00f8691055a25d40f883d505f20526137821a8003081c0eb81d51f8600fc6778001184e089c80680650521000610381d703aa3f0c01f8cef00020ab4146800b00ca25d4806811385f207a2000c001040e185407c803f08aa33bc0eb8227201a126403288ab11c60a34149858b0f961b740898149023a1614042422783ae07547e1803f08aa33440a88691043a2d5a0a8ccd1044e1f6460d4001840e185401f849f08b21dcc3b786fb0d7e162c10381d703aa3f0c01f845519de31f414681510016019404281a5201a3de460d81f105f209bc6418333060a0894348901b092213a450480008b17075c0ea8fc319de0a4c15685f1202d081e0eb81d51f8600fc6778207201a019451381d7040e162c80c413b807e075c806806503aa3f0c00b813b0b1714fc808413b83ae07547e18cef055a04ea29fc0f9007e075c806847508aa405c24c82878c2e2392103c1d703aa3f0c07c8cef050e0a946648d69040e052c29f8084840f075c80c8cef03aa3f0c14382a518360bdc808820706e6344c304453f82a233ba103c03f19de081c29f4585805a050a29fc1d703aa3f0c07c8cef11d6228441986170212041480b88e3109e309c2488c9c86670f5410d422583ae07547e1803f08aa1a441128b56850f075c80c80f9007e33bc8088333202e11dc30b88e5050e0a4c3df87cb0dba1ddc08984590292127c103c4a1010a00b41034287915e075c0ea8fc319de31f40a8828b0cda021453e835306aa0a1c41d433383ae07547e1801f19de31f41568c2712ea17fc0f8866d04de0c1410d81a102b9000607c8001115a20d44518119020a05da112c4cd043b146c24b420781fa050a0f4ccd10c4d03e60eb8eca807f33bc4fe81d703aa3f0c07c82a50caa0d0407c89fd19de075c0ea8fc3054a195417782ed2032404401f90170c2e20ec1658085002e14fc6b4403f83ae07547e18cef01f20a944fe865505d6306c80682cb010a0bb4177837b0706404450582410bfe2ffc6648ecb003611c411f8d690b5a052c01f8225107503e60eb901103aa3f0c67789fd020207a4103847101f2405c156813b091a121c16c8655002e40345b08d690bfe064c3ab9145056e191c17e81d70af2138431c8635203503e6103847101f2075c80881d51f86))))) (q (q (q (ReplayFast.packedGroup 6 0x961bf809f06ee0c1c03e8389010a00fc00e801f04720e1415980070012009416986c10ade074c0e68627020a092c07080cd0c02323c043869b012a1824521403f813e0dfc1bb803f010a009408280e1076a0eaa082c389070a074404281d30ebe086c082409f810a073c0e9825b013e007c1c281d10ebe0e2410d81ed06fe08fc0828409076a2d5a04fc561004a15bc04f84b703a202140e9875f070a0e241098105870a0ddc01282d70ac20e24335824b0e7e04240d3813b0216171408241a78ade0e1431383770ac219ac36081a710622d545d48b070b8a15fc68841a78ade0e1431383770ac219ac0e681a715362af455c85c50c0e34920d3c56f070a189c36081d102361a9430d899b0afe345a084c6c1039a074408489bb1281041636081cd03a204143a8410b8d82042c663413b8d8207340e88831023e04744cb4095986a327c04a8c5282170b1c69241098d8207340e88941023e04744c941058d8207340e885b0813f027c012837f06ee0c343d4409f810a00941c2837f06ee027c603848d057a0b5c32a409f8ade0e140428627004a0dfc1bb87a905ae18e432a910d057902561c4837704961b040e981cd039e066c1ee892313e201ec5494091801618d2043c38506fe0e241bb9152810b02540488087082209843808cd50722027c6178c51010a05fc634409f812a335404883f10e0215ec043841104c20e4404f8bfd180231ec042409f813e0f0c0e981d10b5e018a04fc0910e02041466a409599aa0244043841118421b041308c3d17f61c041c883f103a607340e181cf03a200140ea875d0e2e027c60580270dbe018c02e81fd002e321c62b8399073a078404a84c108f60c6414e8109021608844b489030352069c21e8386813f335404883f10e02027a043c701012233541f885730ad2105403986cf010e302c04fc57b1935021e66a80910e020fc409d80870af631a4360814b097e066c04f44bf8786074c0e681d1120a00d42d79154813f0984628408781220fc43808cd5010e15cc2b48415072201cc3678261097e11c417286e3013e002c3608c05180211d40cd8085182a041c091849f08d51b7e3808cd501220fc436f4701991e01b4380475387220fc425f4751954604644d340ad8b1e060a042c6c104761bf4042409199aa1c0404886c1191e01a41c880ad07ce1384382817f18c102b61c886c1082e0f74027409b87720f9a048cc2b00e6024404d80ac810b066c0ba80850e091d062388ba48e53066c33888688e0b066c7fb82648e03098462346f981b62022367c0150d9e026a36fc3c302751b6638c82268d9f021c04f46c1804a31e2352c9bd02362ea234dc025188630ec6288c4b18aa126c62045af870a074c1c481d104360854013801700b916b686d812c85470e4c15143cb80d607521dbc3f116ad09468c781f8840f01b42cc419583fe078209ec0070755026e0e981cf002a0282012c02d04a203f41e5869b00fa07340e8813f027a0a142d68009004a065404d837707ce0e2412483af188e32d41c483850426074c0e883dd18221a940ebcaf7125a00cc4cc409b870a0e2404d41958d3616b401283e704a207340e880fd001204fc1d785ae804b06541db8024832b0e1412883890d3603f40e881cd00fa04f42d68073050a00241bb821b07c20fc403383cb049206540f786c1081232d40eb820718211b061c483770492311c1c28389043630441038cbf1986329c612839315b1081e0e981cd0d4a081c1ee892d01622a1a103c1d3039a081c49880af15191a960ff8c128b5b1a6c0e6825101fa16b41f743cb83a607341c4837700ea092c1e5469b832a1a6a351c1d50e451a6e0e881cd04a203f434d849f005a04fa350c5990e450f761ee8cec8d37336c35084e10d2f0e4c34b425184a2333a048c1d3039e027c04880a08d2f188c22e469582f21bec1324251832a09422d7c1d303a216ba349c1d50f6519de00483aa8cdb10241d44635874a11b205dc0bb22a207da317c1ff0689075e0eb8c4c804b0e140e9838903a200944aa462583fe07da128ccdb0c4a0194007801104f60e140e981cd06fe0e241bb81d105a205043178c7118ce31743af82c3180a0ee463680cf18d2086c1288c390406091c57a462f8726127c007800b00220e140e981cd039e0e240e8862f0ebe0ed41dc83ab019e086c23884590ede1de436a87390c6a0a0417e807d0d42096c3368c97191119b68888c2a8c6b0a4c14b81ef190e0e8c620462f80ca3352312c27b1359188e00287788c3726f44dc86071381182616082c71a01179e30b87ac871b0e3411245cb806e00d448345b1823a047c4c245af804a01722d6c1d1077204fa1eec38506fe0e241bb83dc876f0e140e6837703a20ed41db813f028203f416843dd848e454a103c1d303a2269449c803115f102b62b7857307ba081c05645a983aa1c5a04ac39103a6074409d8287078644143d180628003000404a45a380022fc22ccc0011865165600087048b1700042e5458580021662151c0010545049600081248af700045c9457980022bb229fc0010e51067e000819e8a5b0004522450380022a52280c001163d132e0008cae897f0004885449180021a52064c0010191120e00085a8888f000435243bb80022b921c7c001174d0da600084be867700043bd425d80020972199c0010905) (q (ReplayFast.packedGroup 6 0x1b9437186e90df61ccc3ea817505fa02a466682c521a618442af82930c2a33c42468600828f0e440a382f78076336425784a9191a01ac0368c29188a0ddc6854147807633642598c77093e051a176c073002a44aa0dfc0ff0956055c0a141478392071441b40b981723112099c1fd18350296039877a80b31adc36b403b8eb2334c0e481c5007631dc02c83d5181e010435c86e70246128467a405980b2303c01d8c770eb2334c0e28cb319ea12843f382c7014a1b9c34887210c8232a2052c47103920714052410d89420cfc3f3405980b2317a052c33f024501663ac8cd3007631dc0e481c7038a32cc3f28471021e1b5c37187e719e900ee3ac8cd3007603f462f8ccd00b20f5467a80890dba1cdc0528ca9052e2b6c65940a58eb2334c01d8c5f01fa333402c83d519ea337c646869108e232cc40089f919e2029467d4089958a1a0414b810c80b300ec07e8ccd18be1d6466981c9038e072c60780890d721b6c562868105260a5c2388ca918361a443c4876d00b2159c3cd40898392072c17b40418392072c1e182ed008100ee016803b0112050c15f804b181e030666f81c9039632cc10189731289022601d802d0eb2334c25a8133009600641ea808902521d7c13a8013018206fc1b9821500e62d5c2268b5c8267303c3ac8cd30726317c1b68009003e00743fd8ca918523114675813b19ca337c1c78223176500ee3ac8cd3007604cc09884131742051c179828d1999104e25a875919a6071c0e581c500320f540ae87e509ea146c209844d0322244a01dc02d0eb2334c01d804b00320f540ab8d190782152c35981670fca020e28d82128077317c646875919a6303c01d801f003a32a4614806b01050db6016801300ce303c1c981c903960b9435b82f780720bb641a8cde807700b40098067072601cc614803b15d2311201dc1c90396071441582e5082e1adc1e083c30075051e0a38cf50266317c6078ba105e60bdc60d8ca906da32ca0a3cc5f005a051c15f804b05da303c066815f07a61a446598a4d195120d61018cb28ff71d64669801f003a32a46148069010507762ec8a0481071d6466983930392071c0e582e504ca0a1c35b86c30daa020c562868103ba11c401c87e5181d1dbe3fd87548eb3317c23a88350db61d641c9839d0476019c1f888350daa1dbc23a845b09c20fb241bc2e50dc6048a41ac4750d011e6e3cd8902817b072c0e282472232454405e4833882216e2418c44d0b6d049e1638126905f040401245af80d216ba415c06901b602e605c82e485bf01d416f48278b22060a1c2c07307090fd619283f4904b150c27a481d80e60dfa311c62308b10296007800b002202941b287e3103312d421283c090030a6c5f18ada8fc70d941cf84f707d91f8609b90f28fbf002c00882208fb3132430c853d082200743368167075a13548b98212849309241b9821a81e709d407947d3858625122f3c3c70586179a3adc3c7040a1d6a2f8c5f10d7f1afc0d747cb89f211b23e3c39300d608ea3dec463097e301a3cfc3610f3d19d62988674841710ec01a85810415039629c80b70b9e03923ddc3050c8a0d6c148424f86e20df412747b5a2f6099c1b8824e8f670d941098407074d1eb614b829b1ee91c46244892086db07fc1b5c2c30e2100960128a2685932d7c1b5836d02ab0b240aa47958a6a10c43ca47a7838e144459a83168f4709dc65d442b8856306216ec11905ba054a396c1c5086a02c429b83b286df12d460c436386de1cb41b1479f8a9a06f23cec51b0892084a3cdc44d013119d630686748f331e643cd899f023e266a3cdc11902362c1a3ccca8f130204745444793848e397a1a8c32506a2074a110cc1719320884336478f890a084a3bdc40b05391d8e5be82248eaf110c10947518496035a39fc9f703fe081481047018402350a095c12b037d1b7e3d38ff11ffe11f475f46cf853e36ca360c4f107d91a96824906505fe3e2a34dcabf20b211dc76f4635923e418230dc267049518260bf8eec8bef370c1118f9081d700d407545ed84f217922ddc53d183116c6008846a8b5f05fc38240cd827e051c26c80cc80a72e340a58052824f43548a081268aeb16445ca430b8bb20c2c09645738ae635846b3829b1a8115ce2b98d83053e351a2b9c299052e352a2b0c48d0ac211aa2b7c011001e0342046c2031a590096012808c8ad300945dd4561804a2aa227ac025149104be012812e897f00945c144b7804a2d6a23dc0250f75108e01285ec881f009460e43fd804a2dba1fac0250f790f760128aca871300945b54387804a108a1c2c0250fc10dfe01285f686ef00942074367804a1f8a11bc025046d0d960128caa862300941fe4231804a08c2187c02506cd0a760128364808700940214261804a13d212dc0250b7508fe01283f4844300942ba4213804a0c420e9c025061d073e20081cf03a300241f541cf87a210041d441cd804a00ac03a83c116de0fba0e1c025084a0c4428e81a68353009420483ad074e00241e983d1067a32641888517034f16cc2dc8273197504ee2138c1681330264658410b80ea0cf2084c391020b0e7487781ae819b0bb40af409f804a03fc00c83d509660f0435983ab056e2b44220848514f502560ea87371615021e54b8a3c810b102460b8009075101f600c8172807f329427c801107dd) (ReplayFast.packedGroup 6 0x4645d140af811e041c057426d897607ce342850903e508de13985e484170cb411a8237060a0aca0f9c69f2356193a021c35f0085071e0f9820a82d709cc2f2856b0c4d047e28a853b042501ee52786570bfa0bd403d8626815f047c0b58add015e2db20b5c0b101662a8208fc95b067e24ea047c74b1216241405b8906810f021c4b8811f023a25a203dc8e902d6293c32b863f064a16d4225807b05120a5203dc6570bfa134426d84df0972156c474816b15221454270863f05fa01ec1c985b507e2293c14985930bd218a40e3828503160c140478c9d07be0a9c0a0841108120f8c12a827704da09e403183210a7e1d9c785804d1b7514fe74b8e9f1d3a1d6c69f432180c60c843cc80870abe03ae37080eb06f112066a68ef91e021d6c7634413872614fa1bcc4130cf23ae20e3c65711d205ac52781c70c7d0b7634882b2859f01ac6dc41c7864a071a0d1c6e101d505ae32b85fd034605aa0d2cd571e423d943ad8f5a82d723a432b85b508962c3c2ad854a80f7195c0b58a4f0cae17f42da807b093e23a422582f50b2618a437285150c76327416781b1050a0a2418281a5022205041ef8f390c4e06ce25c84db0641069660184df034a34642a0821281cb06cc37682dd12fe25b430680e4836714cc3fc87070cea06cc05b8a3286430c8408f811d131a262c4b4831f13290c864b883210a66046c32589b3136a26fc34184310f4d0c8655a8ab315760c7e29784310d0a1e9a167c8e9149e0c9432b81c78b6a112c14a407b8cae17f452782f50c4e293c32b85fd0dca195c2fe84d109b6137c25c88e90a2a16d422585930bd218a40d1863f193a01ec2f240eb838e041c4e589e713ca275c341864f0f2a1fd203dc25504ee09b413c855f0dc203ac5e88b4713ca2ca44b08a7305c600dc03d831f020e0b3a075c6850c9e1fc43f987f70e5e1abc24080eb12f2288450b8a2d03920c841718379069629d2075c10713962684487899f00f610f4075455f97ce157c5f48b45164a2ddc4ed8a6b0d0a0c84171834b165e0c5a372c2f50c4e156c58746e18a16142453942958e6217920d1c1a3052914f62108d87040235aa1edc53d09e2107c10942ab87b61a4426c805c854f0a9c15581d28223150408846dd89f20f9a36bc40922ee19b235fc27b037e0a6c14c8dac8cfb17641e18c4910e60972029c0530e161e8433e46b985e629f20d5c0730036039c2b681ab06351ad65c381e086af09a41ab824a8d37007c38e43b787860eda340c0cf11f203422b0c0110012158233cc1ff040a3b4a325c9c1023e265a1cbc507072d073e30681ce8c8327844ed860d136d18d651d8a6b0c1a29ba2b7cef91dfe3bd4751816d1d69157e0e581c712350e5e21b839707f5152e31383830bc910866b18ff304063f1a209cd490e0235021b6c52f0a622c8a17dc4df05f6189a1a3d169068e0d0c58043698ade023a0f4c36903d225321b4c0350062272219fc95f125224344a1834b0232039217bc1ff040235d2130c1ff04023652128c69b0c6a41b20e7c3470cf106fe6e8872b1bd905de28386aa828f18e44384143853e1efc10089ab0f9904d62008212824724cc5128cd708861f8a090c2011469042e1c981ae8197091c1b440c1891a11b205ec41f039d02e6085807506ca108460b40a9944e2d8412040a3925635e2050c07506fd027e25780898912084a02cc6bf0f7d014e23b829f17d9013603586948097028461180a28093110c22880ce807713841dd40398082303c01d8c770072334c0e58cb319be33d410182c7078e094201dc03b19b203fc01c8cd30082303c02981c9039611ac66f8471078e1dbc0c9404180a600ec66c81c70396012c0138cdf008203fc68c81bf028632cc04483c10a96016415b846b002e0134024851319520e1c10081351229022602580530076336402080ff004e06fc68c83d7056e11ac2a0851304250166029804b0076336402080ff004e00e46698d190722072c0e284170026019c06580b8808331dc659803919a6014c02583910076336402083d707b201646228089199a118c05484e104c20bf467d8cf500a233aa044c1c9038a0b0409086e70e422b9c675405980820f641eb803919a6014c1c8803b19b207240e28ceb19ea0b1c02c846704c2048467d86e9104d016602c804107b200ec66c807507d60b7c279879c80b30ec4020c053004e0f0420b8cf519d60b1c05e8427188900e6029803b19b200e401383d5013e0f0463b8cb3082e1f9467a8ceb091212141638387017a311201cccb3008231dc607805900720afc06040598076336407f805308d500e60208c7700a600ec66c80ff005a050c6078cdf04062e6467881c9039611c475e8c5f0caa333401c80590c95010660781c9038a0104370812119660b1c67a404198be014c01d8cd90d6a1b540208681011211c40d88ccc80a7051c669803b19b212cc63b849f0392071464682f7181e048c37086b50082014c03582331851014e0a38cd305ee303c0e48c8d007633642598c77093e071409186e10d6a010437187330dca1bec0e3817702ea138417e809119e20cfc1b68ccd180e0b64238829300a6317a1b6c52518bd0cfe01d8cd9096631dc67a82bf058a02a46664091891a0e9c04883aa85ef00ec66c84b318ee32340a38cd319ea127c0e481c7038a012c17b8cdf0246))) (q (q (ReplayFast.packedGroup 6 0x192483644df8e923312248c7ad0e7d09b6279826c89031034201821288a734c46ac8069174910fe16387b888770b1c21d87da887b0b1c58b843b9482184a215c213082a14ec1f343f588fa04221e6c1ff084104966cf81251c650ece8268d6f17aa402a05cc07508121b5c64c83ad22e602e424b42e1875608741d441ad85c206b21c6c01703d9028608080a082873d547ac8f5b1d3a050c78e436d8c5a1354109436980da3672159c671056507861c881af044e441435481e103f20a4c15f865485af0d3c16b837b06190d8e14782910f520ba41b882bc86c313cc276878f036102de25080b686b7368c3898d2e86a308041638a348693040424983310f61049e0cd8126868f00545ce433f8b521f72199c1910a32122a190c4d90d7229f4378837306f60a3418341bd8a8e04c40de42498056009c124431f89a6047a179c44d023d057e179815e862f113407a430b9aca38dc2ec8dcf01ea036c40d852c85c7185c1c6860e85970b2c14642dd99160fb42068212821b066c08642d18022335c11989330c5a13542148212859301947eb42b38b1a0c2a142c2c305090aae36c8a3e854f1a845c8429588ee0cca144caa520910a163a687d082d70b040b5427984062dea0ebc1d70b9624dc01889a284e31b34728426d89da084a133c471006e0942131c5ff0c06135c5b0422f89aa103a105cdc31bb20bfc6f4409d8b3e02720f9c1a5073e00ac21541e981fe108a0f3c06d0e0902662e98098824701cc09141cd884e07320e4c3910921071e00c82aa837f123449041b3805a206209dc0750275051e1958146834b13543ce416f8a9a1c3a020c041181d033e3dd816e816f0e4c311404982e6004c02e807316b9003e007800b0022035c0678049016e2cf20b5c2c52059055622880f48093003c008804916810536032900c8283088c3ee4097812e1052092c2231cad0446111907a820f114c41840eb89820d8a02dc65f00b5039635f81bf0d9e373205fc269049502de22683a8815f357c1018fd881333c141618f1280f71b14346403780f600dc52786570bfa0bd40b5408b8a8a324a021ca910a8a2c3a01bc6570b66293c03d832d0bfa0bd42c985e90c52189c17d8c75176a15ac2ad84b90116010c05780eb05ba104401f8567013200dc8ae80e50e1e19ac1ad81410f323a6c6dc817f1e0d00de2b381fd00c602dc05f81c9006e04440928155029a14bc21881f3020e258a0a6ca67029a2f7a083c1c90a5e07cc53f8b850a16041c05982c882ab29c45f7814d8d621f0c18b412592ba29b45f58be517ba10f43428124822300dc1718581087636246ae8d811b0e1f040b686f502a502fe05f843d022225dc4ee89df13b6275434481258a5e1e9a088c43d039604944f489e302222762092c035087a16041e6843a816f159c05b80bf1392273c4e589cd138e072c092409984e2026407b81d3004601d41b080d6816f07242b3814d016e0d8465082d106d102de05b8bcb129a2f245e28bcd16ca2b4c344851102a902de2858107016e254c5e78bd3178e2da456b868502ab0d2408d872c816f1a240aa89371296249c2198349016e253c0d1c1c90a5e046c1d9415584c60b8c0188a9f087e05520a6c91914b2294c52b8a5b024a2952075ca4f0cae17f417a808b0c4e156c64980ea824b10fc088c52f04d903ae32b85b300f6293c0c5808b065a190c208814d047103965098a11122a285450b8a1b0a5e10c40e581f2817f243c481890b12120c7c48840af8cae16cc05783df0c8502be04586570bfa293c17a86270ab6324a045c6570b662a441ef8a4f0cae17f417a807b0b6631d4313863f15222ed4105856709c20bf425c82fb07e20a4c2c985e90c52022c057837504aa08b4133826f04e22b0403181b1050a04440a080d322420f8c05f853f01d6049407281a3034a041c0478e190ece385a0d2c1e91aa631bc6a841a383462c143068b2683470db408382890c1a266a072c635034a068c1a38a13122a28344f6896b006603920d2ca390c1a29720d1c581140a299c53f81c50a6e10c41364125a1b23c3c6df8ac70d2903ae07581a312f2285c516891d147a29c452b82e3038d03ae0318b2503d22f245f285811aa902fe25c81b3010e1e6407582790c8102be0458a4f0cae17f417a807b0b6631d4313863f15222ed4105856709c20bf417d83f1065a185414985930c52074c1fa8353060a050416e803f015e06cc0438125017e069422e87710ee61de43e786fb0c220b1c6ea858502f23bba0d2cdeb02fe3bc205fc0bf1f39049616286ea817f02fc75587971f3502be0578e951e123c2c4e18f0c815f0b3c057873705023cd2057c5991ea604946de408b949e195c2fe82f500f616cc63a863f15222ed42b382fb07e20cb404580af03a60fd41a981411e8502be1498375045a09bc1388ac100c60a14088814122420692045c6570c7e2a4408b8c2d0bfa293c17a8627176a31d417d85b307e201ec0f38375045e08b4133826f04e2022c031808701a60a4c89080af0901079e32b863f1522045c616856b149e01ec19685fd05ea074c1fa8305010e0b741058239052a079c01f809901ee040c0b942958cae18fc52785fd05ea0d445488c2d01a601ec19681d3060a0fd401f856f015f02bc6d3817f1c5d0a265958b3316462cc450e84bb0d0a10cc3d3427995c2) (ReplayFast.packedGroup 6 0xe4c04f84b50bc2023c09482fb08f70464833408f82ee1784266809f104a023c07a8457801e2ba2047c39301e61bfc126906702320bec047411f887a101c3488457023e19dc23d445789a61344079803302ee0e4c09485bd0bc2046485d8d891ff642d485c902f0ce207fc43c4089899a0222079c0f3087a115a260c9010b86237a25fc62b0b8623621fdc5c307f5117e2cd887e887b12a4257813504ee12bc2548135083e0ebc04f83a684ef02f413683e681e70e4c01980f320e1090e7eb853710fe176483340f3872603cc79c906b03fa127c8378671087a403a0c2c26f0f1903ce079807508ae12b425a8427026a0faa079c457062205dc0198457095a12d409a83930b7a117c2638df702ee00cc22b84ad096a04d413b85bd08be131c25f84c102ba0e4c85e80f3099e20442cf859b100e20841378185066a1e2412144c7897e0e4c13b84610ce2131a260c39302ba03cc260881b0ce2133e73e80db1b1912fe1c982771d020c841888df902ba12fc6c844c7872642ec2ec831102ba13061c98dfb1d06364c25fc0f301b6206a230d0c10ce2430a22fc39304ee234c47d845f1cf605746c5831101e637d406d882284ef09dc2f1445f8b3e166c441890104de0cd42ee86610cc9115e1c88393077f41641df84b308ad0fa603a826d07d20ddc07d445787223cda215c01b17390efe1c8906300660e4483283bf0abd0fee2e3889c877f00cc2de84af0952045c1c883b9077e10ac03a824d187e09c444e88530ce20fec7d5442b87220fbc1f582f30d02093461f8271111e202444e88530ce202c4739442185be0bcc37f43338ce2208a0d6c64901b6208208cc11911ea23242c0887682330464437857d10e504662c1857f118900ce08c8177035a00cc25784f90117259c0458934806706b408c81770abe02f401982130a760b762a28966806706b42af835f066602f40bb8119099e1334269816300922d2c2f0839301ea0b741ee88c51072206c0198d910c2e363a16ec393216e39e46f98d8901b60b72024c027003201221eec32107ba176430b90be87bb431430b90b486bf02f4015807505be109c68585ab039a14ec49984210fca03ea199c119035a157c6848177072602f42f088f50666084c2a185450a8e12d446e88ff10ca170c73e8f6103363ed2199c39302ee157c05e81191a12178447a8321093e133c26684d3095a1a44464883d06660c443f280f5103e00cc6c585d91b110cce1c990c5216a3d847fe855720650c8686090c70bb242e216ec8150bde17ac4058965104106b627881ad037f18f40458642835b13c41c983910a42147436083e715fa0ebc33b905882df04d424486dd0eae0ea208cc11902de048c0d68545017a0ed421587b282df06b42a2817707220e4c85083b9077e428c335816f213e0dd41af85d90bc6115c1388896823313e404881ad037e12fc03a8ca1023201cc2308333072212cc1268dbb1e163a7413885a8823306b42a28391022e093468a866b04e20dcc443885314fa046441441bf89f21f2c00881be835b0b740d684f900e606fe1dc83ee835b0b740d683b90db906b616e84f9012218f432c86450bd205dc1c88415089211342258c8b002201d43e585fb0bea12cc138824d0642202444b8829110a222c44c8033035902462b081bf07ba0242091c01d02450b7616e842b169e157a215c3b9095a134c26684cf0ab615ac2a584f50fca19dc1d3800707de10ac07dc68101f62cf41ba8afe88570e4c1268715062e023a16ec17705ba15642ae854308be0e14215445f85ba12d42a385430a7615742ac839308be0e1416f847b076a0efc1268009002219dc190804916ba023e6b98ee11ca63ce40a5808e88bf0b7429d864485bb0b74216c55f026b101c09a439784020daa16ec2dd07ce18f420f865904250b761c8839309e2084c05e905882ef0ff40bb839705ba00dc54884f909e2217a1cbc1770ade151424083970dba13e457e808b083e04bc32142dd8ade0ff41c8839305ba1204257905885bb0b742e98177085a1b7427c841f025e18f2216c3fd09310b760bb83fd07220e4c57e905882ef15bc1cb84af09020b741f3826d085a117c2598d0b187e16f41fe859307220ed4138824d113a2234429888b11221a0c29c81c5098205da1fdc19b1ce50b762b78397095e0b7400884b30902342c61f85bd0c260ff42c98391083e0ebc1f2821309fa122c31085e509ce0fec8578f571ce6131c85644e7872242cc8588f5d1cee131e30b819b10c90fee1c883fb0ce2418a1fdc39111a621a446588f311fe10dc0e284e70d0e131c1fd45e587223ebc7d88fab0bca3eb216ec48105ba18541f5439787260ff41cb4615883e09b2309c61307fa0e4485446138c2a184c1fe839109663d52309c6130c2b0ff486c4613822e16f41fe856f072212bc2408d0b187e429c8558e710e523ea2308c2bb11110fee35583fa8bcb19c430b862111fd0ff60d48409017a0ff464c83e700120ebc33645d38a76150c1f345cb8722301c3e582bb0d4a215a2dac711042516a60bf88468adf152c26684cf08120e9a2b3c39320b1157e1c98397872241620bbc177072d152e1c883930952416229ecd0b0a2a0b7a210c02d084e06cc20083c1095a084a1e6c53d08420f3410290288a7f394c2658f8c864b0a44192828c8a6f088c6ee4511a0e2)) (q (ReplayFast.packedGroup 6 0x60619581808493181c08d843709490216222844f0109072e04781cb049216742d088cc8493023c468859f11ed07a617f8280839f223444d859b112d072e047888108be21f20a8c2d10e69035e0a8808f01a6023c68580d70726054a0d6ce451a72080c73c41a5842e0ec45ab41a398e602142f14153a01e091c72941518666023c685413581fe1a6206bc0d70722417a08fcc310233004465240e3891209b410983ed0ba60ef206bc1ad011e034e069848507a60e9a069c0bd04ee09b421285b48177146c3c740ab812e189c1bd82f519e5025e300842d0bf9023e05d808f026a02ac23184f30362069404b80b380560f0204bc0b3072209c4055808f017604d4642846309e606c40d28101012e00fc05983910726223c4498853111614cc25e8431018a02c4404844d04da0cbc26b88291132046c17384a30f0e1e1437b876102a60f24017857d0ae2225a062c3911cee39cc3338e750ce22272055c0970176023c09a803f01660e4405586a505760e4413888888157025c05d808f026a00fc05980ab00ea035c06880d30052031206bc075012e02ec22680e30056035a071c0ab012e02ec0478135007e02cc0628117036e06d407184b905760e441c986a5111222d445c852f09461e143a2841d0b9e19a446040c587221e7c15d86a51112230445a88b90696173c297841d0e861ff48a781cf0c0e229c45f835905de0b4a04bc1cb0176023c09a803f01660e440a884f30d96025c2b584490896113420283c10056047c1e786270232429c6c38e711be2036c0f44097826a023c05d839102a213cc28a83e3039600fc059826d09720934055802b0782456c26d84dd036211ac07f80fb0d02186413585ed018a025c12586a505760ce442588b7116a22e445f882d1176215c28584330d0e068a0e5c135049211240e540e384da038a124c08f01760832062c0c516a1083601383c083970f64136815185be093209ec02b21f104d61c880b30acd047e1348248816702ec04783930816102420085e1023e0e7c1e0800d004e00ac01683ef01ea04f40598135081e150427b815103d2083447d81cb09a508361c98321098e0834470867108c2176485d420d8b8602c443441e99026206c2e1882282a30e4c6fb8e7d1f6a3d8426781e881670f0400683ef027a009c01580f50bc2156c24784d708f60e4c1269067041a06b417d84bf07ba236c0598896827b1214136411f8176023c260811f09e6119a08fc08f0176102c260813d07aa0e8415784010812047c0a842af85be150422b41518a4e17841c9906701ea09340d682fb055e15042a6815085f70e4c72942af87260c540e5c8db10c202c440d41ad872641aa0a8c8f311ce23b447088fb104613fc25d84350d120fec0e5841a823f023c05d813d07420f54260840108120e4c2f08407081619bc1d2854105be419c07a830b07de004408f83310c8a259c32d8353004a0c1a08fc66f07aa18f408f81510d1e0abc301411f8cde047c2fe84b505f606b21d2c08f017604f41d083d50816115c04780bb098219bc2a784f7027a0f542ad840108120e4c2f084070816419c07a830b074a047c198c1a10cca0cc43b643a587260e94269411f8726047c41084cf1bed0e9627384d111aa0e9440a44d189ce142425d84d0874b072c058885910c2142425d83a489cf205c46b80b110b9134627388db1026072c26844e789ce206c40181c50749139e0e580b109a22182269ce7d1d0619c474044d187260c841d288d70c1a181c4548b6111b90e9634184330749131e73d85d91cf104f609e83c0898304d418783c1000e3022216c3310cc90efe136848508d50ef6008846e874b14d42e1841a8717123423341e98336200a05dc3df011e109405d81e9061e0efc09a4333872209c20c3c027084e10941f083df082212041ec842308ce002c26c8a7681c7084c28d84668177109421680bb0c52109c21283930722038c8518e6f204e091c8528671049a199c44e40e38ac602ec3148427084a0f842208417081610241878cff01c603d4001869119a2123c2df8186841b206c407857d103d061e0d686290726199c1c581871be6362485c80db0665061e08c81fd030d06b61c990bd1b1a43146fb81ad1cf9061e31483930716061c81b9035041a40c21c5c3931cfe39ec1068e80830f0e4c2bb824716f61c7c3b285d70baa1182071c0e302c6136409481870ebd02ee213842507c20f7c220808f03d2102c204830f026a0efc1c583a50d22038c001c41700060e4c67f830b1cf237cc85a902f1b123fec12380db03fe02ea185c21701ea13041c980f5042e0c2c6c58e7b20620ef46fa44c1872636348198df71cfa0ef606d820310090c2e0018393061617644ac8872874b0e2c0f483e1074a0ef400944bf91fe22642e288f488f70e4c335837306ea086c23d438b811e0f7c0f48425061e04d41df84070812058c67f84d7091e12d44b3866b06e20d541c544b58726430c86490bb219a2efc86543bf890a058c23441e987220f841ef808f077e157c25a81e908c6109c212839108ce06ec26b84d905aa09344498853113220a4443811b0c163d6a25ac42704e10efe04783df084a1104109851b08ce157a17dc62b097e23ba08fc4c111ed023e1c98391011e0efa04fc6710875023e20083b50816047c1d2851b02ee1334109854701e6) (ReplayFast.packedGroup 6 0x17432a8261057e016602c81f8824f13e40508463180e133424f87bd00ce00340048101103a1eec15b83b9076a12bc3d483e7019e0c0c24084930bf604bc32a844d057e017417b8b67024e0492216c2c304fd10760138346883701b41a643cf8b1a0f3a045c7cb194a13e4257808a883307fc207c05916f5049e12383531e76049c83b408b811614740df419f858e067a202c0651f150ffe162830687f7075439b43e385820d2a1eed12304750f6e87781ae80b307543914003800601621e8c0030a7d0cfe001833e8567000c159434580060d12171c00305c5032e00180ca8557000c15543cf80061f221e5c0030b590136001804c8793000c1ff43bd80061a6a1dbc003104d0ebe001882a812b000c04a43a780061d8a1d2c0030ae90e8e00185ae8743000c34940ad800602b20f3c00303cd0e7e00183ca8003000c0004393800616521c8c0030b450e3e00187b686db000c5b8427f800609fa1acc0030b150a0e001828286af000c38e4353800611e20cfc003033d0d3e0018b96869b000c296434b80062e3a19dc00309950ce600186f28667000c1d143318006120a191c003071d0c860018672862b000c1a6431380060cea12ec00304b90c06001830080a3000c028430b8006325a172c00305c90a1e001828684cb000c132423b800608ea113c003044d08960018224835f000c0d741838006060a096c003025900160018004809f000c02740478006011a07cc00301f10c1e001874685f7000c88a42f588e211cc01b8f9485df11c459642eb840606b2173c0030c5d075600181d485a7040407f82d485a30c941868373057909de0408f9c84d7191c20c4269858e06b212ac2010359093e0ff81ac849711c401b4249851e0a3413182fd0c8e18ca064c003019219241f887c50be5090e14c8a36845f12841638a0322822c5a0a0c0030db205020e7c00305861a4c0ea82930e46281c0f741cb8b8216220e2cbad1a1a2bea0d6c0030e11041600183f90209069e00181ff025a06bc86d910503f22e1c0ca4147855a289c16c8263069e051c31c8663061903362a080cc834b000c2624193800617c20c6c0030d4644620bbc1930e922f520aac13701bd04ae1e38a46823f13bc24540f587da322c5a440f3882a123424284b712cd020e220808280bb063402e40eb8586397206bc0030d91031e17f8e26818b000c5b9408f825604fa03fc065026e020484940358006111a019c00306020edc12e40319fae0adc78c4003811e342c07580bd02ee000c18880f4800703ac188808f00060e4c01880f3049a035c0758177042e2d5c3d188970f12224c0198887111e202405e80c507ce08bc44e83fb0c1a133c6fe403182ee0e4c06280d700fe0934404886b02aa047a001c0eb02ee000c04781a48007093403f80eb02ee023c05e8393018a035c404886b0622031c0188035000620a444581a909b2070a0bbc0eb011e05720aac31101d500ce04780eb02ba03ac047817716ae0c440aa803300fd05de12680eb018a035c1c98311017a085c07a886b1012047e0d680c701b6375c1018df2818f35b46c482011ac901fe07581890726031406b808f0f122f0c3268c1b049a08dc1898ebd10d6202444b8899105215fc0188d88806703ac019839101ae023c1ab82eb02ba223440484390436085c12a826f03b61e243b6887b1a1e01fc3b4889a80670e4c1c880c501ae023c01980c7023e0f9c1f5824d09e20024039888d1122223c449842f0a5e12ec1d68d051a0e3e9c6f7824b02fe0644423411f818e031404780eb0f120c440d48cff047a0e4c835824320d103ae1c98391018a4162063c24d018a023c06383eb0c5a107c21280d706da222c1f683db09ae226408f831101d6436208fc0d7072603ac6f98fb3032216a477d40eb81ae15f42c1889701d221aa063c03307260e4406280d7001a01cc063851309ee0f941e0824d09aa084c1e883d708a239bc6c286f91bdd031e0398011001a002404780330c5203141f3841f084a031c27e851d0a3e093406b808f0726223444d8893112a211c29484eb06461c9c3f586530b2616840e58a6910f5031e06b808f07220e4c10984d90d6604ac09f824d1cde3e9c429819b1ea503160478d0b018a00cc08f40c5818e09340628d0f011e034c07582d90caa0cac1a7830c818f023c069824d01d6035c1268393011e031444d80c7083e10941dc8893111a14343428463190a0f94136885306da12e426b84d9038a14cc333888b113220a4124889c81d7035c1c886a50c21031e063808f01ae093444d80d3011e035c446839102ee225c075887b0b4241720bbc08f01ae22341c8859b20b903ae13985e2818f023c0bb83eb001a069c1e040c5811e031c6858afd01a6035c07583eb00e616c40bb826b018a072c438824f066a223443d859f112d072e06b808f03961ed40e740c5811e2bf406384f31a1603ac1f580730b6212cc61f826901a6035c02a824d018a223c058880884d70e4482e426981ae093442940eb811e031c57e80d30722107c13684a903621a94075424b87220e4c283847e81d7023c57e80c7083e09b468584a90362035c15d824d1111031e0478afd01a6035c1c88c070d4a0aec45b88891166342c1f383ed0ca210942a48011018e2d444608469101a172c341853901e60ebc43688b1006a03aa025c01d0095)))) (q (q (q (ReplayFast.packedGroup 6 0x28bc7cb405786a63e3a011c0690009007602b8455015e0074011405788aa02bc01180551fba024c7ea402388aa02bc0928063015e015c02a813d05be13dc29e84271a1601d401181270d0202cc07880e1082a00dc36f8fdf1e323f643be8fe080c702bc09280af00c604f602a8fd5155e342c1f880551fb215ec6af4063815e01d40148d0b084e0b7c27084f7024e02cc24f84ad05e6117421080d10ee206d40de824521b62a64031412787b2096a065c66d075a19748bc40af80ae02bc18880ca815f015c02a80af1c6a3fd408f82c31ff102be02a8fdd024e019402a8e33083a02bc05f412b80aa3f52093c057019701540658fdc822301ac0368d9a819738cc6e5827f05863f82061c06b0699015e02b80c300aa04947ea409380ca2c54879802b1a16109c208809321f209147ec8d5f02563f6a061c0551fae015403a84270ece3ae202bc0551c66015c02a80c31fce3fb47f481111fca24cc3ec841701963faa088cfed00ca10746b0873f017d030e02b80551fae01b402a859905ca1c8c37180c300ca03f41888f1d03361f9c7fc40c39fb210747ee82791abd015e02b80551fad015e06180551c66016c2cc8723049a01546e58fd91fba3ae47ea8247017e09e40bf80bd03fa357c00c83d502d206241d48fdb0bc2015c2ec8a30818701547eb80551fa6016c02a823b0db607543918065072a38cc06186df1b963f7475c827f170e4442061c0551b9601541ca8fd91fba3ae413c84751abe14040618fda81df01cc07783eb07de13dc1bb40ef80e610a41c383770d81012e07f837e803b01cc00e840b1266059c328804b02a103ae2c68de281b30b0c1d040c184022742044c4010a36102427c8089002203ca044c4f90182329416e8088817f01b42074061804e12b40ab808e80bf02fc2138d0b00e603643b3837880ab0154039838500c20c4402f802b1a16109c16f841109c202fc10b82f701b2418c82f905d128e416c209867d033a3cda06cc3f10056156c03290f3012604f43408245095a0f041e18bf707320afc5428754817f109c2ad841d07b2049a02fc31101b2019420e82f700be41d472c806d017d017e17b805f1caa34dc72e83c704ba071472b869d1cb5017e036814300bd036682f8e510286416a02ac06100aa03ac09282df09ee138468583f10a7a109c03a82f701de03640358ddf1bc604446ed412585be13dc29e84271a1600ac1af830f078104466748c6f078e3794238825d006e3782077c2df09c2342c1f8842700ea35d46998d79029e35dc09d8d7109ca31bc1258d7a81b30fc4015859905ca001439186b70eba07dc12280d101b2113407d8213095a0f041e183d3007a0e646b840eb80c2015402d805f05ee03ac2cc83450e2e1c8c14981df03f20afc0778d371cba04943e987df051a393a077c11103761f7c14640eb80b60bdc02f80bf8b321c8c5c881f904e203bc0dd80eb1c9d017e6ba8e55083241d202ac061004e015403a8d0b084e14f416f83f109c213dc05f821307b20f040e6849f06be105401b869700d6376c3b58de480ab018402d805502ba05a41f8805f040204446cf8e59029e395a088c201028616646f1811116fd017e02d816920ea0d34839405580b6018402a8271054e416a02ac05b00c2015402f82010376393c72e836b1c0106ee10081430b32421482887231641017e72a8ddf20ee4134216907480ab016c03081f500c2085401380550375016e035806d1b3d015623a8ac7000a1d74507839d073600241f883c300aa017c0fe80ee80ab01542db805b0b6508567718ee7028638020fac20101df019407741bb88ea377c28190728187030c2ac84f1161d030e32b8037004e125442f856b0ab60f6458783c107be23a411b85b28097030c025411987ba116a077c599068a1c8c14981f9057e0a3203ec3c704b9018608c8371037607d4833825f20d60d6c213853d05be13dc030807d15d20fc41008ddd029e41a4204802080fb0b7c27b853d07e202fc03e84151bba416413383f280c300ac00580fd0d02113407d821301de0f641e0831f00c208541b98be10ea107d60dd906706220e140fa825fa0d6342c1ad41f5a0d610441f882010ab60d6c015842705be097c1c590f3012604f43408245095a0f041e18bf7057e07d4391871b056a1ab41cc87ef21410e2e07e906f1dc23ce482c843f1ae5097e213802b002a107412f895686e301d4833906b06b7050c72941bba09604c6833820120de0dac77040bf804e109c1eb844d01661bfc34080d1026206d405f8062829f088c2ec858d029d050e0368352824f2f5c48b411f80da063208cc127023e1b7461883b90231047e08f84f9011600441f78c8b02860ee421280bb08cd022e652808b095e12a4240414387e2047c18184f9056e0b5416f83ef19160ee42128467037611c4316849d09b203cc0c3821706b6050c1e6879886b7065c1a4806b0d160d6a181c4f9070a155426486510ab60c0a08fc4f9056e0b7c048837107120024006801100ce32943e5811f076a12bc238821307720f9c1f8844d00ba0014172875d21b60e7413883cd03ed0e2627c837107de322c1dc842507110dc62548a28869301b40cb409181220e2a181c66b06e20d5433d412789f204043de8463180e00240068067099a049c15b83b9076a12bc1f380cf090204bc1a4844d0bf6) (ReplayFast.packedGroup 6 0x114449f42d9803a0b5c7ee81178b22045a08dc0c501ca00747f14117858e045c08082470ce2446421d871f093e451423181b109c218dc17e828f0d7209344d4811b154d03960628f6d018a018c16c8fd101ca3f2a16cc10106fe1f2c652806708e20ee47e387530db907867dd8fbf0b1a02ca090cf99023e421a062c0c50242050e842907702863e5a090c0c5203103767b38f6902863c52062c063029e04840a78303018a018c16c8c8501ba41d479d83a5057e04d206ec063190a040410081e10b223cfc259802d056e03c409a813f0362037415f832f08e20f942ed826d07820f5c6bc40c580c627bc79284b3005a0adc0d8847101e2031406e83c307ca0f0216cd079210e406c0a18f9885af16f429186668243045c08082d9061e03cc163907505ae0482187c9ef044e0cec7bc42d9822e040483c901b06a20b5e149828d05ae0b62181c14f04e24194806905f20b62e442c883ca85eb1384028414f80c604041bf87cb194a058c27c8009001a019c238849f095212bc25983b9076a033c36e812f07e2113402e8197029d0bce163811e81070fec66e40638106018c72740f18016002407842dd848e164406b406381064144031808305b90b8e079905485a70b4c7d242dd801600241bf90570b22089c19d8f888107020c16e8e5881e303c421142dd8106018c005800905ba108c79f80f189e613b400580070966023c197826d06ce008420f80f085bb020c03182e30016002416e82b91f250b8e041903f05c602547bc42e380c6002c004808305bb0dfc8434083810638cc041806305ba002c004837f05c63a4c2c881af1d0a44141008a3f1c190b8e005800905c6108c270805105fe38b41cb8dfe85c7002c004837f1d0e0e5c70742dd9c960b8c005800908460b7471242e3801600241bf8e4c82b3164472f408380c6020c0ac800b00120dfc17190090b22089c1998f7685c7002c004837f05860e947f141599f9e0564005800908460b747b64159801600241bf8fd08107020c00e824702b216441d280d7044e0b0c10083331f6d020e03190190106002c004842309c2014417f8f7885bb138417f80508107002c004837f02b1018e031808320a10a8603681d50e460b1c15090988107018c72780631fa6018c041905705ba091c2c882e301ae08047cf42e38b220d3a16ed05701ca3dea169c06d06a6426a168c2c30749025603682ff0129018e04180631cb2421c80a8f9300da0bfc11d90fd19ba421215cc06d05fe0a0a122c06d05ca436c50090ce83d30a5c0f440c78b22031c1b640638106018c72f85911c82389c1228e5c80c70ae42c882270d520b44199806285a30ccc7bc42b9810605667cc908b20360b0c08f41518b220ffa079c2c7074903962c880878676089a041c45500be007427c82b702a200441f78c8b1862070421283b907120b4c23382b908e218b404180f3032213640c38087159236dc78b8f0506723cc2043c2170f321bbc04383790ae603940bf849082a313e415b801d0f9632941bf8471095212bc0df800d00ce04bc20f83e707e21124226805d042e05640cb815084eb0b5c13a42a782020d8a13ac2d1051904a607b838304ea29f4094429f85363f3214cceb705323b5a13bd08f1f36423480e82c7148505ae0b5819b1535097e17f830684b70b0c125c1ad14a20692053c2c3014d091617f82fa84870f2c573423f858e0baa10ac32f093904ce1908133071d05260f7814903e1024e0498f3e81b303645908133852604ca0fbc32103fa07bc149838e83eb3cec79f8d4f048e05da0ebc5a7030507167358e911a7a090c71f41c39efe0d347c041bd9c3a3a2c74482c5037719c4171400388fa000a0dad04307ee41120a3c101028d05be242816e81c7121407140618ab60182024c3d50091068e2048b9e833f32ec0d1419d8a7616ea0c4c4090b71059e28c819082c7076c00e41578886070a029c47700a505461268d6b04e2075a0a7cf291ad60e4c767413d83aa0eda095c1d50e462c5c83740f187ae0f02077c08120b1038601b88e908e21d4a06fc475077502ce1e59118815f11c40b14093945e3d0a03dc01501bd015e5c3834480ab0a7c5c44031886e01ea00ec05700be015c27c82df003a01547b7401d80ae00c400e808989f200440058c3107de02242038467047e0eaa018c05500ae13e4088828721de00740088c3107de0fc4095839d08e20ee4233401d80ae13e402a801d08de38cc018849f033e3f8202bc055003a3f5a02ac05700aa024627c82de80af015c02a805f80e60e241814055803a01547c6405780aa389c02a8057003a017c7c68dc3012601a427c8f8b1e0e02441608a650741024e27c80ff08de11b41bf8f8b095612c4004816e80af015c02a805f1e0e3e4c6e180931c4d017e02a801d1f1a13e47c98e271f12091c23184a9095e0ee47c786dd171612042fb4057803a015402b827b00be03fc13b405f80be3e3202bc055003a015a02fc4f921b900fe01f86dd095612c424040579f123e3427c8bd8803b00747b78057062200747c58057015e017c07740af803a015c0578e271f263e2c1238065083a356c1e78f90815f389c7c5806505ea3e4c20e82471ab605dc7c7405780ae00747b7405780ae049402b8075003a109c7c587671d51024e160827e80af00746e1801d1c4e01a402b8f9280c7)) (q (ReplayFast.packedGroup 6 0x402c021c0431e7e010c7a18f2500be0b0c79d8f4101123d1404881ba8087010c001802b20be4054842907500be420c24d85e71fba35e400b842715d2342c16f84650105010e044804320323e5c8458591009d010e02f8089058a02440218f8f1f2a06ec7cc40918006109c03a802b04a6022e1f582df0c32100c279826d01f612a453c40898122000a031c20f0719017e001802b00ea109c16f853d07d60e242798681089a09b4254848707820f6426d80fb0c32025a027c2c104bd010e16283ff044a0bfc87e90890a4a3bb2001c063009e04040788c8500be010c0018f928087000c71380031e0e010c0278003190a3e6416b8f79022e3e5a001c04f190a03c408080630006017e259802d056e04fc0d8814709da0852001c0031cb2000c79f800300be01b40ea8723202a421483a89491af1017e0018f3f009e010c0018063020210748438017105e0cec3eb819b00da40546f1908520ea420c773817f058e185c1d180f90c62183a001c0031c26013c00180f100be390472e8e511caa34dc21f8e0080bf010c02780030202107402d813d1cbd000e001806d008604f47a240038006017c08f82c7017e41dc1018d7c80bf010c18740038086013c03180f10202009c20e8101002e20bc02f859101120afc146832505220a4c152830d02b60dd426181fd05ba40448069019202e000c7654089874a164480890190376405a02fc06d04ca1bec02f82fd05220afc0c6901a80bf066c03681750c1237a2021c04f0202010c045404f809e389c0278e59009e017c07f802d09663294031842b0112390c7368da10b2201ac18582268113013c02f80ff005a12cc65280630856016c72f859105fe0c1c11282bf0dfa04d40cc817b09c20ada02fc05f009e389a02fc04f00c6017c21e80d3081610242038089015602647338da10186399204cc0991c92387c50c813281331c0c0628e5500b602641a681bc818b36a40618e8e80bf017c0278e4e80bf013c72c804f00be0bfc2c880c51c420bec70840c585fe05440638e4a80bf013c72f804f00be13e402d80430116004461883ef07e20ee42338e410e82394204cc34d1d19013e031804f087a034c062840b0812022407280991f023efc7d08f111f72163c1de409981ca013c062811101323e8c7bd80f31e110266072804f018a034c04c8409081603740c681c28223039402780c5087a034c20580891f4a3e1c6e4809904fd0396027843d01a6102c04480c501ca421c828806d05fe40541418f3e81cb013c21e80d30816022415d824d018a0b5408880e520160b8c79a40e585fe04840fd82c101c9048680c8f2505fe066c1628671156208a45cd4111809e031421e80d30816022482b901b1e8a0b040904083878213cc093404f8106013c7c48f791f323e5c1688f928107013c041806d012b415c09e9050810701b40278083210a04f48454083812a00b403180ff0856013c03681110106405480d82f5056d044617f820b203610b48434095809e0aec04a82d51e6a0934072cf251e863cfc7a282c3048e0bfc5a94095812a3e5c027809520aa01b40ea872320320ae457390d0812b013c04a8f791f3203cc7c94095809e01b40ea8723012a402c08a87da812b0b1404a8121203503760348dc2809f017c27c82b70086013c045801107da0fbc64583f10772119c238862d082a061c79b81f501c9013e06e84f900be010c045801107da0fbc64583f1082e0ee423384710c5a10540c3804f01ca41dc088834905823e8a027c271009e3eba06ec4f9056e017c16a804303720374045801107da0fbc64583f10772119c238862d082a061c07282c702220d2439e81968223176c1a4845281cb065c04dc0691ba5022e27c8ca50116026a06ec24d04e209dc0b58f8a808713e402f8063071200240088ca50f96010c0df85fb03de2b0c0f840b380d200d2058c009039d018e03180b3087a034c06280f101760fc42058409080e0b540448217015616fc05880e501ba24f40e28e2081cb38f47118e3b02220d3206ec845035a2d9c58485970f0102c67258e3101623922059c06301ca037406980c501e2007420489f501663c8480282431fdd02ce00e80b31e363c8c1688f1e816700744fa82c701663dcc80382b91fd9046e10180be81bb039403180c5028602ec0698407081203c421e81630156046c06e8f4b1e923d447a382470565037616180dd074a3cfa06ec16301b9046e08d814f01e60a847d0414f82c60b4c84e40bb81a610f405e801907aa08341d584250175046e08d80f3057209841428fbc82370b1c0b181e105e60912072c06301ca03c605e843d06c2118a072c0e51f9e0394031843d01a6031420580891f8a3f447b680951e2d039603180e501a610247c2903b083640fa072c063087a034c1f8840b0812101c04480c501ca02ac05840e59f02410481280951e5d02c607290fd016240846ea902304460c02058c0b11e663c1479683c91e61039618a89910449031621e80bd01fe0efc15b40ab891a05941e980aa81631fa40da8f82811302246524063816238cc03180b1018a039472c81010b22069c7138d37004e0d1c02d803481cb02c40a78e5e818b3904058c0c51fc203147ee8063190a0314072811b05b2007416b8101048e19c478c84b3005a0adc078813f049a004c1978aa707ca09b45ba83c10162) (ReplayFast.packedGroup 6 0x68c82c41b38776042401a84e10a09041e08385c8836304242fc83ba8343003c06ec1b101b906363b68c1b04de2c441bd821a83170ea48bc83ac830b158c26b8665031503de0138017017a0f5407287e505c2071c26c820901ed049e1528cc88227007c4ba82ad0eda044c2ff81a102ba01c6156801f02920dcc1a08071184d03be3b6818518350366324858f0d4e06ba041c1f50155018e0e9823100c501c6186837b061a0aa40f9404180e243b2000c02b000205a4072805b01b2050c01a403183660d92000c02b004e005c0008ddb1bc602040b980131b3e019c0c682c31bcd00060158003005e010400b81bb036e06d40778031128e1dd40508475000100c600b8127006238040418eea8063000c133801701de00bc020800183ee00143bc875d08b6116429481c300020b0c831907719ee3e5c0cb839b078a138c01841c3839e3972093c00315d2109c16f8d0b020613dc0938481095a0832077c0ef02e6083a0ddc02b0006009c00b81b70f1603440b9801302b2019c00082c3042906de0158003002e00d40dac0f902672ab46ed40f980b605cc0328ddd00d63e32068c18700ca1e2a01ec1bb1e6d00ae0158d6f005600f40688d711a66007c0928d7d036a34da068c003005634cc068806b1ab50346015803d1ae234cc00f81331a9e003c69b8001058635f2007cae9001e06dc5fc82de81731dd401a40a79bd201a472f409995be379204acde900d63e62015c02b007a02548248dd9013201a40928e4e813300f4015809520920754391812501f10256015803d012a0264092805a8133007c0ea81cf0e4604940e140959bb62ab40ea8723045100ae01e802b2092376400f8095040601a403589fb1c9e2ba48268a9d047e3e5a015c0990172019c0eb81110056379c16182eb1bbd00ae05c8067017a007c10c80a71962016c01584270dfe03441ae861a843301ac7cb40b9803e07540e787230432000c05c81c281333b7c6ed90650006416404c8f8a8453416c3e990628433044401a4215a1163bac04c8f968407019c0ebc409053902c6004800b06fd00f601e8d6f007a000c6b98d451a6635e46be80a1058609fc69b40a180ea2bba01ec0b11dba3764001904b08ea41448268203078e2bac01e80a103ad02c600180b11b6237746f384750586176c6ef40b1842a02c4033806900d63aa423a8767141e109c3548e550fa6070a058c1d50e4602c477187d31dd502c6002847515d6283c0589076842b000c837820f20ce0b0c35e420fa0d641bc2168e5284173b8405a8e9a807b080c01e41fb89c20fc41f341f58db644420f9c37d064e292a0f0c05b0069027e8318f3720ca027c82f41d1a0e2394c16e906a839b00b421541cb805a3d02049c0931c2507166ed80691ca1070e83b8d7d1cba09e484241bf869a417a0dec58d0646176435687af0b4a161c3238bf48377019479c41b980b607520dac2c3036903e607c8e4e81b30b9486d80d8836b01a400040f9822a0eca064c31305ba1c940fe81ef03da0a4c10f80c881bb02f407c405b81ba016a076c07101d9012605e804881bb01b406e407f800601fa040c003010106c621482ae82af13540ab409f8942027a0d6c7830ef22b520d1c58f0209067e0d481a3033e02141be861c830f417c2c8906482f701b47c540fb81f63e4a0a1d07f0b1a4212042d121010a050a0acc1591cb105e614b8ede80f301b403c417794c2396202dc05b1c4d05d66f485911bc501e60348dc4807b0f1c35d82b5007a01e4662416f80d237720b5c5df1e7d0486090905082cf422c2c8908482cb42242c890828223094c088415b87b633120a8c13720b1053e4e9828a828f0cdc19481670c85014e270805281eb098c31c80f48287062411b9120827f262483540eb81d6378209ecd770b1a35e209ccf930b1a3e4209ac0871fe904a6043900680a30bf4835805120dd04862c8905680fb081403e411f810e3f7208bc139049104463ff907a81f716447cc40f3846216da043c00301e2021a06fc33b0a55030e16384a101e634aa043cfd7013a030c71980871edd030e04e8eb91fc63dbc27480c301be3f52061c3110276372c0618fda81f300ac213807501ca0c4407d400f884e0394188800e81e72bc42a940f1803a3f0a072c3d50fca02f40e640e388e60412063c069018d035e1648fd481a701d487540c781b62ec417240c5881230c457e80e3001215740b7409985fe026205dc4e902f102ae035823a814305dc3d581ca813b3f8c2c88fdc813313a40264091857e024204bc2c50611022610283c70f4a331401e8589013a0c7410c405d80320f54013848f00ba11340944083858600060008a510741017e001900e80874164001c04301fe12cc001802b00be109c68583c103e611aa02fc0430966000c015842705be020c685404f809e402a021c04301e2017c0218101000600ac04b89eb0112000c02181010132025e02f80430006028404b4089811212bc2548101000600ac03a842715d20fa4340844d03a102260018463036213b468585650112105204cc01715d1025e0808275054d022600180750111024626f89448117080c06b4089800600ac213808a809f0a6414b829e8087010c001802b00ea109c05e80bb05be0c4427980fa8087010c79a804320a2013c021904d20aa0b1c02f9053011202440dd9056809f))) (q (q (ReplayFast.packedGroup 6 0x174015807100c60dd40138169002e000c32b803700fe31640be84f103ca12541ec879080e302a40098003024201c2054c01300ba00ac0b4904880ff2a441aa8c7e80c7005c056806280e301c4825405d8176004c02e89fb0056005c05c8183072202a403f80c680bb020c009802b006302f40ae87e507aa0394018805c818f05cc72740bf802635ba031c2310562018a05dc013000102e60098dd8815b084450540838026000c0418edd00020c4476f8081039a082a041c0830006004c0008311015a41848368081016a072c21540ad8106004c000808d0622000c12880ad010210ac01680b9016a24940d940b9827e0f8c79c40ad8536000c4a3905903260d2c14a860b20c5020e009800320a6412c23b8083011a27ec18881b12091020e00990530006412c23b90511bb200ac00b80f7209201945748e4f1f1202fc52880828153004c824404d805a2492021c07f21e5004e0018013009a010c020c2ad0082096400480110049010e0268043011b06ac05640438026023402680030086005c09380a9017609440da80b91e6e41847c58edf1bb6417c055817f02321b6c89184e1021e1fb416f811d04fe394205dc013009a010c0548017011a000c128905901f237747c68ee11e72020c14981ef03fa04aa021c0bb011a000c1288043018e019c02d84270aa1031e04680130176000c128804300ca0134002819707e2283c08c800909c201ec3dd83e7046203cc07481ec8177010c046800304a235cc6ee8f8d00d607248334043811a0134009800304f6010c1288d7120c23e2c76f81331bb606b43e3817f0106138436d810f0526052c1448f370f760a3404882bf04622d6402c4043811a010a05cc0651502018c04f87ba812303f404840a9824e03f401d8a8100c5027e270811881230a94165408d80260134001801f08121f7c0c5807b22e619743dd8231031101ee152834105190136009800304f601ec048808d001625d40fe809900ca251c026409982a241a2048c2ad02461db460d80ef1586053a046c2ad0ad20094513828f0856002407a407b8006026404f825100f61dd476f8eeb1dd23b94771857900ca02340718e9b1a8a0bb46d8407b8026027c00182510932026405481430272251c50f806501422a04126817700da04345758925027a0bb40c7807b01d6091c04840a98776138416f80a881673e2c1a78e50815300d40d9817b1ca1027e00980990006029407b812500b6063414980b900b60a1c01a86d5027204f450f80eb02ee444408d847721050266001813f20d23e3404c825120b204146ee834f00361f8472940998306000c7c680a5073e3772048c17f145501ee83d905f1f26140c6f1407188ea06ca026c065051209a4831403b860a0b343a7401380260ab4001803b002e00944ba81f1002207f410f8071035601040da81d504ca1c8c36186fb03f20afc61382fd00f601947708f8d1bba013428790e680f7376c82c8edf20ca02ec7c54071802600ec00b8025000601c4032813720d101c600982ad0076005c0f8821f12ea07f4038905d20b606f482f40718226004a01dc013055a000c01d80d500e201ec0328a2700ca0a3c17e82bf04c6191c04880991dda3b9c771859105d5026623a85db1bbe41e483a859104fe2c340598e54812335fc0518d791afa0894338811680f741c46b9906b0b22419c0ad808b07e2342c0a9407180260ab406a8003008215a482c8ddb00f614f416f819d09f5010600f87df004900ee00982ad0076006c4ba81f1138a0be40a4403b8026010401d8065144e0ab4147826303020cac1208185015100ee020803b0025010600980710082417203dd05f1ca209c413f861f013d010609981be8077000c6b990691bba04dc1fc90670122289a009c041002601cc01d80990356044400182510776031c032807a818f41942748405083900ee009803b015b006c2b680ac807700ec08880030132094400980410362000c088809903061ddc11386a904a2010482e906120ca417c72886d101b244642028b868077000c088809904a200ec02040b389c20b7a04cc0a5002701040018099033e126412880c7002e004c7768db11dbe3b9c0328591030605cc1c88e008027000c0208099033e126412880c7002e02cc068817502e6009c1268159002603ec04180df02fe0a4c8438793145608ac0f840c7818e3bb476f8ee70b2206ca063c0c7030e05d405180a102b201a40e480fb01be41e2063c1b31bb641846b8803b049a394413881c501b6031c0d6893b082e138418b83e6807700ec16f40998082044404c800304a202ce1dd84e105be00d40d981c48133000c07b8003003e02647748eed1dce3b9406481a11c01026600f80030132039c05990870342029c1a64099803e000c83e9083034202641a640e78082007c001847701660364149818c816704446f081a10166395a020c1a3003601042b681ab015b0c6c073823521e6041a020c1a30036000c835906d20e241a428880410932094482c80d905261f840e8824d02a607f45bc81eb066a1772020c00320da02b435d801b1dc2335c2058233019211c48bc83c31ca6036428f8041052603b479c8c1b10b635ca0d1c0030f1641b477081a320d2067c82c83f507e2342c729816f0069068e0018ddd20e2068c001906b20da41c400f80f70192068472941a384a2) (ReplayFast.packedGroup 6 0x1e003801280a7001c0d9404f800e02ca026c00704a9012e0038104808f001c1274043800e0502020c007034d00fe00382aa8077001c0854037800e0e9a01ac007021100be0038330805b001c0d2402b800e0892014c007044d00960038b628047001c0f04021a20a006e00381ae802b001c0c1400d800e011a004c035000f00344f7800d00c2001c7bc8009018a403c3ec8dd30f8e448c006806103520bbc80c4009801a017c006900d0012005400d806700ea01cc172811f1c82374c35b81d92021006e006900d1ef200340308023141e1544002842714bd0026004800d1d95002603080210036009402080290012001e00680071e4900a60308409003e1b5c1d483ad076201c2004c01b004a018404680150296003403080091ef2374c0b880aa804b008400d8061018a040427c80b10f9632943dd802500f615943bf84cd025e08c424085b8804300840068003201e001c00a900b1e4a406404b8eca8043019c006800700c2006c8058021082230c43ec8059201d00860068010803700344f740119ba601ac7bc400d8022058c0068080802301fc006c063000e00340b1816a801b000c0b1878b002a07fc117816302cd002623880371505001e03080210812006c00483a9075a00440068007002a00bc05e83fd033e055c1b280cd07cd008600d807500ce001c0308593002a05640c382e503aa001435b86d30e2e1d74010811f13de106401582e7063202240214021800e00044f7401b800e018400a802102b201340c380fb00da00143ae801b07e23314021401b80c2001c001878b01f601340c380d1005a0054010815900da00143868165005e006c1f6805709c2158c31685170d2e127c047815f18061812010c003000e00840148061002a00bc685840d05be006c27d402b802a00043ee809c8043001c0268060803710941b740078042007403080070012019c00d83e111d2405c015805f201a005423981c9202100ae03088e903120314065401b803a001c03380090042018401f900f0036403420486d7075a23a4038401b803a006c80b8473023207ec0cb401b81c20182003c01d00c2012c8078007182e0fac1f7900d07e213842a88ce908e2006a003c427003a018401d8657202e197c20b802b01fa3de4025900f002a013c7208a5f1ba60ebc00281990e1a403464c81d7044218e4003828f00d20af201dc02b01fa00747bc804b201e00840308189201a00ec6e98425019e0f7c2c288e90e1a405a01dc02110660182015c04b004201840158189007500ae030802b193200ea015c01d00c2195c80b900f1ef2138401d87d903ae374c02e80551d950086001802100ce002400e80610056102433683ad08e2403c08c84e102ae0f9a015c01d201e005400e802100ce0184806901100460722010c21f003a018400a804b004208b41398fc3201e00ac8068023141e1c64041402b803a018420482f11d96014c80b402180960084015804f809601843ec84c909c20074030900f1ef2099c52f811880572e04030402180c2008401581d700770074030900f20163de48068023141e154419984271c8100ae01d80910461008610f801d00c208e41968335064e008407f87df01fa0964541864309c200ac38b80f1009e078a015c77708b6403a010c239066a00ac0698061002a00bc010402b803a00ac0434021810a0082043c11f043e007400a81d50e2e020e3d2901080d30ba45f9406182220074571901280a732642048052802b0054030801d80020072030c0030f160054000811f00c200540518065083a05d4040804302ce0284100839702b201a409040819dce164477640618146061c0b48110808741d42c89078802b35a480a858d202600540b4900c802b005402f402388e211cc00dc037202d0056032901513de00540b9824d00ca05cc7208ecb08aa0e542c6901304ce10746e9809b1ef205fc021801b0ab21094011404380c23c9405b901880373b2c032841d1ba63de40bf8455072a163480982670902006c1f384f1004712540c88a630b9a28aa00dc481004e019420f82130cba008c3ae839b0786006a011cf7902e60cec720401593de11541ca90150b1a404c1338009002a283c6e9804300463902021c0a11d95006e2d98acd18e5005e0218311002e067c00d80e5014e00d200dc01b1afe37a40a09080802f020400b908681030c446f44017803641e418880310102000410b8eed017a010c04182ab0fbe04ec82b80a7002d020e2f09081047a17641118af28087010c1d88003022210240d48c1707ce11c4033809f0f15010e088819f0cda00240214081840207fc6cb4043817a010a03fc0011d7101a6034801680e3125c10e917307cd018e000811e80bb021c7e540599ef23c940b6900c80af19fc1f6404d817a067c021c33d06ca06a2015c02b1c4a01a46e0402b80d60da200dc0010251005e02b80588027080435a825480030004046801b0026005c83b904d0586287c12540178002023400980170056000c4fd813f010202d4026842a8057005c000808d0036004c0158043010210ac0968357005a436c049402b802e0004039808d0036004c827802b1c9e055408a808b017d00ae0098001011a006c02140178002023400b80a5128d005e0008017014a000400d825b20c5005e000801306224122000c0130002004c76e80130106)) (q (ReplayFast.packedGroup 5 0x351401e81ff0fba011c31281951dba095c18c834305b602d4590827d008a00dc39d8531094d002e0068edf20b60804026803f00160afc824829300350036008805f001a404c6e98ecb0fb201cc01a900c802301dc008400d802640440ed8593047a1b1c006900d202a176400c8d69042e081457980bd0bc100660099011202a17640ed8593047a1b1c006900d00320f540138acf167e00840ef8583006200ec0a28b4c80270154006c00d1ba6010480a8d6900fa4042006c0770b26000c1fc86c700260fe4006804b04d600ba027c47500a500d6015912308ea2cec01a402d80923512008c0110011001e161802c800b00a438c8005000d012600282ec8083001420e403d800a010201dc005009100ce0028ae8803b001458a401b800a0a3200bc005051d003e03b81b8800b000c01e85d10009002e5d7801a800b001402780ff1f1a001402780ff1dc200f4002804f01fe412c0058001000a013c07f8fd7001600ac87e8005009e03fc0b181e920e1002e02780ff201e0016002803d201601841888017000a003c02e80610fbe002c00e821f178607c48088ecb2026374c80a81fd05260c8c12e86d5078602bc888401d802e00146e99011000a01843ef9013000a003c02e9015000a0184005832300660c0436a81fd07e207bc1d6829302c23b2a00bc0051ef1003e0028061001e1f7c02b400f86220182002c0050002013c07f800b00c20074007811f002e1f7c188803b0052441439c806300b607a47038e090182366202dc001023e37fc02d8e2c80c7018400a8029000a000408f831106660e446e3805b1b55001602780ff0016018400e800f0fbe0c4401e803b0052441403180790009018e000811f1cc636840608e6480c301941448065029a00f400e86a5000204d4014873902f20a0202dc201007d013e001804e805b0a5c016404f820600f60278065007a403401e8f790fbe00f407e8f2500b6013c01e80fd1d9640448098dd302fe0184720819b03ce13a480d80bd0382178480a814703b9018602d80fd0016039406e405b809e019401e805586224032027c03d0202403a01ec04f020200f47c6800900d60c446ee404f80c600f402780551b861f7c7c88f93069a010c02d80e51ab501560278063007a03f43ef806109d2019c74d8db9059e3cf402a82231e820cfc0188d4e80cf018c027803d0fbe0184004806b1bc6030c6f3406182c637a4840806b069a421a027c311007b000408080d7007a04040328f8d004a013c0358ddd1702026201ecf8b0202416407e803d002a0a8c831404f8052013c03283d080b3026c00440578d8e00845a181e28027403c80b84730069) (ReplayFast.packedGroup 4 0x1400080070006013c7654005800a047a001c003000a3f5c000900e800f001c0028fd500024032003c005023e001c00f800100663902003c00106220162002c009000a0034007800a800b001400380e5027600440094007800e008a008c00d000e0bdc01f80108027001c0098d44800b001400680071bbe00541c88e55007a03946ba400980060024729800d02c641c400c80290e32419c511829300060b7c00b84e100a10016002800c8033000c825813100190026001800702de0022003c31100060034003906f00521c6435480411ae607fc023819516420afc149801b2095001e0068163000e4194006816300e600d477640078016001c775800d008235f40ff800d210a028416e8e5c800f01cc0038035001a00a476e80191a8a00740248e0106b23a6a00cc03d0019001e00680b5000e0b0c023802d1d35004e0068db100863b92008c00d1bb235bc021904e801f005400880131b86003c03a80351d51004e0b180150022004c0159123005216142748bab1b61004e04a8598802300540b18013040e004472f816301423bb2009c07700521aa438c8039192201046ad87dd008e18940ca825706320d0c16d8381002601bc012401383fe2dec7c94011808200ac89186d11a5612ec2748bab00521aa438c803918c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28407 : (runProg 6 (evenMask 217) (s28407,get4 s28407 0) p28407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h35 h50 h51 h57 h74 h77 h85 h99 h101 h115
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u115 (R u113 (R u99 Z2604 99) 113) 115)
  have u119 := (R u115 (R u113 (R u99 Z2613 99) 113) 115)
  have u123 := (R u115 (R u113 (R u99 Z2615 99) 113) 115)
  have u83 := (R u115 (R u113 (R u99 Z2617 99) 113) 115)
  have good : Claims4 f s28407 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3973,(R Z7557 u119 119),(R u1 Z13 1)⟩,⟨Z993,Z5067,Z993,Z993⟩,⟨(R u101 Z1951 101),Z5958,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R (R Z7041 u21 21) u74 74) u85 85),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z267,Z4363,(R (R Z7681 u21 21) u85 85),Z267⟩,⟨(R (R Z1279 u9 9) u57 57),Z5189,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2159,(R Z6270 u116 116),Z2159,Z2159⟩,⟨Z3264,(R Z7156 u123 123),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z452 65),Z4731,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1489,Z5339,Z1489,Z1489⟩,⟨(R u48 Z2350 48),(R Z6526 u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3452,(R (R (R Z7281 u74 74) u116 116) u123 123),Z3452,Z3452⟩⟩,⟨⟨Z677,Z4921,Z677,Z677⟩,⟨(R u96 Z1651 96),Z5580,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2647,(R Z6833 u116 116),Z2647,Z2647⟩,⟨Z3716,(R (R (R Z7419 u77 77) u83 83) u119 119),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4043,(R (R Z7582 u83 83) u116 116),(R Z87 u74 74)⟩,⟨Z1107,Z5096,Z1107,Z1107⟩,⟨(R u101 Z2007 101),(R Z6042 u77 77),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R (R Z3099 u116 116) u123 123),(R Z7066 u123 123),(R (R Z3099 u116 116) u123 123),(R (R Z3099 u116 116) u123 123)⟩⟩,⟨⟨Z295,Z4445,Z7749,Z295⟩,⟨Z1329,Z5228,Z1329,Z1329⟩,⟨Z2205,(R (R Z6336 u77 77) u119 119),Z2205,Z2205⟩,⟨Z3324,(R (R Z7184 u74 74) u119 119),Z3324,Z3324⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4767,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),Z5389,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2388 112),Z6680,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3503,(R Z7318 u123 123),Z3503,Z3503⟩⟩,⟨⟨Z738,Z4960,Z738,Z738⟩,⟨Z1751,Z5686,Z1751,Z1751⟩,⟨Z2754,Z6890,Z2754,Z2754⟩,⟨Z3771,(R (R Z7440 u77 77) u119 119),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z4117,(R (R Z7629 u83 83) u119 119),(R Z166 u3 3)⟩,⟨(R Z1146 u85 85),Z5137,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u112 Z2058 112),Z6114,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3155 u117 117),(R (R (R Z7095 u21 21) u83 83) u85 85),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z328,Z4551,(R Z7825 u123 123),Z328⟩,⟨Z1374,Z5259,Z1374,Z1374⟩,⟨(R u48 Z2253 48),(R (R Z6428 u83 83) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3372,(R (R Z7209 u74 74) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z561,Z4828,Z561,Z561⟩,⟨(R u32 Z1576 32),Z5480,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2431 112),(R Z6750 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3589,(R (R Z7340 u21 21) u85 85),Z3589,Z3589⟩⟩,⟨⟨Z775,Z5001,Z775,Z775⟩,⟨(R u99 (R Z1813 u97 97) 99),Z5752,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨Z2791,(R (R Z6933 u77 77) u83 83),Z2791,Z2791⟩,⟨Z3831,(R (R Z7488 u77 77) u123 123),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z191,Z4239,(R (R Z7649 u21 21) u85 85),Z191⟩,⟨(R u32 Z1218 32),Z5164,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2113,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2113,Z2113⟩,⟨Z3201,Z7121,Z3201,Z3201⟩⟩,⟨⟨Z359,Z4647,Z359,Z359⟩,⟨(R u32 Z1426 32),Z5292,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2295,(R (R (R Z6470 u21 21) u85 85) u116 116),Z2295,Z2295⟩,⟨Z3422,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3422,Z3422⟩⟩,⟨⟨Z620,Z4892,Z620,Z620⟩,⟨(R u96 Z1608 96),Z5541,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2476 112),Z6795,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3656,(R Z7379 u119 119),Z3656,Z3656⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5041,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u101 Z1901 101),Z5834,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2887 u116 116) u119 119),(R (R Z6977 u21 21) u85 85),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩,⟨Z3864,(R (R (R Z7510 u21 21) u85 85) u123 123),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3995,(R Z7566 u123 123),(R u65 Z20 65)⟩,⟨Z1009,Z5071,Z1009,Z1009⟩,⟨(R u101 Z1956 101),Z5966,(R u101 Z1956 101),(R u101 Z1956 101)⟩,⟨Z3006,(R Z7048 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R Z272 u2 2),Z4379,(R (R Z7686 u21 21) u85 85),(R Z272 u2 2)⟩,⟨Z1286,Z5196,Z1286,Z1286⟩,⟨Z2167,(R (R Z6298 u77 77) u83 83),Z2167,Z2167⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7163 u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z475,Z4741,Z475,Z475⟩,⟨(R Z1514 u85 85),Z5361,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2360 48),Z6560,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3462,(R Z7296 u77 77),Z3462,Z3462⟩⟩,⟨⟨Z694,Z4926,Z694,Z694⟩,⟨(R u96 Z1655 96),Z5584,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6863 u116 116),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3733,(R (R (R Z7423 u21 21) u77 77) u85 85),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4067,(R (R Z7591 u83 83) u116 116),(R u65 Z125 65)⟩,⟨Z1121,Z5104,Z1121,Z1121⟩,⟨(R u101 Z2018 101),(R (R Z6053 u21 21) u85 85),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z3105,(R Z7071 u77 77),Z3105,Z3105⟩⟩,⟨⟨Z299,Z4483,(R (R Z7757 u116 116) u123 123),Z299⟩,⟨Z1338,Z5235,Z1338,Z1338⟩,⟨(R u99 Z2217 99),(R (R Z6353 u21 21) u85 85),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3328,(R (R (R (R Z7190 u21 21) u74 74) u77 77) u85 85),Z3328,Z3328⟩⟩,⟨⟨Z539,Z4777,Z539,Z539⟩,⟨(R u96 Z1548 96),Z5406,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2402 48),(R Z6698 u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3512,(R Z7322 u83 83),Z3512,Z3512⟩⟩,⟨⟨Z742,Z4978,Z742,Z742⟩,⟨(R (R Z1761 u97 97) u114 114),Z5695,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R Z2759 u50 50),Z6900,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3794,(R (R Z7447 u77 77) u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z178,Z4141,(R (R Z7633 u21 21) u85 85),Z178⟩,⟨(R (R Z1195 u83 83) u85 85),Z5143,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2067 112),(R (R Z6124 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3163,(R (R Z7103 u83 83) u119 119),Z3163,Z3163⟩⟩,⟨⟨Z340,Z4579,(R Z7829 u119 119),Z340⟩,⟨Z1385,Z5264,Z1385,Z1385⟩,⟨(R u48 Z2260 48),(R (R Z6436 u83 83) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3385,(R Z7214 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z565,Z4858,Z565,Z565⟩,⟨(R u32 Z1580 32),Z5501,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2435 112),(R (R Z6758 u74 74) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3616,Z7348,Z3616,Z3616⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5014,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1839 u35 35),Z5768,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2801,(R Z6945 u77 77),Z2801,Z2801⟩,⟨Z3847,(R (R Z7495 u83 83) u116 116),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4251,(R (R Z7668 u21 21) u85 85),(R u1 Z195 1)⟩,⟨(R u96 Z1232 96),Z5171,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2131 u97 97),(R (R Z6210 u74 74) u116 116),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3207,Z7125,Z3207,Z3207⟩⟩,⟨⟨Z378,Z4677,Z378,Z378⟩,⟨(R u96 Z1440 96),Z5303,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2314,(R (R Z6476 u21 21) u85 85),Z2314,Z2314⟩,⟨Z3428,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3428,Z3428⟩⟩,⟨⟨Z627,Z4904,Z627,Z627⟩,⟨(R u32 Z1636 32),Z5547,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2480 112),(R (R (R Z6806 u21 21) u83 83) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3677,(R Z7394 u119 119),Z3677,Z3677⟩⟩,⟨⟨(R Z930 u81 81),Z5052,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u101 (R Z1919 u97 97) 101),Z5842,(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨Z2946,(R (R Z6981 u21 21) u85 85),Z2946,Z2946⟩,⟨Z3870,(R Z7516 u116 116),Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4015,(R (R (R (R Z7572 u21 21) u83 83) u85 85) u116 116),(R u65 Z28 65)⟩,⟨Z1029,Z5078,Z1029,Z1029⟩,⟨(R u101 Z1960 101),(R (R Z5982 u21 21) u85 85),(R u101 Z1960 101),(R u101 Z1960 101)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7055 u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z283,Z4395,(R Z7712 u116 116),Z283⟩,⟨(R (R Z1306 u81 81) u121 121),Z5203,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2179,(R (R (R Z6303 u21 21) u77 77) u85 85),Z2179,Z2179⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7170 u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z482 u9 9),Z4749,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R (R Z1518 u77 77) u85 85),Z5372,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨(R u48 Z2364 48),(R (R Z6658 u116 116) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3489,(R (R Z7303 u77 77) u119 119),Z3489,Z3489⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4932,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5597,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2692 49),(R Z6867 u123 123),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3760,(R (R (R Z7429 u21 21) u77 77) u85 85),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z158,Z4083,(R Z7613 u83 83),Z158⟩,⟨Z1138,Z5111,Z1138,Z1138⟩,⟨(R u48 Z2035 48),(R Z6080 u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3121,(R Z7082 u83 83),Z3121,Z3121⟩⟩,⟨⟨Z309,Z4515,Z7767,Z309⟩,⟨Z1351,Z5247,Z1351,Z1351⟩,⟨Z2228,(R Z6378 u116 116),Z2228,Z2228⟩,⟨Z3337,(R (R (R Z7198 u74 74) u77 77) u119 119),Z3337,Z3337⟩⟩,⟨⟨Z545,Z4791,Z545,Z545⟩,⟨(R u96 Z1558 96),Z5414,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2407 48),(R Z6716 u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3553,(R Z7329 u83 83),Z3553,Z3553⟩⟩,⟨⟨Z748,Z4985,Z748,Z748⟩,⟨(R u115 (R u99 Z1797 99) 115),Z5707,(R u115 (R u99 Z1797 99) 115),(R u115 (R u99 Z1797 99) 115)⟩,⟨Z2780,(R (R (R Z6905 u21 21) u74 74) u85 85),Z2780,Z2780⟩,⟨Z3813,(R Z7452 u77 77),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z183,Z4177,(R (R (R Z7639 u21 21) u85 85) u119 119),Z183⟩,⟨(R (R Z1199 u83 83) u119 119),Z5147,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R u112 Z2074 112),(R Z6146 u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3181,(R (R Z7108 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z349,Z4615,(R (R Z7851 u119 119) u123 123),Z349⟩,⟨(R (R Z1408 u83 83) u123 123),Z5269,(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨(R u112 Z2274 112),(R (R Z6452 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3397,(R (R Z7220 u74 74) u83 83),Z3397,Z3397⟩⟩,⟨⟨Z588,Z4863,Z588,Z588⟩,⟨(R u96 Z1600 96),Z5508,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2456 48),Z6769,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3620,Z7352,Z3620,Z3620⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5020,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u99 Z1845 99),Z5777,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2808 u51 51),Z6956,(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3854,(R Z7500 u83 83),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4297,(R (R Z7672 u21 21) u85 85),(R u65 Z221 65)⟩,⟨(R u96 Z1241 96),Z5179,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2136,(R (R Z6226 u74 74) u123 123),Z2136,Z2136⟩,⟨Z3222,(R Z7131 u116 116),Z3222,Z3222⟩⟩,⟨⟨Z386,Z4697,Z386,Z386⟩,⟨(R u96 Z1450 96),Z5309,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u101 Z2329 101),(R (R Z6481 u21 21) u85 85),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3434,(R Z7241 u74 74),Z3434,Z3434⟩⟩,⟨⟨Z634,Z4909,Z634,Z634⟩,⟨(R u96 Z1643 96),Z5562,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2484 112),(R (R Z6819 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3699,(R (R Z7405 u77 77) u116 116),Z3699,Z3699⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5059,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1924,Z5859,Z1924,Z1924⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6995 u116 116),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3876,Z7524,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4033,(R (R (R (R Z7576 u21 21) u83 83) u85 85) u123 123),(R u65 Z65 65)⟩,⟨(R (R Z1039 u83 83) u116 116),Z5083,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨Z1997,Z6012,Z1997,Z1997⟩,⟨Z3067,Z7061,Z3067,Z3067⟩⟩,⟨⟨Z289,Z4411,(R (R Z7719 u116 116) u119 119),Z289⟩,⟨Z1316,Z5221,Z1316,Z1316⟩,⟨(R Z2186 u74 74),(R Z6322 u77 77),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3320,(R (R Z7175 u74 74) u83 83),Z3320,Z3320⟩⟩,⟨⟨Z518,Z4758,Z518,Z518⟩,⟨(R u32 Z1530 32),Z5378,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2378 112),(R (R Z6668 u116 116) u123 123),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3496,(R (R Z7308 u21 21) u85 85),Z3496,Z3496⟩⟩,⟨⟨Z724,Z4938,Z724,Z724⟩,⟨(R (R Z1735 u2 2) u50 50),Z5658,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z2744,(R Z6884 u74 74),Z2744,Z2744⟩,⟨Z3764,(R (R (R Z7433 u21 21) u77 77) u85 85),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4107,(R (R Z7623 u83 83) u119 119),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1142 u85 85),Z5128,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2045 48),(R Z6102 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3141,(R Z7089 u116 116),Z3141,Z3141⟩⟩,⟨⟨(R Z322 u3 3),Z4531,(R (R Z7821 u116 116) u123 123),(R Z322 u3 3)⟩,⟨(R Z1357 u74 74),Z5255,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2242,(R (R (R Z6404 u21 21) u83 83) u85 85),Z2242,Z2242⟩,⟨Z3355,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3355,Z3355⟩⟩,⟨⟨Z554,Z4818,Z554,Z554⟩,⟨Z1572,Z5453,Z1572,Z1572⟩,⟨(R u48 Z2411 48),Z6741,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3561,(R (R Z7336 u21 21) u85 85),Z3561,Z3561⟩⟩,⟨⟨(R Z771 u77 77),Z4996,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u115 (R u99 Z1808 99) 115),Z5744,(R u115 (R u99 Z1808 99) 115),(R u115 (R u99 Z1808 99) 115)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z6920 u21 21) u85 85),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3827,(R (R Z7479 u77 77) u119 119),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z187,Z4227,(R (R Z7645 u21 21) u85 85),Z187⟩,⟨(R u32 Z1206 32),Z5153,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6176 u74 74) u77 77),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3190,(R (R (R Z7114 u21 21) u85 85) u119 119),Z3190,Z3190⟩⟩,⟨⟨Z353,Z4631,Z353,Z353⟩,⟨(R (R Z1412 u83 83) u123 123),Z5280,(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,⟨(R u112 Z2281 112),(R (R Z6465 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3415,(R (R (R Z7225 u74 74) u83 83) u123 123),Z3415,Z3415⟩⟩,⟨⟨(R Z613 u74 74),Z4875,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1604 96),Z5534,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2472 112),(R (R Z6780 u77 77) u83 83),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3637,Z7359,Z3637,Z3637⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5032,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u99 Z1853 99),Z5815,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2841,(R (R Z6971 u21 21) u85 85),Z2841,Z2841⟩,⟨Z3859,(R (R (R Z7506 u21 21) u85 85) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z251,Z4311,(R (R (R Z7677 u21 21) u85 85) u116 116),Z251⟩,⟨(R u96 Z1247 96),Z5184,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2151,(R (R Z6246 u21 21) u85 85),Z2151,Z2151⟩,⟨Z3236,(R Z7152 u116 116),Z3236,Z3236⟩⟩,⟨⟨Z404,Z4717,Z404,Z404⟩,⟨(R u96 Z1457 96),Z5332,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u101 Z2338 101),(R (R (R Z6488 u21 21) u85 85) u123 123),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3441,(R (R Z7255 u74 74) u123 123),Z3441,Z3441⟩⟩,⟨⟨(R Z643 u9 9),Z4915,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1647 96),Z5570,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u49 Z2501 49),(R (R (R Z6825 u21 21) u85 85) u119 119),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3706,(R (R (R (R Z7411 u21 21) u77 77) u83 83) u85 85),Z3706,Z3706⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5063,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1943,Z5879,Z1943,Z1943⟩,⟨Z2988,(R Z7020 u123 123),Z2988,Z2988⟩,⟨Z3880,(R Z7529 u123 123),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3983,Z7560,(R u1 Z14 1)⟩,⟨Z999,Z5068,Z999,Z999⟩,⟨(R u101 Z1953 101),Z5960,(R u101 Z1953 101),(R u101 Z1953 101)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7042 u74 74),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R Z268 u2 2),Z4367,(R (R (R Z7682 u21 21) u85 85) u119 119),(R Z268 u2 2)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5191,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2162,(R Z6272 u116 116),Z2162,Z2162⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7157,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4733,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1499,Z5342,Z1499,Z1499⟩,⟨(R u48 Z2351 48),(R Z6528 u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3454,(R (R (R Z7288 u74 74) u119 119) u123 123),Z3454,Z3454⟩⟩,⟨⟨Z678,Z4922,Z678,Z678⟩,⟨(R u96 Z1652 96),Z5581,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2648,Z6836,Z2648,Z2648⟩,⟨Z3719,(R (R Z7420 u77 77) u83 83),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4047,(R Z7583 u83 83),(R u65 Z115 65)⟩,⟨Z1114,Z5097,Z1114,Z1114⟩,⟨(R u99 Z2010 99),(R Z6044 u77 77),(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R (R Z3100 u116 116) u123 123),(R Z7068 u77 77),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨Z296,Z4449,(R Z7750 u119 119),Z296⟩,⟨Z1333,Z5229,Z1333,Z1333⟩,⟨(R Z2211 u35 35),(R (R Z6344 u77 77) u123 123),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3325,(R (R Z7186 u74 74) u123 123),Z3325,Z3325⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4770,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1535 32),Z5396,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2389 112),Z6686,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3505,Z7319,Z3505,Z3505⟩⟩,⟨⟨Z739,Z4969,Z739,Z739⟩,⟨Z1753,Z5687,Z1753,Z1753⟩,⟨(R Z2755 u50 50),(R Z6895 u116 116),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3773,(R (R Z7442 u77 77) u123 123),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z173,Z4121,(R (R Z7630 u83 83) u123 123),Z173⟩,⟨Z1147,Z5138,Z1147,Z1147⟩,⟨(R u112 Z2061 112),(R Z6118 u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7096 u83 83),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z333,Z4561,Z7826,Z333⟩,⟨Z1375,Z5260,Z1375,Z1375⟩,⟨(R u48 Z2254 48),(R Z6430 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3375,(R (R Z7211 u74 74) u119 119),Z3375,Z3375⟩⟩,⟨⟨Z562,Z4842,Z562,Z562⟩,⟨(R u32 Z1577 32),Z5487,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2432 112),(R (R Z6751 u74 74) u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3613,(R (R (R Z7341 u21 21) u85 85) u123 123),Z3613,Z3613⟩⟩,⟨⟨Z777,Z5002,Z777,Z777⟩,⟨Z1818,Z5760,Z1818,Z1818⟩,⟨Z2795,(R (R (R Z6934 u21 21) u77 77) u85 85),Z2795,Z2795⟩,⟨Z3832,(R (R (R Z7489 u21 21) u83 83) u85 85),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z192,Z4241,(R (R (R Z7650 u21 21) u85 85) u123 123),Z192⟩,⟨(R u32 Z1219 32),Z5165,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2116,(R (R (R Z6187 u21 21) u74 74) u85 85),Z2116,Z2116⟩,⟨Z3202,(R Z7122 u116 116),Z3202,Z3202⟩⟩,⟨⟨Z366,Z4649,Z366,Z366⟩,⟨(R u32 Z1430 32),Z5293,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2302,(R (R (R Z6472 u21 21) u85 85) u116 116),Z2302,Z2302⟩,⟨Z3424,(R (R (R (R Z7232 u21 21) u74 74) u85 85) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z621,Z4899,Z621,Z621⟩,⟨(R u32 Z1629 32),Z5543,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2477 112),Z6796,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3660,Z7380,Z3660,Z3660⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5043,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u101 Z1906 101),Z5837,(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨(R (R Z2888 u116 116) u119 119),(R (R (R Z6978 u21 21) u85 85) u119 119),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩,⟨Z3866,(R (R Z7511 u21 21) u85 85),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3999,(R (R (R Z7567 u21 21) u83 83) u85 85),(R u65 Z21 65)⟩,⟨Z1014,Z5072,Z1014,Z1014⟩,⟨(R u101 Z1957 101),(R Z5970 u77 77),(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z3009,(R Z7050 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z276,Z4383,(R (R (R Z7687 u21 21) u85 85) u123 123),Z276⟩,⟨(R (R Z1302 u81 81) u121 121),Z5198,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2168,(R (R Z6300 u77 77) u83 83),Z2168,Z2168⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7164,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z478,Z4743,Z478,Z478⟩,⟨(R Z1515 u77 77),Z5362,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u48 Z2361 48),Z6644,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3465,(R Z7297 u77 77),Z3465,Z3465⟩⟩,⟨⟨Z695,Z4927,Z695,Z695⟩,⟨(R u96 Z1656 96),Z5585,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6864,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3756,(R (R (R Z7424 u21 21) u77 77) u85 85),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4073,(R Z7594 u83 83),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1133,Z5108,Z1133,Z1133⟩,⟨(R u99 Z2021 99),(R (R Z6054 u21 21) u85 85),(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z3108,(R Z7075 u77 77),Z3108,Z3108⟩⟩,⟨⟨Z300,Z4485,(R Z7758 u116 116),Z300⟩,⟨Z1340,Z5240,Z1340,Z1340⟩,⟨Z2219,(R (R Z6354 u21 21) u85 85),Z2219,Z2219⟩,⟨Z3331,(R (R Z7191 u74 74) u77 77),Z3331,Z3331⟩⟩,⟨⟨Z541,Z4779,Z541,Z541⟩,⟨(R u96 Z1549 96),Z5407,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2404 48),(R Z6700 u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3515,(R Z7325 u83 83),Z3515,Z3515⟩⟩,⟨⟨Z743,Z4979,Z743,Z743⟩,⟨(R (R Z1762 u97 97) u114 114),Z5697,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2774,(R (R Z6902 u74 74) u77 77),Z2774,Z2774⟩,⟨Z3799,(R (R Z7449 u77 77) u119 119),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z180,Z4147,(R (R Z7636 u21 21) u85 85),Z180⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5144,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u112 Z2070 112),Z6126,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3175,(R (R Z7105 u83 83) u123 123),Z3175,Z3175⟩⟩,⟨⟨Z341,Z4587,Z7831,Z341⟩,⟨Z1389,Z5265,Z1389,Z1389⟩,⟨(R u48 Z2261 48),(R (R Z6444 u83 83) u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3393,(R (R (R (R Z7215 u21 21) u74 74) u83 83) u85 85),Z3393,Z3393⟩⟩,⟨⟨Z567,Z4860,Z567,Z567⟩,⟨(R u32 Z1581 32),Z5502,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2436 112),(R Z6761 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3617,(R Z7349 u119 119),Z3617,Z3617⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5015,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1840 u35 35),Z5770,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨Z2802,(R (R Z6947 u21 21) u85 85),Z2802,Z2802⟩,⟨Z3848,(R (R Z7497 u83 83) u119 119),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4259,(R (R (R Z7669 u21 21) u85 85) u119 119),(R u1 Z199 1)⟩,⟨(R u96 Z1235 96),Z5172,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R Z6212 u74 74) u116 116),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3208,(R Z7126 u123 123),Z3208,Z3208⟩⟩,⟨⟨Z379,Z4681,Z379,Z379⟩,⟨(R u96 Z1444 96),Z5304,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2316 u37 37),(R (R (R Z6477 u21 21) u85 85) u119 119),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3430,(R (R (R (R Z7236 u21 21) u74 74) u85 85) u123 123),Z3430,Z3430⟩⟩,⟨⟨Z628,Z4905,Z628,Z628⟩,⟨(R u32 Z1638 32),Z5548,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2481 112),(R Z6808 u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3684,(R Z7397 u123 123),Z3684,Z3684⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5053,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R u101 (R Z1920 u97 97) 101) u117 117),Z5848,(R (R u101 (R Z1920 u97 97) 101) u117 117),(R (R u101 (R Z1920 u97 97) 101) u117 117)⟩,⟨Z2958,Z6985,Z2958,Z2958⟩,⟨Z3873,Z7517,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4019,(R (R (R Z7573 u21 21) u83 83) u85 85),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1036 u83 83),Z5080,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1963,Z5990,Z1963,Z1963⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7056 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z286,Z4399,Z7713,Z286⟩,⟨Z1307,Z5208,Z1307,Z1307⟩,⟨Z2183,(R (R (R Z6304 u21 21) u77 77) u85 85),Z2183,Z2183⟩,⟨Z3317,(R Z7172 u123 123),Z3317,Z3317⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4751,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1521 32),Z5374,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2375 112),(R (R Z6660 u116 116) u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3491,(R (R Z7305 u77 77) u123 123),Z3491,Z3491⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4933,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5603,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2734,Z6868,Z2734,Z2734⟩,⟨Z3761,(R (R (R (R Z7430 u21 21) u77 77) u85 85) u119 119),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z159,Z4097,(R (R Z7614 u83 83) u119 119),Z159⟩,⟨Z1139,Z5114,Z1139,Z1139⟩,⟨(R u48 Z2038 48),Z6084,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3127 u57 57),(R (R Z7083 u21 21) u85 85),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z310,Z4519,(R Z7768 u123 123),Z310⟩,⟨(R Z1354 u74 74),Z5248,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u99 Z2230 99),(R (R (R Z6401 u21 21) u83 83) u85 85),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3339,(R (R Z7199 u74 74) u77 77),Z3339,Z3339⟩⟩,⟨⟨Z548,Z4798,Z548,Z548⟩,⟨(R u96 Z1559 96),Z5417,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2408 48),(R (R Z6719 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3555,(R Z7331 u83 83),Z3555,Z3555⟩⟩,⟨⟨Z749,Z4992,Z749,Z749⟩,⟨(R u99 Z1798 99),Z5720,(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z6906 u74 74),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3820,(R (R Z7468 u77 77) u116 116),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z184,Z4199,(R (R Z7640 u21 21) u85 85),Z184⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z5149,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R u112 Z2076 112),(R Z6154 u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3182,(R (R Z7111 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨Z350,Z4619,Z350,Z350⟩,⟨(R Z1409 u123 123),Z5270,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R u112 Z2275 112),(R (R Z6453 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3399,(R (R (R Z7221 u74 74) u83 83) u116 116),Z3399,Z3399⟩⟩,⟨⟨Z590,Z4864,Z590,Z590⟩,⟨(R u96 Z1601 96),Z5521,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2457 48),Z6772,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3632,Z7355,Z3632,Z3632⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5028,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u99 Z1846 99),Z5784,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R Z2809 u51 51),(R (R (R Z6959 u21 21) u83 83) u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3855,(R (R Z7501 u21 21) u85 85),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4299,(R (R (R Z7673 u21 21) u85 85) u116 116),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u96 Z1242 96),Z5181,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2144,Z6238,Z2144,Z2144⟩,⟨Z3226,(R Z7133 u119 119),Z3226,Z3226⟩⟩,⟨⟨Z400,Z4707,Z400,Z400⟩,⟨(R u96 Z1451 96),Z5323,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u101 Z2332 101),(R (R Z6484 u21 21) u85 85),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3436,(R (R Z7244 u74 74) u119 119),Z3436,Z3436⟩⟩,⟨⟨Z638,Z4910,Z638,Z638⟩,⟨(R u96 Z1644 96),Z5563,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2485 112),(R (R Z6822 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3701,(R (R Z7407 u77 77) u119 119),Z3701,Z3701⟩⟩,⟨⟨Z941,Z5060,Z941,Z941⟩,⟨Z1936,Z5865,Z1936,Z1936⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7016 u116 116),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3877,(R Z7525 u116 116),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4035,(R (R (R Z7577 u21 21) u83 83) u85 85),(R u65 Z67 65)⟩,⟨(R (R Z1040 u83 83) u116 116),Z5086,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R (R Z1998 u35 35) u37 37),Z6020,(R (R Z1998 u35 35) u37 37),(R (R Z1998 u35 35) u37 37)⟩,⟨Z3075,(R Z7062 u116 116),Z3075,Z3075⟩⟩,⟨⟨Z292,Z4415,(R Z7722 u116 116),Z292⟩,⟨Z1317,Z5223,Z1317,Z1317⟩,⟨(R Z2187 u74 74),(R (R Z6326 u77 77) u116 116),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3321,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3321,Z3321⟩⟩,⟨⟨Z519,Z4761,Z519,Z519⟩,⟨(R u32 Z1531 32),Z5379,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2385 112),(R Z6670 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3498,Z7309,Z3498,Z3498⟩⟩,⟨⟨Z735,Z4940,Z735,Z735⟩,⟨(R (R Z1736 u2 2) u50 50),Z5662,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2748,Z6887,Z2748,Z2748⟩,⟨Z3765,(R Z7434 u77 77),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4109,(R (R Z7625 u83 83) u123 123),(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1143 u85 85),Z5131,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u48 Z2047 48),Z6106,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3147,Z7090,Z3147,Z3147⟩⟩,⟨⟨(R Z323 u3 3),Z4539,(R Z7822 u116 116),(R Z323 u3 3)⟩,⟨(R Z1358 u74 74),Z5256,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u48 Z2243 48),(R Z6408 u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3357,(R Z7204 u74 74),Z3357,Z3357⟩⟩,⟨⟨Z557,Z4819,Z557,Z557⟩,⟨(R u32 Z1573 32),Z5459,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2428 112),(R Z6742 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3564,(R (R (R Z7337 u21 21) u85 85) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R Z772 u77 77),Z4998,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u99 Z1809 99),Z5745,(R u99 Z1809 99),(R u99 Z1809 99)⟩,⟨(R Z2786 u114 114),Z6922,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3828,(R Z7482 u77 77),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z188,Z4229,(R (R (R Z7646 u21 21) u85 85) u116 116),Z188⟩,⟨(R u32 Z1209 32),Z5155,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6182 u74 74) u83 83),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3191,(R (R Z7115 u21 21) u85 85),Z3191,Z3191⟩⟩,⟨⟨Z354,Z4635,Z354,Z354⟩,⟨(R u32 Z1414 32),Z5284,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2285 112),(R (R Z6466 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3417,(R (R Z7226 u74 74) u83 83),Z3417,Z3417⟩⟩,⟨⟨(R Z614 u74 74),Z4876,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1605 96),Z5537,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z6781 u21 21) u77 77) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3639,(R Z7360 u123 123),Z3639,Z3639⟩⟩,⟨⟨Z883,Z5036,Z883,Z883⟩,⟨Z1859,Z5816,Z1859,Z1859⟩,⟨Z2864,(R (R Z6972 u21 21) u85 85),Z2864,Z2864⟩,⟨Z3860,(R (R Z7507 u21 21) u85 85),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z261,Z4315,(R (R (R Z7678 u21 21) u85 85) u119 119),Z261⟩,⟨Z1254,Z5185,Z1254,Z1254⟩,⟨Z2154,(R (R Z6248 u21 21) u85 85),Z2154,Z2154⟩,⟨(R (R Z3258 u119 119) u123 123),Z7153,(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩,⟨⟨Z405,Z4719,Z405,Z405⟩,⟨(R u96 Z1458 96),Z5334,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2344 u77 77),(R (R Z6489 u21 21) u85 85),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3445,(R (R Z7272 u74 74) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R Z644 u9 9),Z4916,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1648 96),Z5573,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z6826 u21 21) u85 85),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3708,(R (R Z7412 u77 77) u83 83),Z3708,Z3708⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5064,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1945 u37 37),(R Z5895 u77 77),(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2991,Z7021,Z2991,Z2991⟩,⟨Z3881,(R Z7546 u116 116),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3987,(R (R Z7562 u119 119) u123 123),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1005,Z5069,Z1005,Z1005⟩,⟨(R u101 Z1954 101),(R Z5962 u74 74),(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R Z2998 u114 114),(R Z7046 u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z269 u2 2),Z4371,(R (R (R (R Z7683 u21 21) u85 85) u119 119) u123 123),(R Z269 u2 2)⟩,⟨Z1281,Z5192,Z1281,Z1281⟩,⟨Z2164,(R Z6288 u123 123),Z2164,Z2164⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7161 u116 116) u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z471,Z4734,Z471,Z471⟩,⟨Z1505,Z5356,Z1505,Z1505⟩,⟨(R u48 Z2352 48),Z6541,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3456,(R (R Z7294 u77 77) u83 83),Z3456,Z3456⟩⟩,⟨⟨Z679,Z4923,Z679,Z679⟩,⟨(R u96 Z1653 96),Z5582,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6841,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3721,(R (R (R Z7421 u77 77) u83 83) u123 123),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4049,(R (R Z7584 u83 83) u119 119),(R u65 Z116 65)⟩,⟨(R Z1116 u21 21),Z5100,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u101 (R u99 Z2014 99) 101),(R Z6050 u83 83),(R u101 (R u99 Z2014 99) 101),(R u101 (R u99 Z2014 99) 101)⟩,⟨(R Z3101 u123 123),(R (R Z7069 u77 77) u83 83),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z297,Z4457,(R Z7752 u123 123),Z297⟩,⟨Z1335,Z5230,Z1335,Z1335⟩,⟨Z2212,(R Z6348 u77 77),Z2212,Z2212⟩,⟨Z3326,(R Z7187 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4773,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1546 96),Z5397,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2390 112),(R (R Z6694 u119 119) u123 123),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3506,(R (R (R Z7320 u21 21) u83 83) u85 85),Z3506,Z3506⟩⟩,⟨⟨Z740,Z4971,Z740,Z740⟩,⟨Z1756,Z5692,Z1756,Z1756⟩,⟨(R Z2756 u50 50),(R Z6897 u119 119),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3774,(R Z7443 u77 77),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z174,Z4123,(R Z7631 u83 83),Z174⟩,⟨Z1148,Z5139,Z1148,Z1148⟩,⟨(R u112 Z2064 112),(R (R Z6121 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7100 u83 83),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z334,Z4575,(R Z7827 u119 119),Z334⟩,⟨Z1376,Z5261,Z1376,Z1376⟩,⟨(R u48 Z2255 48),(R Z6432 u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3380,(R Z7212 u74 74),Z3380,Z3380⟩⟩,⟨⟨Z563,Z4848,Z563,Z563⟩,⟨(R u32 Z1578 32),Z5488,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2433 112),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3614,(R (R Z7342 u21 21) u85 85),Z3614,Z3614⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5007,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1832,Z5761,Z1832,Z1832⟩,⟨Z2796,(R Z6935 u77 77),Z2796,Z2796⟩,⟨Z3842,(R Z7490 u83 83),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z193,Z4243,(R (R Z7651 u21 21) u85 85),Z193⟩,⟨(R u32 Z1221 32),Z5167,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2122,(R (R (R Z6188 u21 21) u74 74) u85 85),Z2122,Z2122⟩,⟨Z3205,Z7123,Z3205,Z3205⟩⟩,⟨⟨Z375,Z4661,Z375,Z375⟩,⟨(R u32 Z1431 32),Z5299,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2305,(R (R Z6473 u21 21) u85 85),Z2305,Z2305⟩,⟨Z3425,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3425,Z3425⟩⟩,⟨⟨Z622,Z4900,Z622,Z622⟩,⟨(R u32 Z1632 32),Z5544,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2478 112),Z6799,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3672,(R (R Z7386 u116 116) u123 123),Z3672,Z3672⟩⟩,⟨⟨Z920,Z5045,Z920,Z920⟩,⟨(R u101 Z1912 101),Z5839,(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨(R (R Z2891 u116 116) u119 119),(R (R Z6979 u21 21) u85 85),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,⟨Z3868,Z7512,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4007,(R (R (R Z7568 u21 21) u83 83) u85 85),(R u65 Z24 65)⟩,⟨Z1015,Z5076,Z1015,Z1015⟩,⟨(R u101 Z1958 101),Z5974,(R u101 Z1958 101),(R u101 Z1958 101)⟩,⟨Z3018,(R (R Z7051 u74 74) u123 123),Z3018,Z3018⟩⟩,⟨⟨Z281,Z4387,(R Z7693 u119 119),Z281⟩,⟨(R (R Z1304 u81 81) u121 121),Z5200,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2170,(R (R (R Z6301 u21 21) u77 77) u85 85),Z2170,Z2170⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7165 u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4744,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5363,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2362 48),(R Z6648 u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3467,(R Z7300 u77 77),Z3467,Z3467⟩⟩,⟨⟨Z697,Z4929,Z697,Z697⟩,⟨(R u96 Z1657 96),Z5586,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u49 Z2682 49),(R Z6865 u119 119),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3758,(R (R (R Z7427 u21 21) u77 77) u85 85),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4079,(R (R Z7595 u83 83) u123 123),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1134,Z5109,Z1134,Z1134⟩,⟨Z2030,(R (R Z6056 u21 21) u85 85),Z2030,Z2030⟩,⟨Z3109,(R (R Z7076 u77 77) u116 116),Z3109,Z3109⟩⟩,⟨⟨Z302,Z4493,(R Z7763 u119 119),Z302⟩,⟨Z1342,Z5241,Z1342,Z1342⟩,⟨(R u99 Z2224 99),(R (R Z6356 u21 21) u85 85),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3333,(R (R Z7195 u74 74) u77 77),Z3333,Z3333⟩⟩,⟨⟨Z542,Z4785,Z542,Z542⟩,⟨(R u96 Z1556 96),Z5409,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2405 48),(R Z6712 u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3528,(R Z7327 u83 83),Z3528,Z3528⟩⟩,⟨⟨Z745,Z4981,Z745,Z745⟩,⟨(R (R Z1763 u97 97) u114 114),Z5704,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨Z2775,(R Z6903 u74 74),Z2775,Z2775⟩,⟨Z3800,(R Z7450 u77 77),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z181,Z4149,(R (R (R Z7637 u21 21) u85 85) u116 116),Z181⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z5145,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R u112 Z2071 112),Z6130,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3176,(R Z7106 u83 83),Z3176,Z3176⟩⟩,⟨⟨Z347,Z4607,(R Z7832 u123 123),Z347⟩,⟨Z1398,Z5266,Z1398,Z1398⟩,⟨(R u112 Z2269 112),(R (R Z6449 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3394,(R (R Z7216 u74 74) u83 83),Z3394,Z3394⟩⟩,⟨⟨Z568,Z4861,Z568,Z568⟩,⟨(R u32 Z1582 32),Z5503,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2437 112),(R (R Z6762 u74 74) u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3618,Z7350,Z3618,Z3618⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5017,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1843 u35 35),Z5772,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2803,Z6948,Z2803,Z2803⟩,⟨Z3849,(R Z7498 u83 83),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4271,(R (R Z7670 u21 21) u85 85),(R u1 Z205 1)⟩,⟨(R u96 Z1236 96),Z5174,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z6218 u74 74) u119 119),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3210,Z7127,Z3210,Z3210⟩⟩,⟨⟨Z380,Z4691,Z380,Z380⟩,⟨(R u96 Z1445 96),Z5305,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u101 Z2326 101),(R (R (R Z6478 u21 21) u85 85) u119 119),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3432,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3432,Z3432⟩⟩,⟨⟨Z632,Z4907,Z632,Z632⟩,⟨(R u32 Z1640 32),Z5559,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2482 112),(R Z6811 u83 83),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3686,(R (R Z7398 u77 77) u83 83),Z3686,Z3686⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5057,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R u101 (R Z1922 u97 97) 101) u117 117),Z5849,(R (R u101 (R Z1922 u97 97) 101) u117 117),(R (R u101 (R Z1922 u97 97) 101) u117 117)⟩,⟨Z2959,Z6989,Z2959,Z2959⟩,⟨Z3874,(R Z7518 u119 119),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4023,(R (R (R (R Z7574 u21 21) u83 83) u85 85) u119 119),(R u65 Z62 65)⟩,⟨(R (R Z1037 u83 83) u116 116),Z5081,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨Z1976,Z6002,Z1976,Z1976⟩,⟨Z3052,Z7057,Z3052,Z3052⟩⟩,⟨⟨Z287,Z4403,(R Z7714 u119 119),Z287⟩,⟨Z1313,Z5211,Z1313,Z1313⟩,⟨(R Z2184 u74 74),(R Z6306 u77 77),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3318,(R (R Z7173 u74 74) u77 77),Z3318,Z3318⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4752,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1522 32),Z5375,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2376 112),(R Z6664 u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3493,(R Z7306 u77 77),Z3493,Z3493⟩⟩,⟨⟨(R Z721 u77 77),Z4935,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1712,Z5624,Z1712,Z1712⟩,⟨Z2742,(R (R Z6870 u116 116) u119 119),Z2742,Z2742⟩,⟨Z3762,(R (R (R Z7431 u21 21) u77 77) u85 85),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z160,Z4101,(R Z7615 u83 83),Z160⟩,⟨Z1140,Z5126,Z1140,Z1140⟩,⟨(R u48 Z2039 48),(R Z6086 u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3130 u57 57),Z7085,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z314,Z4523,(R (R Z7819 u116 116) u119 119),Z314⟩,⟨Z1355,Z5250,Z1355,Z1355⟩,⟨(R u99 Z2233 99),(R (R (R Z6402 u21 21) u83 83) u85 85),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3351,(R (R (R Z7200 u74 74) u77 77) u123 123),Z3351,Z3351⟩⟩,⟨⟨Z550,Z4812,Z550,Z550⟩,⟨(R u96 Z1560 96),Z5428,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2409 48),(R Z6725 u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3559,(R (R Z7332 u21 21) u85 85),Z3559,Z3559⟩⟩,⟨⟨Z767,Z4994,Z767,Z767⟩,⟨(R u115 (R u99 Z1799 99) 115),Z5733,(R u115 (R u99 Z1799 99) 115),(R u115 (R u99 Z1799 99) 115)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z6914 u74 74),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3821,(R (R Z7470 u77 77) u119 119),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z185,Z4205,(R (R (R Z7641 u21 21) u85 85) u123 123),Z185⟩,⟨Z1201,Z5150,Z1201,Z1201⟩,⟨Z2083,Z6158,Z2083,Z2083⟩,⟨Z3184,(R (R (R Z7112 u21 21) u85 85) u116 116),Z3184,Z3184⟩⟩,⟨⟨Z351,Z4623,Z351,Z351⟩,⟨(R (R Z1410 u83 83) u123 123),Z5272,(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,⟨(R u112 Z2279 112),(R (R Z6454 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3412,(R (R (R Z7223 u74 74) u83 83) u119 119),Z3412,Z3412⟩⟩,⟨⟨Z591,Z4865,Z591,Z591⟩,⟨(R u96 Z1602 96),Z5526,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2462 48),(R Z6773 u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3633,(R Z7356 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5029,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u99 Z1848 99),Z5785,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2810 u51 51),(R Z6960 u83 83),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3856,(R (R Z7502 u21 21) u85 85),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4301,(R (R (R (R Z7674 u21 21) u85 85) u116 116) u119 119),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u96 Z1244 96),Z5182,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2145,(R Z6244 u83 83),Z2145,Z2145⟩,⟨Z3234,(R Z7135 u123 123),Z3234,Z3234⟩⟩,⟨⟨Z401,Z4711,Z401,Z401⟩,⟨(R u96 Z1452 96),Z5328,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2333,(R (R (R Z6485 u21 21) u85 85) u123 123),Z2333,Z2333⟩,⟨Z3437,(R (R Z7246 u74 74) u123 123),Z3437,Z3437⟩⟩,⟨⟨(R Z639 u9 9),Z4911,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1645 96),Z5565,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2487 112),(R (R (R Z6823 u21 21) u85 85) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3703,(R Z7408 u77 77),Z3703,Z3703⟩⟩,⟨⟨(R Z958 u51 51),Z5061,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1937,Z5870,Z1937,Z1937⟩,⟨Z2984,Z7017,Z2984,Z2984⟩,⟨Z3878,(R Z7527 u119 119),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4037,(R Z7578 u83 83),(R u65 Z68 65)⟩,⟨(R Z1041 u116 116),Z5087,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z2003 u35 35) u37 37),Z6032,(R (R Z2003 u35 35) u37 37),(R (R Z2003 u35 35) u37 37)⟩,⟨Z3077,Z7063,Z3077,Z3077⟩⟩,⟨⟨Z293,Z4419,(R Z7729 u119 119),Z293⟩,⟨Z1321,Z5224,Z1321,Z1321⟩,⟨(R Z2188 u74 74),(R (R Z6328 u77 77) u116 116),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3322,(R Z7178 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z522,Z4762,Z522,Z522⟩,⟨(R u32 Z1532 32),Z5380,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2386 112),(R Z6672 u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3500,Z7310,Z3500,Z3500⟩⟩,⟨⟨Z736,Z4942,Z736,Z736⟩,⟨(R (R Z1737 u2 2) u50 50),Z5671,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z2749,(R Z6888 u83 83),Z2749,Z2749⟩,⟨Z3767,(R Z7437 u77 77),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4111,(R Z7626 u83 83),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1144 u85 85),Z5132,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u48 Z2048 48),(R Z6110 u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7091 u119 119),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R Z325 u3 3),Z4541,(R Z7823 u119 119),(R Z325 u3 3)⟩,⟨(R Z1359 u74 74),Z5257,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2247 48),(R Z6410 u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3359,(R Z7205 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z559,Z4820,Z559,Z559⟩,⟨(R u32 Z1574 32),Z5463,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2429 112),(R Z6746 u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3566,(R (R Z7338 u21 21) u85 85),Z3566,Z3566⟩⟩,⟨⟨(R Z773 u77 77),Z4999,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u115 (R u99 Z1810 99) 115),Z5746,(R u115 (R u99 Z1810 99) 115),(R u115 (R u99 Z1810 99) 115)⟩,⟨Z2789,Z6925,Z2789,Z2789⟩,⟨Z3829,(R (R Z7483 u77 77) u119 119),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z189,Z4231,(R (R Z7647 u21 21) u85 85),Z189⟩,⟨(R u32 Z1215 32),Z5156,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6184 u74 74) u83 83),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3192,(R (R (R Z7116 u21 21) u85 85) u123 123),Z3192,Z3192⟩⟩,⟨⟨Z356,Z4639,Z356,Z356⟩,⟨(R u32 Z1419 32),Z5285,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2286 112),(R (R Z6468 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3418,(R (R (R Z7227 u21 21) u74 74) u85 85),Z3418,Z3418⟩⟩,⟨⟨Z616,Z4885,Z616,Z616⟩,⟨(R u96 Z1606 96),Z5538,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2474 112),(R (R Z6787 u77 77) u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3641,Z7361,Z3641,Z3641⟩⟩,⟨⟨Z894,Z5038,Z894,Z894⟩,⟨(R Z1870 u116 116),Z5819,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2865,(R (R Z6975 u21 21) u85 85),Z2865,Z2865⟩,⟨Z3861,(R (R (R Z7508 u21 21) u85 85) u119 119),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z262,Z4335,(R (R Z7679 u21 21) u85 85),Z262⟩,⟨Z1255,Z5186,Z1255,Z1255⟩,⟨Z2156,Z6252,Z2156,Z2156⟩,⟨(R Z3260 u123 123),(R Z7154 u119 119),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u65 Z446 65),Z4721,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1466,Z5336,Z1466,Z1466⟩,⟨Z2348,(R (R Z6490 u21 21) u85 85),Z2348,Z2348⟩,⟨Z3446,(R (R Z7274 u74 74) u119 119),Z3446,Z3446⟩⟩,⟨⟨Z671,Z4918,Z671,Z671⟩,⟨(R u96 Z1649 96),Z5574,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2645,(R (R (R Z6827 u21 21) u85 85) u123 123),Z2645,Z2645⟩,⟨Z3710,(R (R (R Z7417 u77 77) u83 83) u116 116),Z3710,Z3710⟩⟩,⟨⟨Z989,Z5065,Z989,Z989⟩,⟨(R Z1948 u37 37),Z5954,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7032 u119 119) u123 123),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,⟨Z3885,(R Z7548 u119 119),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3991,(R Z7563 u119 119),(R u65 Z19 65)⟩,⟨Z1008,Z5070,Z1008,Z1008⟩,⟨(R u101 Z1955 101),(R Z5964 u74 74),(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z3005,(R (R Z7047 u74 74) u116 116),Z3005,Z3005⟩⟩,⟨⟨(R Z270 u2 2),Z4375,(R (R (R Z7684 u21 21) u85 85) u119 119),(R Z270 u2 2)⟩,⟨Z1283,Z5194,Z1283,Z1283⟩,⟨Z2165,(R Z6294 u77 77),Z2165,Z2165⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7162 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z472,Z4737,Z472,Z472⟩,⟨(R (R Z1513 u77 77) u85 85),Z5357,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨(R u48 Z2359 48),Z6543,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3460,(R (R (R Z7295 u21 21) u77 77) u85 85),Z3460,Z3460⟩⟩,⟨⟨Z680,Z4924,Z680,Z680⟩,⟨(R u96 Z1654 96),Z5583,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6842 u116 116),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3724,(R (R Z7422 u77 77) u83 83),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4057,(R Z7590 u83 83),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1119 u21 21),Z5101,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u101 (R u99 Z2016 99) 101),(R Z6052 u83 83),(R u101 (R u99 Z2016 99) 101),(R u101 (R u99 Z2016 99) 101)⟩,⟨(R (R Z3103 u116 116) u123 123),(R (R (R Z7070 u21 21) u77 77) u85 85),(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨Z298,Z4471,(R (R Z7755 u116 116) u119 119),Z298⟩,⟨Z1337,Z5234,Z1337,Z1337⟩,⟨(R Z2214 u35 35),(R Z6350 u83 83),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3327,(R (R (R Z7189 u74 74) u77 77) u83 83),Z3327,Z3327⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4774,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),Z5402,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2401,(R (R Z6696 u119 119) u123 123),Z2401,Z2401⟩,⟨Z3510,(R Z7321 u83 83),Z3510,Z3510⟩⟩,⟨⟨Z741,Z4973,Z741,Z741⟩,⟨(R (R Z1759 u97 97) u114 114),Z5694,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R Z2757 u50 50),(R Z6899 u123 123),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3793,(R Z7446 u77 77),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z177,Z4135,(R (R Z7632 u83 83) u123 123),Z177⟩,⟨Z1167,Z5141,Z1167,Z1167⟩,⟨(R u112 Z2065 112),(R (R Z6122 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3158,(R (R Z7101 u83 83) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z336,Z4577,(R (R Z7828 u119 119) u123 123),Z336⟩,⟨Z1380,Z5263,Z1380,Z1380⟩,⟨(R u48 Z2259 48),(R (R Z6434 u83 83) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3384,(R (R Z7213 u74 74) u123 123),Z3384,Z3384⟩⟩,⟨⟨Z564,Z4854,Z564,Z564⟩,⟨(R u32 Z1579 32),Z5497,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2434 112),(R Z6753 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3615,(R Z7347 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5013,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1834,Z5764,Z1834,Z1834⟩,⟨Z2797,(R (R Z6940 u77 77) u116 116),Z2797,Z2797⟩,⟨Z3843,(R Z7491 u83 83),Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z194,Z4249,(R (R (R Z7667 u21 21) u85 85) u116 116),Z194⟩,⟨(R u96 Z1229 96),Z5168,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6194 u74 74),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3206,(R Z7124 u119 119),Z3206,Z3206⟩⟩,⟨⟨Z377,Z4671,Z377,Z377⟩,⟨(R u32 Z1432 32),Z5302,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2311,(R (R Z6474 u21 21) u85 85),Z2311,Z2311⟩,⟨Z3427,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),Z3427,Z3427⟩⟩,⟨⟨Z626,Z4903,Z626,Z626⟩,⟨(R u32 Z1633 32),Z5545,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2479 112),Z6803,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3675,(R Z7387 u116 116),Z3675,Z3675⟩⟩,⟨⟨Z926,Z5046,Z926,Z926⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z5841,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨(R Z2892 u116 116),(R (R (R Z6980 u21 21) u85 85) u123 123),(R Z2892 u116 116),(R Z2892 u116 116)⟩,⟨Z3869,Z7515,Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4011,(R (R (R Z7571 u21 21) u83 83) u85 85),(R u65 Z25 65)⟩,⟨Z1027,Z5077,Z1027,Z1027⟩,⟨(R u101 Z1959 101),(R (R Z5981 u21 21) u85 85),(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7052 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z282,Z4391,(R Z7695 u123 123),Z282⟩,⟨(R (R Z1305 u81 81) u121 121),Z5202,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2176,(R (R (R Z6302 u21 21) u77 77) u85 85),Z2176,Z2176⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7166,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4745,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R (R Z1517 u77 77) u85 85),Z5368,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨(R u48 Z2363 48),(R Z6656 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3488,(R (R Z7301 u77 77) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4930,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1658 96),Z5592,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u49 Z2686 49),Z6866,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3759,(R (R (R (R Z7428 u21 21) u77 77) u85 85) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,Z4081,(R (R Z7612 u83 83) u116 116),Z141⟩,⟨Z1137,Z5110,Z1137,Z1137⟩,⟨(R u48 Z2032 48),(R Z6078 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3115,(R (R Z7080 u77 77) u123 123),Z3115,Z3115⟩⟩,⟨⟨Z308,Z4501,(R (R Z7764 u119 119) u123 123),Z308⟩,⟨Z1348,Z5242,Z1348,Z1348⟩,⟨(R u99 Z2226 99),Z6362,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3335,(R (R (R Z7196 u74 74) u77 77) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z544,Z4789,Z544,Z544⟩,⟨(R u96 Z1557 96),Z5411,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2406 48),Z6713,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3533,(R (R Z7328 u83 83) u119 119),Z3533,Z3533⟩⟩,⟨⟨Z746,Z4984,Z746,Z746⟩,⟨(R u99 Z1796 99),Z5706,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2776,(R (R Z6904 u74 74) u83 83),Z2776,Z2776⟩,⟨Z3810,(R (R Z7451 u77 77) u123 123),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z182,Z4165,(R (R Z7638 u21 21) u85 85),Z182⟩,⟨(R (R Z1198 u85 85) u119 119),Z5146,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u112 Z2073 112),Z6142,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3179,(R (R Z7107 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z348,Z4609,(R (R Z7839 u116 116) u119 119),Z348⟩,⟨(R Z1407 u83 83),Z5267,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u112 Z2273 112),(R (R Z6450 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3395,(R (R Z7217 u74 74) u83 83),Z3395,Z3395⟩⟩,⟨⟨Z569,Z4862,Z569,Z569⟩,⟨(R u96 Z1599 96),Z5505,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2453,(R (R Z6767 u21 21) u85 85),Z2453,Z2453⟩,⟨Z3619,(R Z7351 u123 123),Z3619,Z3619⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5019,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1844,Z5775,Z1844,Z1844⟩,⟨Z2807,Z6952,Z2807,Z2807⟩,⟨Z3852,(R (R Z7499 u83 83) u123 123),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R (R Z218 u21 21) u37 37),Z4275,(R (R (R Z7671 u21 21) u85 85) u123 123),(R (R Z218 u21 21) u37 37)⟩,⟨(R u96 Z1238 96),Z5177,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z6224 u74 74),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3211,Z7130,Z3211,Z3211⟩⟩,⟨⟨Z385,Z4695,Z385,Z385⟩,⟨(R u96 Z1446 96),Z5306,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2327,(R (R (R Z6480 u21 21) u85 85) u119 119),Z2327,Z2327⟩,⟨Z3433,(R Z7238 u74 74),Z3433,Z3433⟩⟩,⟨⟨Z633,Z4908,Z633,Z633⟩,⟨(R u32 Z1642 32),Z5560,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2483 112),(R (R Z6818 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3697,(R (R (R Z7399 u21 21) u77 77) u85 85),Z3697,Z3697⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5058,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R u101 (R Z1923 u97 97) 101) u117 117),Z5858,(R (R u101 (R Z1923 u97 97) 101) u117 117),(R (R u101 (R Z1923 u97 97) 101) u117 117)⟩,⟨Z2962,Z6994,Z2962,Z2962⟩,⟨Z3875,(R Z7520 u123 123),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4027,(R (R (R Z7575 u21 21) u83 83) u85 85),(R u65 Z64 65)⟩,⟨(R (R Z1038 u83 83) u116 116),Z5082,(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨Z1977,(R Z6008 u116 116),Z1977,Z1977⟩,⟨Z3054,Z7058,Z3054,Z3054⟩⟩,⟨⟨Z288,Z4407,Z7715,Z288⟩,⟨Z1315,Z5217,Z1315,Z1315⟩,⟨(R Z2185 u74 74),(R Z6310 u77 77),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3319,(R Z7174 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z512,Z4757,Z512,Z512⟩,⟨(R u32 Z1523 32),Z5377,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2377 112),(R (R Z6666 u116 116) u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3495,(R Z7307 u83 83),Z3495,Z3495⟩⟩,⟨⟨(R Z723 u74 74),Z4936,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1723,Z5649,Z1723,Z1723⟩,⟨Z2743,(R Z6873 u116 116),Z2743,Z2743⟩,⟨Z3763,(R (R (R (R Z7432 u21 21) u77 77) u85 85) u123 123),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z161,Z4105,(R (R Z7616 u83 83) u123 123),Z161⟩,⟨Z1141,Z5127,Z1141,Z1141⟩,⟨(R u48 Z2041 48),Z6092,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3131 u57 57),Z7088,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z320,Z4527,(R Z7820 u116 116),Z320⟩,⟨(R Z1356 u74 74),Z5254,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2238 u123 123),(R (R (R Z6403 u21 21) u83 83) u85 85),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3352,(R (R Z7202 u74 74) u83 83),Z3352,Z3352⟩⟩,⟨⟨Z551,Z4816,Z551,Z551⟩,⟨(R u96 Z1561 96),Z5430,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2410 48),(R (R Z6736 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3560,(R (R Z7333 u21 21) u85 85),Z3560,Z3560⟩⟩,⟨⟨Z768,Z4995,Z768,Z768⟩,⟨(R u115 (R u99 Z1801 99) 115),Z5743,(R u115 (R u99 Z1801 99) 115),(R u115 (R u99 Z1801 99) 115)⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z6919 u83 83),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3823,(R (R (R Z7477 u77 77) u116 116) u123 123),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z186,Z4211,(R (R Z7642 u21 21) u85 85),Z186⟩,⟨(R u32 Z1203 32),Z5151,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2084,(R (R Z6174 u74 74) u77 77),Z2084,Z2084⟩,⟨Z3189,(R (R Z7113 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨Z352,Z4627,Z352,Z352⟩,⟨(R (R Z1411 u83 83) u123 123),Z5273,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨(R u112 Z2280 112),(R (R Z6456 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3413,(R (R Z7224 u74 74) u83 83),Z3413,Z3413⟩⟩,⟨⟨Z600,Z4866,Z600,Z600⟩,⟨(R u96 Z1603 96),Z5529,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2471 48),(R Z6777 u123 123),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3635,(R Z7358 u119 119),Z3635,Z3635⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5030,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u99 Z1851 99),Z5813,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2813 u51 51),(R Z6964 u83 83),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3857,(R (R Z7505 u21 21) u85 85),Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z247,Z4303,(R (R (R (R Z7676 u21 21) u85 85) u116 116) u123 123),Z247⟩,⟨(R u96 Z1245 96),Z5183,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2146,(R (R Z6245 u21 21) u85 85),Z2146,Z2146⟩,⟨Z3235,Z7136,Z3235,Z3235⟩⟩,⟨⟨Z403,Z4715,Z403,Z403⟩,⟨(R u96 Z1456 96),Z5330,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u101 Z2335 101),(R (R (R Z6487 u21 21) u85 85) u123 123),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3439,(R Z7247 u74 74),Z3439,Z3439⟩⟩,⟨⟨(R Z640 u9 9),Z4914,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1646 96),Z5566,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u49 Z2500 49),(R (R Z6824 u21 21) u85 85),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3704,(R (R Z7409 u77 77) u123 123),Z3704,Z3704⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5062,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1941,Z5871,Z1941,Z1941⟩,⟨Z2985,(R Z7018 u119 119),Z2985,Z2985⟩,⟨Z3879,Z7528,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4039,(R Z7581 u83 83),(R u65 Z71 65)⟩,⟨Z1095,Z5091,Z1095,Z1095⟩,⟨(R u101 (R u99 Z2004 99) 101),Z6040,(R u101 (R u99 Z2004 99) 101),(R u101 (R u99 Z2004 99) 101)⟩,⟨Z3078,(R Z7064 u119 119),Z3078,Z3078⟩⟩,⟨⟨Z294,Z4429,(R Z7748 u116 116),Z294⟩,⟨Z1327,Z5225,Z1327,Z1327⟩,⟨Z2189,(R (R Z6334 u77 77) u119 119),Z2189,Z2189⟩,⟨Z3323,(R (R Z7182 u74 74) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z531,Z4763,Z531,Z531⟩,⟨(R u32 Z1533 32),Z5381,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2387 112),(R Z6676 u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3501,(R Z7316 u119 119),Z3501,Z3501⟩⟩,⟨⟨Z737,Z4946,Z737,Z737⟩,⟨Z1749,Z5679,Z1749,Z1749⟩,⟨Z2750,(R (R Z6889 u21 21) u85 85),Z2750,Z2750⟩,⟨Z3769,(R (R Z7438 u77 77) u116 116),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4113,(R (R (R Z7628 u83 83) u119 119) u123 123),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1145 u85 85),Z5133,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u48 Z2050 48),(R Z6112 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7093 u123 123),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R Z326 u3 3),Z4543,Z7824,(R Z326 u3 3)⟩,⟨Z1360,Z5258,Z1360,Z1360⟩,⟨(R u48 Z2248 48),(R Z6422 u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3361,(R Z7208 u74 74),Z3361,Z3361⟩⟩,⟨⟨Z560,Z4825,Z560,Z560⟩,⟨(R u32 Z1575 32),Z5469,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2430 112),(R Z6748 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3579,(R (R (R Z7339 u21 21) u85 85) u119 119),Z3579,Z3579⟩⟩,⟨⟨(R Z774 u77 77),Z5000,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u115 (R u99 Z1811 99) 115),Z5749,(R u115 (R u99 Z1811 99) 115),(R u115 (R u99 Z1811 99) 115)⟩,⟨Z2790,(R Z6926 u116 116),Z2790,Z2790⟩,⟨Z3830,(R (R Z7485 u77 77) u119 119),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z190,Z4235,(R (R (R Z7648 u21 21) u85 85) u119 119),Z190⟩,⟨(R u32 Z1216 32),Z5160,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2110,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2110,Z2110⟩,⟨Z3193,(R (R Z7117 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z357,Z4643,Z357,Z357⟩,⟨(R u32 Z1420 32),Z5287,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2287 112),(R (R (R Z6469 u21 21) u85 85) u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3420,(R (R (R Z7228 u21 21) u74 74) u85 85),Z3420,Z3420⟩⟩,⟨⟨(R Z617 u74 74),Z4888,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1607 96),Z5539,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2475 112),(R (R Z6794 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3654,(R Z7377 u116 116),Z3654,Z3654⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5040,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u101 Z1899 101),Z5833,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2866,(R (R (R Z6976 u21 21) u85 85) u116 116),Z2866,Z2866⟩,⟨Z3862,(R (R Z7509 u21 21) u85 85),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z263,Z4355,(R (R (R Z7680 u21 21) u85 85) u123 123),Z263⟩,⟨(R (R Z1278 u9 9) u57 57),Z5188,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2158,Z6254,Z2158,Z2158⟩,⟨(R (R Z3262 u119 119) u123 123),Z7155,(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨(R u65 Z447 65),Z4727,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1485,Z5337,Z1485,Z1485⟩,⟨(R u48 Z2349 48),(R (R Z6492 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3451,(R (R Z7276 u74 74) u123 123),Z3451,Z3451⟩⟩,⟨⟨Z676,Z4920,Z676,Z676⟩,⟨(R u96 Z1650 96),Z5576,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2646,(R (R Z6828 u21 21) u85 85),Z2646,Z2646⟩,⟨Z3715,(R (R Z7418 u77 77) u83 83),Z3715,Z3715⟩⟩,⟨⟨Z992,Z5066,Z992,Z992⟩,⟨Z1950,Z5956,Z1950,Z1950⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7038 u74 74) u77 77),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,⟨Z3886,Z7549,Z3886,Z3886⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28407 ok28407)
