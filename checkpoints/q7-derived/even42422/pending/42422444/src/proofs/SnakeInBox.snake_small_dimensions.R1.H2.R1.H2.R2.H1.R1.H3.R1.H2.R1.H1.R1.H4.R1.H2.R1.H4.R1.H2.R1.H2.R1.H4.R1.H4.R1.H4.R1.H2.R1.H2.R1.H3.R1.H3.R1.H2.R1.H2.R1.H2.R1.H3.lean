import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s21673 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 88520082333708) (lf 1138821) (lf 1138821)) (node (lf 516143) (lf 747675611656667150) (lf 516143) (lf 516143)) (lf 14027399313) (lf 3490125)) (node (node (lf 43433863553039) (lf 1157533966891794468) (lf 43433863553039) (lf 43433863553039)) (node (lf 8254873627) (lf 8560181047596826542106) (lf 8254873627) (lf 8254873627)) (lf 6241820701) (lf 8043699236229295472668)) (node (node (lf 32437673631771) (lf 7231763262812585050120) (lf 32437673631771) (lf 32437673631771)) (node (lf 5637734469) (lf 8560199068592405823526) (lf 5637734469) (lf 5637734469)) (lf 1941613) (lf 9297969755648862617644)) (node (node (lf 98967322140804) (lf 738667308058443788) (lf 98967322140804) (lf 98967322140804)) (lf 1679437) (lf 68177976049722) (lf 8855337977568157040698))) (node (node (node (lf 40134926082057) (lf 1157503178955145228) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703081) (lf 8560181040999756775438) (lf 7583703081) (lf 7583703081)) (lf 14832804037) (lf 3457393)) (node (node (lf 1187857) (lf 141298385240102) (lf 1187857) (lf 1187857)) (node (lf 12685107373) (lf 84670315135002) (lf 12685107373) (lf 12685107373)) (lf 6376087583) (lf 8043681222930297585694)) (node (node (lf 837756402579759242) (lf 693629117324804104) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 117661570236615) (lf 1062958370958917682) (lf 117661570236615) (lf 117661570236615)) (lf 138554371571884) (lf 9372062976718496792620)) (node (node (lf 26940786663433) (lf 1062926485121548300) (lf 26940786663433) (lf 26940786663433)) (lf 130306960629963) (lf 1056881) (lf 9372062984415078187066))) (node (node (node (lf 10403045515) (lf 1157515273717448718) (lf 10403045515) (lf 10403045515)) (node (lf 1482805) (lf 7305649328194964455450) (lf 1482805) (lf 1482805)) (lf 5973401685) (lf 7600842263873569800208)) (node (node (lf 10537345157) (lf 1157536168196784198) (lf 10537345157) (lf 10537345157)) (node (lf 12819325111) (lf 882795694703280164) (lf 12819325111) (lf 12819325111)) (lf 761937) (lf 8043564134837543878696)) (node (node (lf 34636696870927) (lf 74774575726600) (lf 34636696870927) (lf 34636696870927)) (node (lf 99135754527527676485861384) (lf 891820486546735172) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1153054011328954544) (lf 9371864819434403758126)) (node (node (lf 6789194545579406164104) (lf 909804098730672140) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5302214727) (lf 3424531) (lf 8855365009061525962828))) (node (node (node (lf 112711552835723) (lf 882794047985975322) (lf 112711552835723) (lf 112711552835723)) (node (lf 8120639529) (lf 882790193923768346) (lf 8120639529) (lf 8120639529)) (lf 1794139) (lf 9371765728147973521432)) (node (node (lf 14429905055) (lf 141303082811500) (lf 14429905055) (lf 14429905055)) (node (lf 1564833) (lf 891803990382493734) (lf 1564833) (lf 1564833)) (lf 1712289) (lf 9150512894450206359592)) (node (node (lf 270361) (lf 639588116256112652) (lf 270361) (lf 270361)) (node (lf 8560226109437932765320) (lf 1062960570519355466) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 69277219209270) (lf 9371846808334429126708)) (node (node (lf 90673421238059478307602444) (lf 738668407570071566) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 999913480378695822) (lf 3522857) (lf 9372026969911710318676)))) (node (node (node (node (lf 11074084997) (lf 17247928353) (lf 11074084997) (lf 11074084997)) (node (lf 105015105872015) (lf 1044913185855258638) (lf 105015105872015) (lf 105015105872015)) (lf 1761493) (lf 3539285)) (node (node (lf 87420906365067) (lf 141298250989604) (lf 87420906365067) (lf 87420906365067)) (node (lf 104466222637210) (lf 891797396802551834) (lf 104466222637210) (lf 104466222637210)) (lf 14832853205) (lf 9298140883638609985564)) (node (node (lf 50031738724379) (lf 8707502788712033533960) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111478853765) (lf 909818392381833254) (lf 117111478853765) (lf 117111478853765)) (lf 68726792233005) (lf 9371783753541599313964)) (node (node (lf 3087335463) (lf 747674507313201164) (lf 3087335463) (lf 3087335463)) (lf 59928551710789) (lf 68727329366077) (lf 8043699252721969889338))) (node (node (node (lf 110512261111941) (lf 76969169657868) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879702673) (lf 8560199055398266290190) (lf 11879702673) (lf 11879702673)) (lf 14832804037) (lf 3424633)) (node (node (lf 26939175854089) (lf 141302814277682) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685058205) (lf 7231871364596804927524) (lf 12685058205) (lf 12685058205)) (lf 6375989279) (lf 8043735266125826129950)) (node (node (lf 981886983952621706) (lf 7453223270889304653832) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1646665) (lf 1044946171204288562) (lf 1646665) (lf 1646665)) (lf 7583948847) (lf 9150404811357684154414)) (node (node (lf 57727112224777) (lf 7305793435686459179020) (lf 57727112224777) (lf 57727112224777)) (lf 121509793800333) (lf 2105585) (lf 9298077857433082495048))) (node (node (node (lf 1155085) (lf 1157533965415399438) (lf 1155085) (lf 1155085)) (node (lf 12685058213) (lf 738675009069023258) (lf 12685058213) (lf 12685058213)) (lf 5973385241) (lf 9297996761853464100880)) (node (node (lf 14295441541) (lf 108859839004705) (lf 14295441541) (lf 14295441541)) (node (lf 12819292319) (lf 8707755005684329529380) (lf 12819292319) (lf 12819292319)) (lf 1827033) (lf 9371729708147047514152)) (node (node (lf 10551960982613844549658) (lf 7453376393276635529224) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 110514274869385) (lf 1062957272118689860) (lf 110514274869385) (lf 110514274869385)) (lf 68727329169461) (lf 9371873826633658515502)) (node (node (lf 3959808045) (lf 6051225688587089690638) (lf 3959808045) (lf 3959808045)) (lf 52232104501263) (lf 3473689) (lf 9298239989218691383372))) (node (node (node (lf 112711552868493) (lf 1157536165243994138) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639129) (lf 1062934181702942746) (lf 12416639129) (lf 12416639129)) (lf 14832853195) (lf 9371873814539030609944)) (node (node (lf 14362787992) (lf 17247977588) (lf 14362787992) (lf 14362787992)) (node (lf 1548449) (lf 91267250143270) (lf 1548449) (lf 1548449)) (lf 66528037642281) (lf 9298239969427482083368)) (node (node (lf 1319065) (lf 8707502790911056789516) (lf 1319065) (lf 1319065)) (lf 1663051) (lf 66528306077753) (lf 9372062981116543303732)) (node (node (lf 130303739076749) (lf 8560027918612425900046) (lf 130303739076749) (lf 130303739076749)) (lf 7583965263) (lf 3424565) (lf 9372026971011221946454)))) (node (node (node (node (lf 13221601413) (lf 1157532865501102088) (lf 13221601413) (lf 13221601413)) (node (lf 855780697969049742) (lf 7305793436785970806798) (lf 855780697969049742) (lf 855780697969049742)) (lf 1744981) (lf 3408225)) (node (node (lf 113810124955787) (lf 91268122558502) (lf 113810124955787) (lf 113810124955787)) (node (lf 4094124061) (lf 909811795043631130) (lf 4094124061) (lf 4094124061)) (lf 14832804045) (lf 9372080982320913285148)) (node (node (lf 6107389979) (lf 6051225685288554807304) (lf 6107389979) (lf 6107389979)) (node (lf 116561655931012) (lf 909834881834975282) (lf 116561655931012) (lf 116561655931012)) (lf 68177036410924) (lf 8855355984270085161004)) (node (node (lf 100067236446375) (lf 8560036924712169029644) (lf 100067236446375) (lf 100067236446375)) (lf 100344237589254090412032012) (lf 1153060608667254972) (lf 8855419042361449857082))) (node (node (node (lf 756688309946753156) (lf 1157533965281181708) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16174686381) (lf 8707908115977032499214) (lf 16174686381) (lf 16174686381)) (lf 1540282755513507910) (lf 3416479)) (node (node (lf 82209907429036952849055752) (lf 17247977522) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091037) (lf 882795691481907236) (lf 16980091037) (lf 16980091037)) (lf 17114587351) (lf 9298140884738121613342)) (node (node (lf 85837127663781805736280076) (lf 7453232278088559411208) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 40136939708425) (lf 111058862293042) (lf 40136939708425) (lf 40136939708425)) (lf 7516831790) (lf 8855274920576303972398)) (node (node (lf 92919941079177) (lf 882782500966400012) (lf 92919941079177) (lf 92919941079177)) (lf 8707800064226900869260) (lf 3514795) (lf 9371873840927309676616))) (node (node (node (lf 42334217805837) (lf 78073110470670) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639143) (lf 7231871359099246788634) (lf 12416639143) (lf 12416639143)) (lf 14564384981) (lf 9371873810140984098832)) (node (node (lf 14295670917) (lf 1157554860163170378) (lf 14295670917) (lf 14295670917)) (node (lf 516153) (lf 8560199067492894195748) (lf 516153) (lf 516153)) (lf 1810649) (lf 9371783751342576058408)) (node (node (lf 14966579355) (lf 8707773004689676255240) (lf 14966579355) (lf 14966579355)) (node (lf 128106595147913) (lf 8707773038774536716358) (lf 128106595147913) (lf 128106595147913)) (lf 68177573347380) (lf 9150666020136072118318)) (node (node (lf 1417261) (lf 7305604285601620901902) (lf 1417261) (lf 1417261)) (lf 114912858267791) (lf 3391773) (lf 9372081008709192351820))) (node (node (node (lf 7526974222789667537028) (lf 141297579884570) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416524441) (lf 7305793443383040573466) (lf 12416524441) (lf 12416524441)) (lf 14698504347) (lf 6346391615862070296604)) (node (node (lf 10330573028833030774792) (lf 630578717978099720) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105529) (lf 8560172046994641551398) (lf 2105529) (lf 2105529)) (lf 61579698176040) (lf 9372080988917983051816)) (node (node (lf 2953117733) (lf 6125012663782550487052) (lf 2953117733) (lf 2953117733)) (lf 120410416455883) (lf 140754200363192) (lf 9371864823832450269238)) (node (node (lf 1062952877965025420) (lf 747675606824828942) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 7583965201) (lf 3473729) (lf 9372026973210245202010)))) (node (node (node (node (lf 1122313) (lf 1157554855733985288) (lf 1122313) (lf 1122313)) (node (lf 3288703017) (lf 882783600075374606) (lf 3288703017) (lf 3288703017)) (lf 1531287651155116117) (lf 3539297)) (node (node (lf 927828394321764490) (lf 1157552658723962918) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4094009373) (lf 1044919783864991770) (lf 4094009373) (lf 4094009373)) (lf 14832738461) (lf 9371765731446508404766)) (node (node (lf 120407060603019) (lf 7305604282303086018568) (lf 120407060603019) (lf 120407060603019)) (node (lf 5235081287) (lf 107760058925106) (lf 5235081287) (lf 5235081287)) (lf 139104127393965) (lf 8855364991469339918380)) (node (node (lf 1384489) (lf 882782497342373900) (lf 1384489) (lf 1384489)) (lf 130306155323595) (lf 140754602934462) (lf 9150666026733141884986))) (node (node (node (lf 7379454317793767399556) (lf 141296640376844) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3691421747) (lf 78073513803790) (lf 3691421747) (lf 3691421747)) (lf 14967038151) (lf 3383707)) (node (node (lf 7674638256168252850312) (lf 1157554859760517188) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8523341883) (lf 1062939679261081636) (lf 8523341883) (lf 8523341883)) (lf 17114587295) (lf 9372080983420424912926)) (node (node (lf 14832345243) (lf 882780298319118344) (lf 14832345243) (lf 14832345243)) (node (lf 57730333745221) (lf 129750560243762) (lf 57730333745221) (lf 57730333745221)) (lf 7584161841) (lf 8855337970971087274030)) (node (node (lf 128104447402121) (lf 891789700221157388) (lf 128104447402121) (lf 128104447402121)) (lf 1695823) (lf 3440913) (lf 9372026963314640552008))) (node (node (node (lf 95117487743115) (lf 141296774627342) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825655833) (lf 8707610884998695272474) (lf 3825655833) (lf 3825655833)) (lf 14564368585) (lf 9372080975723843518480)) (node (node (lf 116560313417860) (lf 1157554862176436328) (lf 116560313417860) (lf 116560313417860)) (node (lf 96718788214909369626001440) (lf 1044925281691566116) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1777873) (lf 9371846801737359360040)) (node (node (lf 8191210140627843104910) (lf 74774978920456) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 119310502109321) (lf 1062958371630317638) (lf 119310502109321) (lf 119310502109321)) (lf 69826975031351) (lf 9372080992216517935150)) (node (node (lf 7315234853) (lf 693632415725469710) (lf 7315234853) (lf 7315234853)) (lf 999913480378728646) (lf 3522845) (lf 9372062995410194464846))) (node (node (node (lf 7527046286980976582788) (lf 84671053381658) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 4228341787) (lf 882790197145141274) (lf 4228341787) (lf 4228341787)) (lf 8389369947) (lf 9371720694350722990108)) (node (node (lf 1777817) (lf 5682236760618164142088) (lf 1777817) (lf 1777817)) (node (lf 9445588753034933305504) (lf 882796794617561126) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 136355549880488) (lf 9297942734051098345516)) (node (node (lf 95119098552453) (lf 8707556834106585333772) (lf 95119098552453) (lf 95119098552453)) (lf 119860593524939) (lf 68727731871803) (lf 9372062982216054931510)) (node (node (lf 401455) (lf 8560036925811680657422) (lf 401455) (lf 401455)) (lf 14027448465) (lf 3457353) (lf 9298276037806919712880))))) (node (node (node (node (node (lf 1130628) (lf 141296773898254) (lf 1130628) (lf 1130628)) (node (lf 385039) (lf 882783596854001678) (lf 385039) (lf 385039)) (lf 16174948497) (lf 3391829)) (node (node (lf 25290780835855) (lf 1157536165915082788) (lf 25290780835855) (lf 25290780835855)) (node (lf 94905178124558541550665754) (lf 8707755000186771390490) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8389369933) (lf 9371864809538799108124)) (node (node (lf 50029859676187) (lf 7305550239107557474312) (lf 50029859676187) (lf 50029859676187)) (node (lf 5637767237) (lf 8707773021182350671910) (lf 5637767237) (lf 5637767237)) (lf 68727060930637) (lf 9371765739143089799212)) (node (node (lf 98967590576260) (lf 7305649320498383061004) (lf 98967590576260) (lf 98967590576260)) (lf 44535388921925) (lf 69277487677498) (lf 9150485882748046737466))) (node (node (node (lf 39585103151113) (lf 725164211797442572) (lf 39585103151113) (lf 39585103151113)) (node (lf 7583703057) (lf 891790799330131982) (lf 7583703057) (lf 7583703057)) (lf 1810645) (lf 3482023)) (node (node (lf 9346855575561) (lf 111055640870945) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107357) (lf 84670583570458) (lf 12685107357) (lf 12685107357)) (lf 6376054863) (lf 8043699237328807100446)) (node (node (lf 981871590655615114) (lf 693629117593239560) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 13826064583) (lf 108859436351538) (lf 13826064583) (lf 13826064583)) (lf 1135039063399170220) (lf 9372080991117006307372)) (node (node (lf 31338833174537) (lf 76973598982156) (lf 31338833174537) (lf 31338833174537)) (lf 130305886871693) (lf 2105599) (lf 9372080998813587701818))) (node (node (node (lf 13624270987) (lf 1157516373229092878) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 7453223280784909303834) (lf 64324987412517) (lf 64324987412517)) (lf 8120901719) (lf 9371765723749927010320)) (node (node (lf 12147990681) (lf 1157552660871446598) (lf 12147990681) (lf 12147990681)) (node (lf 12819325103) (lf 882795694837497892) (lf 12819325103) (lf 12819325103)) (lf 729169) (lf 8855220874082240544808)) (node (node (lf 52228882915343) (lf 74774709944328) (lf 52228882915343) (lf 52228882915343)) (node (lf 114912455614661) (lf 909834885056249924) (lf 114912455614661) (lf 114912455614661)) (lf 68727597867093) (lf 8855364992568851546158)) (node (node (lf 8560118009301034123428) (lf 8707908114877520871436) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 43435743043599) (lf 3375385) (lf 9298086866831360507980))) (node (node (node (lf 86321394720901) (lf 1157532866709061658) (lf 86321394720901) (lf 86321394720901)) (node (lf 8120639513) (lf 891797393312727066) (lf 8120639513) (lf 8120639513)) (lf 67626206978123) (lf 8043618169236979400728)) (node (node (lf 12215107736) (lf 141303082827884) (lf 12215107736) (lf 12215107736)) (node (lf 2105535) (lf 909818389160411174) (lf 2105535) (lf 2105535)) (lf 9445732885817342951584) (lf 9371873823335123632168)) (node (node (lf 270353) (lf 7231763265011608305676) (lf 270353) (lf 270353)) (node (lf 8560262138234951729288) (lf 1062960570922008650) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 2039929) (lf 9371864822732938641460)) (node (node (lf 130304007577765) (lf 7231862345302922264590) (lf 130304007577765) (lf 130304007577765)) (lf 999912930287337614) (lf 3391789) (lf 9298276022413756923988)))) (node (node (node (node (lf 13221568645) (lf 1157502079175065608) (lf 13221568645) (lf 13221568645)) (node (lf 855780697969049742) (lf 1062927584633176078) (lf 855780697969049742) (lf 855780697969049742)) (lf 1794261) (lf 3359063)) (node (node (lf 96216999387275) (lf 90170759004196) (lf 96216999387275) (lf 96216999387275)) (node (lf 104466222637210) (lf 8560199061995336056858) (lf 104466222637210) (lf 104466222637210)) (lf 14832853197) (lf 9371927859933582409756)) (node (node (lf 3959676955) (lf 639585921662042120) (lf 3959676955) (lf 3959676955)) (node (lf 116561924391109) (lf 1062940779712708646) (lf 116561924391109) (lf 116561924391109)) (lf 68177238007884) (lf 7527172396562072010796)) (node (node (lf 3624206375) (lf 7231871351402665394188) (lf 3624206375) (lf 3624206375)) (lf 42336231399437) (lf 114852675792889672121417788) (lf 9298077849736501100602))) (node (node (node (lf 110511187435657) (lf 76974471397388) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686383) (lf 909805197839646734) (lf 16174686383) (lf 16174686383)) (lf 1761367) (lf 3449251)) (node (node (lf 44531361898505) (lf 141303082745906) (lf 44531361898505) (lf 44531361898505)) (node (lf 16980091061) (lf 7305658340891777351716) (lf 16980091061) (lf 16980091061)) (lf 14967070935) (lf 8043744273325080887326)) (node (node (lf 1286173) (lf 738665113867026440) (lf 1286173) (lf 1286173)) (node (lf 44535120453701) (lf 1062960569982206002) (lf 44535120453701) (lf 44535120453701)) (lf 8523472943) (lf 7379535394676855488558)) (node (node (lf 89464347826477860678565896) (lf 7453367388276404027404) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 130305886822541) (lf 3416479) (lf 9371864833728054919240))) (node (node (node (lf 24740957921293) (lf 1157536164438687758) (lf 24740957921293) (lf 24740957921293)) (node (lf 103366442524836) (lf 738675009203240986) (lf 103366442524836) (lf 103366442524836)) (lf 8120901705) (lf 9371783738148436525072)) (node (node (lf 14295670937) (lf 108860309192774) (lf 14295670937) (lf 14295670937)) (node (lf 12819226783) (lf 891802893958037540) (lf 12819226783) (lf 12819226783)) (lf 1827025) (lf 9371765736944066543656)) (node (node (lf 10551960982613844549646) (lf 8707754990291166740488) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 128107132035271) (lf 1062957272387125316) (lf 128107132035271) (lf 128107132035271)) (lf 68177774944340) (lf 9150548926545760272430)) (node (node (lf 376876) (lf 6125012664882062114830) (lf 376876) (lf 376876)) (lf 5302181903) (lf 3490073) (lf 9372026965513663807564))) (node (node (node (lf 112711552835717) (lf 1157552657918656538) (lf 112711552835717) (lf 112711552835717)) (node (lf 16711622839) (lf 84670180376602) (lf 16711622839) (lf 16711622839)) (lf 14832853147) (lf 9372026936926361485336)) (node (node (lf 14362787998) (lf 17247977590) (lf 14362787998) (lf 14362787998)) (node (lf 2105533) (lf 91267384360998) (lf 2105533) (lf 2105533)) (lf 62129453998121) (lf 9372026945722454507560)) (node (node (lf 1319057) (lf 639588120685297676) (lf 1319057) (lf 1319057)) (lf 5235114059) (lf 113643749955258445950812216) (lf 9372080995515052818484)) (node (node (lf 846773498580074636) (lf 8707601871202370748430) (lf 846773498580074636) (lf 846773498580074636)) (lf 7583965261) (lf 3359035) (lf 9372062999808240975958)))) (node (node (node (node (lf 1351813) (lf 1157533965012746248) (lf 1351813) (lf 1351813)) (node (lf 3288719405) (lf 7453367389375915655182) (lf 3288719405) (lf 3288719405)) (lf 64327403610181) (lf 3440993)) (node (node (lf 113811198697611) (lf 1157532867514368038) (lf 113811198697611) (lf 113811198697611)) (node (lf 8389107771) (lf 909811795312066586) (lf 8389107771) (lf 8389107771)) (lf 16980353237) (lf 6862963501421172195358)) (node (node (lf 87421711769739) (lf 6125012661583527231496) (lf 87421711769739) (lf 87421711769739)) (node (lf 116561924366468) (lf 1044942872669356082) (lf 116561924366468) (lf 116561924366468)) (lf 139104396091597) (lf 9150503889449974857772)) (node (node (lf 11678318759) (lf 8707610877302113878028) (lf 11678318759) (lf 11678318759)) (lf 100344827939109294114947084) (lf 8523833463) (lf 9150566947541339553850))) (node (node (node (lf 900803498022609028) (lf 1157552656979132428) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879653521) (lf 1062927585170522126) (lf 11879653521) (lf 11879653521)) (lf 14564384967) (lf 3441021)) (node (node (lf 79724190736521) (lf 1157533969039278148) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228341815) (lf 891802890870865956) (lf 4228341815) (lf 4228341815)) (lf 14967038111) (lf 9371927861033094037534)) (node (node (lf 10478164998020239958028) (lf 8707610875103090622472) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 57729259986953) (lf 1062977062656868402) (lf 57729259986953) (lf 57729259986953)) (lf 8456355886) (lf 9297996778346138517550)) (node (node (lf 128104447402149) (lf 7453376395475658784780) (lf 128104447402149) (lf 128104447402149)) (lf 8707854109071898132620) (lf 3547567) (lf 9371900862525073948744))) (node (node (node (lf 41784394776589) (lf 78073983565838) (lf 41784394776589) (lf 41784394776589)) (node (lf 12819292327) (lf 7305658335394219212826) (lf 12819292327) (lf 12819292327)) (lf 14564384969) (lf 9371900831738748370960)) (node (node (lf 98966516727940) (lf 141300801110090) (lf 98966516727940) (lf 98966516727940)) (node (lf 516145) (lf 909817292467552292) (lf 516145) (lf 516145)) (lf 1810641) (lf 7527172394363048755240)) (node (node (lf 105014032031887) (lf 909801899304763400) (lf 105014032031887) (lf 105014032031887)) (node (lf 128107132035269) (lf 909835984165224518) (lf 128107132035269) (lf 128107132035269)) (lf 69827109511255) (lf 9298239972726016966702)) (node (node (lf 3288703013) (lf 7453178238191565750286) (lf 3288703013) (lf 3288703013)) (lf 122609439695047) (lf 3440925) (lf 9150666037728258162766))) (node (node (node (lf 7527046280383705464964) (lf 88521021767706) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711622809) (lf 7453367395972985421850) (lf 16711622809) (lf 16711622809)) (lf 999920078253801626) (lf 6862900449926877265948)) (node (node (lf 10330573028833030774792) (lf 7453115184498247565320) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1450145) (lf 8707745999584586399782) (lf 1450145) (lf 1450145)) (lf 65977744687144) (lf 7527055302971760164908)) (node (node (lf 3489988645) (lf 693631311784656908) (lf 3489988645) (lf 3489988645)) (lf 113813212455051) (lf 140754200232120) (lf 9371873831031705026614)) (node (node (lf 1062952877763625100) (lf 7231871352502177021966) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 14027448525) (lf 3506497) (lf 9298276025712291807322)))) (node (node (node (node (lf 22541666230281) (lf 141296371925000) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288702993) (lf 882783600209592334) (lf 3288702993) (lf 3288702993)) (lf 12544308438262711230532) (lf 3375473)) (node (node (lf 927837190414786698) (lf 1157554857747251238) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8389107757) (lf 1044919784133427226) (lf 8389107757) (lf 8389107757)) (lf 16980353181) (lf 8043618172535514284062)) (node (node (lf 120409073885339) (lf 7453178234893030866952) (lf 120409073885339) (lf 120409073885339)) (node (lf 5771952199) (lf 107760327360562) (lf 5771952199) (lf 5771952199)) (lf 138554573168844) (lf 9298086849239174463532)) (node (node (lf 26940786663461) (lf 891789696731332620) (lf 26940786663461) (lf 26940786663461)) (lf 121509793849541) (lf 2105473) (lf 9298239979323086733370))) (node (node (node (lf 9597722763) (lf 141296640409612) (lf 9597722763) (lf 9597722763)) (node (lf 3959857203) (lf 6125057707475405668378) (lf 3959857203) (lf 3959857203)) (lf 1827031) (lf 9371648630159615164432)) (node (node (lf 7674638256168252833928) (lf 141300398456900) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228309039) (lf 90167872733220) (lf 4228309039) (lf 4228309039)) (lf 778333) (lf 8855211866882985787432)) (node (node (lf 103914386186381) (lf 891787497708077064) (lf 103914386186381) (lf 103914386186381)) (node (lf 48933166948361) (lf 8188231730) (lf 48933166948361) (lf 48933166948361)) (lf 111225898279994892218925104) (lf 9150485876150976970798)) (node (node (lf 101716168319113) (lf 8560199054298754662412) (lf 101716168319113) (lf 101716168319113)) (lf 44535523139655) (lf 3457297) (lf 9298276015816687157320))) (node (node (node (lf 112709673787531) (lf 738678859909857306) (lf 112709673787531) (lf 112709673787531)) (node (lf 8120639543) (lf 747682208323780634) (lf 8120639543) (lf 8120639543)) (lf 16711885001) (lf 8043483061248158040088)) (node (node (lf 12282224793) (lf 141302814376040) (lf 12282224793) (lf 12282224793)) (node (lf 1564861) (lf 1062939680201080868) (lf 1564861) (lf 1564861)) (lf 2105561) (lf 8855355982071061905448)) (node (node (lf 1318945) (lf 5682236762817187397644) (lf 1318945) (lf 1318945)) (node (lf 128106595131529) (lf 1062958371898753094) (lf 128106595131529) (lf 128106595131529)) (lf 69277286588502) (lf 9371765743541136310324)) (node (node (lf 4094009357) (lf 693632415859687438) (lf 4094009357) (lf 4094009357)) (lf 8191291231262545068174) (lf 3359007) (lf 9372081009808703979598))) (node (node (node (lf 1171471) (lf 141297579933722) (lf 1171471) (lf 1171471)) (node (lf 3959840795) (lf 882790197279359002) (lf 3959840795) (lf 3959840795)) (lf 6241869853) (lf 9371765730346996776988)) (node (node (lf 12416393353) (lf 6051171642093026263048) (lf 12416393353) (lf 12416393353)) (node (lf 1613893) (lf 7453376409769309945894) (lf 1613893) (lf 1613893)) (lf 131957033337000) (lf 9371729710346070769708)) (node (node (lf 99517145063557) (lf 693631316213841932) (lf 99517145063557) (lf 99517145063557)) (lf 113263389532298) (lf 69827243499579) (lf 9372080996614564446262)) (node (node (lf 4228243495) (lf 8707610878401625505806) (lf 4228243495) (lf 4228243495)) (lf 14027432137) (lf 3490121) (lf 9372063014101892137072))))) (node (node (node (node (node (lf 9463472261) (lf 141302814277665) (lf 9463472261) (lf 9463472261)) (node (lf 3154436111) (lf 891790796242960398) (lf 3154436111) (lf 3154436111)) (lf 8855378520966094717072) (lf 3424597)) (node (node (lf 42884040622095) (lf 1157552658589745188) (lf 42884040622095) (lf 42884040622095)) (node (lf 104466222637210) (lf 891797396399898650) (lf 104466222637210) (lf 104466222637210)) (lf 6241755165) (lf 8855419025868775440412)) (node (node (lf 3959660571) (lf 7453124191697502322696) (lf 3959660571) (lf 3959660571)) (node (lf 117111747322053) (lf 909818391979180070) (lf 117111747322053) (lf 117111747322053)) (lf 68727060930605) (lf 7527109346167288709164)) (node (node (lf 1368103) (lf 7453223273088327909388) (lf 1368103) (lf 1368103)) (lf 59928820162635) (lf 2072701) (lf 9298059835337991585850))) (node (node (node (lf 84122371432581) (lf 1157515273583230988) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879702701) (lf 891790799464349710) (lf 11879702701) (lf 11879702701)) (lf 1745093) (lf 3506545)) (node (node (lf 26939175854093) (lf 111059332055090) (lf 26939175854093) (lf 26939175854093)) (node (lf 16980091067) (lf 84670583586842) (lf 16980091067) (lf 16980091067)) (lf 8523604055) (lf 9371864810638310735902)) (node (node (lf 981886983952629915) (lf 738665109035188232) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 14362935495) (lf 108859570569266) (lf 14362935495) (lf 14362935495)) (lf 8523751503) (lf 9371756733043346669614)) (node (node (lf 57727112241161) (lf 76973733199884) (lf 57727112241161) (lf 57727112241161)) (lf 130306155323589) (lf 2105597) (lf 8855355999663247949896))) (node (node (node (lf 13624369291) (lf 882794047180668942) (lf 13624369291) (lf 13624369291)) (node (lf 11363716799950966136868) (lf 8560027925209495666714) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 5973385289) (lf 7379535378184181071888)) (node (node (lf 14295474329) (lf 1157554859894734918) (lf 14295474329) (lf 14295474329)) (node (lf 12819325087) (lf 882795695105933348) (lf 12819325087) (lf 12819325087)) (lf 106390194915959185433296928) (lf 9150368779262130241576)) (node (node (lf 52231030431771) (lf 74774978379784) (lf 52231030431771) (lf 52231030431771)) (node (lf 119310502125765) (lf 1044942873609175108) (lf 119310502125765) (lf 119310502125765)) (lf 68727597867061) (lf 9150512897748741242926)) (node (node (lf 8560118009301034123400) (lf 1062926486061547532) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5302214671) (lf 3408153) (lf 9371900864724097204300))) (node (node (node (lf 95118293082253) (lf 1157533966220705818) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639157) (lf 909811792090644506) (lf 12416639157) (lf 12416639157)) (lf 67626072629275) (lf 9371846792941266337816)) (node (node (lf 14362591384) (lf 141303082860652) (lf 14362591384) (lf 14362591384)) (node (lf 1548473) (lf 1044926379994791974) (lf 1548473) (lf 1548473)) (lf 1908841) (lf 9298140890235679752232)) (node (node (lf 1319071) (lf 7305550241306580729868) (lf 1319071) (lf 1319071)) (node (lf 8560262142083443769480) (lf 111058862637130) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 66528440393833) (lf 9371900851529957670964)) (node (node (lf 103915460010125) (lf 7305649321597894688782) (lf 103915460010125) (lf 103915460010125)) (lf 5436465229) (lf 3506477) (lf 9372062998708729348180)))) (node (node (node (node (lf 1155205) (lf 1157503178686709768) (lf 1155205) (lf 1155205)) (node (lf 104465417232550) (lf 78073110609934) (lf 104465417232550) (lf 104465417232550)) (lf 1794263) (lf 3359067)) (node (node (lf 113809185431691) (lf 141298251022372) (lf 113809185431691) (lf 113809185431691)) (node (lf 12617998490) (lf 8707773014585280905242) (lf 12617998490) (lf 12617998490)) (lf 16980353243) (lf 9372026939125384740892)) (node (node (lf 6107160603) (lf 639585921796259848) (lf 6107160603) (lf 6107160603)) (node (lf 954875284611965060) (lf 91267653337126) (lf 954875284611965060) (lf 954875284611965060)) (lf 68177238007852) (lf 7600977387255553949740)) (node (node (lf 3624255527) (lf 7305658327697637818380) (lf 3624255527) (lf 3624255527)) (lf 59928551710733) (lf 114852675792886373586534460) (lf 8855364999165921312826))) (node (node (node (lf 110512261177481) (lf 882794047046451212) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686313) (lf 909805197973864462) (lf 11879686313) (lf 11879686313)) (lf 65426915254343) (lf 3473785)) (node (node (lf 82209907429036952849072140) (lf 17247928370) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12684992669) (lf 7453232293481722200100) (lf 12684992669) (lf 12684992669)) (lf 14967070927) (lf 8855419026968287068190)) (node (node (lf 51129237069837) (lf 747672308289945608) (lf 51129237069837) (lf 51129237069837)) (node (lf 48933166964805) (lf 111058459639858) (lf 48933166964805) (lf 48933166964805)) (lf 8456634446) (lf 7600896323561772761134)) (node (node (lf 97318121824421) (lf 8707745985290935238668) (lf 97318121824421) (lf 97318121824421)) (lf 8707854109071898132676) (lf 3449251) (lf 8855365006862502707272))) (node (node (node (lf 42333143965709) (lf 1157552657113350158) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 738675009471676442) (lf 1499191) (lf 1499191)) (lf 5973286937) (lf 9371846788543219826704)) (node (node (lf 14295474309) (lf 141300532723782) (lf 14295474309) (lf 14295474309)) (node (lf 17114325151) (lf 891802894092255268) (lf 17114325151) (lf 17114325151)) (lf 2105567) (lf 8043618178033072422952)) (node (node (lf 10671579279) (lf 891787501197901832) (lf 10671579279) (lf 10671579279)) (node (lf 128107668906183) (lf 107760327753796) (lf 128107668906183) (lf 128107668906183)) (lf 68177774944308) (lf 9371909855430677545006)) (node (node (lf 475180) (lf 693632411296284686) (lf 475180) (lf 475180)) (lf 6375989263) (lf 3522841) (lf 9298276018015710412876))) (node (node (node (lf 112711552966797) (lf 1062938033081122842) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622761) (lf 84670314594330) (lf 12416622761) (lf 12416622761)) (lf 14967070923) (lf 9372062965723380514840)) (node (node (lf 1253401) (lf 5239505895649074839560) (lf 1253401) (lf 1253401)) (node (lf 1515697) (lf 91267652796454) (lf 1515697) (lf 1515697)) (lf 66527500509225) (lf 9298275998224501112872)) (node (node (lf 1351717) (lf 639588121087950860) (lf 1351717) (lf 1351717)) (lf 6040420427) (lf 113643749955258445145505848) (lf 9371783759039157452854)) (node (node (lf 1062952877965025444) (lf 738668412133474318) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 5436448785) (lf 3408193) (lf 9372081014206750490710)))) (node (node (node (node (lf 1613957) (lf 1157536164036034568) (lf 1613957) (lf 1613957)) (node (lf 3288719401) (lf 8560172033800502018062) (lf 3288719401) (lf 3288719401)) (lf 64327672045637) (lf 3473761)) (node (node (lf 113811198828687) (lf 1157533967026012198) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094074909) (lf 8707908122574102265882) (lf 4094074909) (lf 4094074909)) (lf 14832803997) (lf 8043555122140730982430)) (node (node (lf 120407194837147) (lf 693629112761401352) (lf 120407194837147) (lf 120407194837147)) (node (lf 1630279) (lf 1062957271447273522) (lf 1630279) (lf 1630279)) (lf 139104396091565) (lf 9298077842039919706156)) (node (node (lf 12215189671) (lf 747674511742386188) (lf 12215189671) (lf 12215189671)) (lf 100344827939109294114897932) (lf 17181958366) (lf 9298140900131284402234))) (node (node (node (lf 900812294115631236) (lf 1157554856002420748) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16174686377) (lf 1062927585573175310) (lf 16174686377) (lf 16174686377)) (lf 1777879) (lf 3506557)) (node (node (lf 6493974569610265067656) (lf 1157536168062566468) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4228341807) (lf 909817289648783396) (lf 4228341807) (lf 4228341807)) (lf 17114587343) (lf 9372026940224896368670)) (node (node (lf 10537361549) (lf 747672312719130632) (lf 10537361549) (lf 10537361549)) (node (lf 57729796874309) (lf 127551536955442) (lf 57729796874309) (lf 57729796874309)) (lf 1974385) (lf 9371783754641110941742)) (node (node (lf 128104984289447) (lf 8707754992490189996044) (lf 128104984289447) (lf 128104984289447)) (lf 8707854107422429315212) (lf 3375377) (lf 9150566955237920948296))) (node (node (node (lf 41784394874893) (lf 141296774578190) (lf 41784394874893) (lf 41784394874893)) (node (lf 104465954168998) (lf 7453232287984164061210) (lf 104465954168998) (lf 104465954168998)) (lf 16711885015) (lf 9372026932528314974224)) (node (node (lf 116558702772356) (lf 141300801126474) (lf 116558702772356) (lf 116558702772356)) (node (lf 499745) (lf 909817292601770020) (lf 499745) (lf 499745)) (lf 2105565) (lf 7600959370658021179432)) (node (node (lf 12819095695) (lf 909801899438981128) (lf 12819095695) (lf 12819095695)) (node (lf 114912455598217) (lf 909835984567877702) (lf 114912455598217) (lf 114912455598217)) (lf 69827109511223) (lf 9372026949020989390894)) (node (node (lf 4094009381) (lf 8559982882616152113166) (lf 4094009381) (lf 4094009381)) (lf 113813078204559) (lf 3473693) (lf 9298239990318203011150))) (node (node (node (lf 7527046286980976582794) (lf 84670582890522) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1531963) (lf 8560172040397571784730) (lf 1531963) (lf 1531963)) (lf 6241869909) (lf 8043492070646436053020)) (node (node (lf 1253513) (lf 630578722407284744) (lf 1253513) (lf 1253513)) (node (lf 2105521) (lf 882796794214907942) (lf 2105521) (lf 2105521)) (lf 132506789159081) (lf 7600842279266732589100)) (node (node (lf 3490021413) (lf 7305604284502109274124) (lf 3490021413) (lf 3490021413)) (lf 120410282221707) (lf 69827377979483) (lf 9371900852629469298742)) (node (node (lf 8707709976289488437388) (lf 7305658328797149446158) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14027448521) (lf 3522881) (lf 9372063002007264231514)))) (node (node (node (node (lf 40133852274697) (lf 141296371941384) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703085) (lf 882783600478027790) (lf 7583703085) (lf 7583703085)) (lf 14564368581) (lf 3408241)) (node (node (lf 927837191354318991) (lf 141298385190950) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107741) (lf 1062934182240288794) (lf 8389107741) (lf 8389107741)) (lf 6376087639) (lf 9297996769550045495326)) (node (node (lf 102815008776331) (lf 8559982879317617229832) (lf 102815008776331) (lf 102815008776331)) (node (lf 5772001351) (lf 909835981346619442) (lf 5772001351) (lf 5772001351)) (lf 138554573168812) (lf 9371873825534146887724)) (node (node (lf 22542605918217) (lf 909804095509250060) (lf 22542605918217) (lf 22542605918217)) (lf 130305886871749) (lf 1056893) (lf 9372026955618059157562))) (node (node (node (lf 10403029131) (lf 725164211931660302) (lf 10403029131) (lf 10403029131)) (node (lf 3959873587) (lf 738675004639838234) (lf 3959873587) (lf 3959873587)) (lf 1761479) (lf 8043492064049366286352)) (node (node (lf 417819) (lf 141300398473284) (lf 417819) (lf 417819)) (node (lf 4228309023) (lf 90168141168676) (lf 4228309023) (lf 4228309023)) (lf 778329) (lf 7379481348182792060968)) (node (node (lf 8117414157133615939724) (lf 909801896485994504) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729259970569) (lf 8188248114) (lf 57729259970569) (lf 57729259970569)) (lf 1153054011597586608) (lf 9371846805035894243374)) (node (node (lf 128105521160357) (lf 8707773006888699510796) (lf 128105521160357) (lf 128105521160357)) (lf 44535523106831) (lf 3490065) (lf 9372062992111659581512))) (node (node (node (lf 95118293049483) (lf 88521021210650) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825639449) (lf 747682208457998362) (lf 3825639449) (lf 3825639449)) (lf 14564270233) (lf 8043492068447412797464)) (node (node (lf 14429708441) (lf 141302814392424) (lf 14429708441) (lf 14429708441)) (node (lf 1564857) (lf 90168141725732) (lf 1564857) (lf 1564857)) (lf 1777825) (lf 9371864816135868874792)) (node (node (lf 270367) (lf 6051171644292049518604) (lf 270367) (lf 270367)) (node (lf 8560262142083443769540) (lf 108859839381574) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 69277286588470) (lf 9371783757939645825076)) (node (node (lf 7315234829) (lf 693632416128122894) (lf 7315234829) (lf 7315234829)) (lf 936862535504150670) (lf 3408159) (lf 9371909876321398472788))) (node (node (node (lf 25840603766799) (lf 891802890870751265) (lf 25840603766799) (lf 25840603766799)) (node (lf 8254873651) (lf 882790197547794458) (lf 8254873651) (lf 8254873651)) (lf 6241820749) (lf 8043618171436002656284)) (node (node (lf 1269787) (lf 6124958618387998687240) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 891803993469665318) (lf 46734412161093) (lf 46734412161093)) (lf 136355079848104) (lf 7527082324569524437036)) (node (node (lf 98967590600869) (lf 693631316616495116) (lf 98967590600869) (lf 98967590600869)) (lf 119860459298954) (lf 69277555056730) (lf 7527172404258653405242)) (node (node (lf 3154436111) (lf 747675611254013966) (lf 3154436111) (lf 3154436111)) (lf 14027432081) (lf 3539273) (lf 9372081028500401651824))))) (node (node (node (node (node (lf 1122437) (lf 141303082745889) (lf 1122437) (lf 1122437)) (node (lf 97318524477583) (lf 909805195020877838) (lf 97318524477583) (lf 97318524477583)) (lf 14698602709) (lf 3473749)) (node (node (lf 42884040736783) (lf 1157554857613033508) (lf 42884040736783) (lf 42884040736783)) (node (lf 12752224443) (lf 891797396534116378) (lf 12752224443) (lf 12752224443)) (lf 8389369885) (lf 9150566931048665137180)) (node (node (lf 6107144219) (lf 8559928836122088685576) (lf 6107144219) (lf 6107144219)) (node (lf 112713432342661) (lf 909818392113397798) (lf 112713432342661) (lf 112713432342661)) (lf 62129722466349) (lf 9297996777246626889772)) (node (node (lf 30239724216359) (lf 738667312890281996) (lf 30239724216359) (lf 30239724216359)) (lf 51132458688581) (lf 68727732084845) (lf 9371846811632964010042))) (node (node (node (lf 110511187370117) (lf 1157516373094875148) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879702697) (lf 891790799732785166) (lf 11879702697) (lf 11879702697)) (lf 14564368581) (lf 3408249)) (node (node (lf 44531361898509) (lf 141300800766002) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685058221) (lf 747687701452734500) (lf 12685058221) (lf 12685058221)) (lf 6376054815) (lf 8043708244528061857822)) (node (node (lf 981886983818403978) (lf 7305649318299359805448) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 14362984647) (lf 108859839004722) (lf 14362984647) (lf 14362984647)) (lf 8523751471) (lf 7896026214343152943150)) (node (node (lf 31338833158153) (lf 76974001635340) (lf 31338833158153) (lf 31338833158153)) (lf 130306960629957) (lf 2105593) (lf 9150503904843137646664))) (node (node (node (lf 909811796654784651) (lf 1157532865903755278) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 12416622757) (lf 8707601877799440515098) (lf 12416622757) (lf 12416622757)) (lf 8120901717) (lf 8043618164838932889616)) (node (node (lf 12147957893) (lf 141300532674630) (lf 12147957893) (lf 12147957893)) (node (lf 12819292335) (lf 7453376408669798318116) (lf 12819292335) (lf 12819292335)) (lf 1827037) (lf 9297942731852075089960)) (node (node (lf 10551960966121102983182) (lf 882780301943144456) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 128106595147973) (lf 1044942873877610564) (lf 128106595147973) (lf 128106595147973)) (lf 66528305913909) (lf 9298086850338686091310)) (node (node (lf 8560118009301034107016) (lf 76974002176012) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6375989319) (lf 3424537) (lf 9150666036628746534988))) (node (node (node (lf 112710479126669) (lf 909815645750247450) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639145) (lf 1044919782925025306) (lf 12416639145) (lf 12416639145)) (lf 12765696389844770185242) (lf 9371864807339775852568)) (node (node (lf 117659959279768) (lf 17247944820) (lf 117659959279768) (lf 117659959279768)) (node (lf 1548465) (lf 1062940778772709414) (lf 1548465) (lf 1548465)) (lf 66528037642313) (lf 9371927866530652176424)) (node (node (lf 1319069) (lf 7453124193896525578252) (lf 1319069) (lf 1319069)) (node (lf 8560262142083443753096) (lf 111058862653514) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 66528306077785) (lf 9372026952319524274228)) (node (node (lf 130304812884133) (lf 7453223274187839537166) (lf 130304812884133) (lf 130304812884133)) (lf 5436465225) (lf 3391797) (lf 9372081013107238862932)))) (node (node (node (node (lf 11074117765) (lf 1157509775756574728) (lf 11074117765) (lf 11074117765)) (node (lf 104465417232526) (lf 78073513263118) (lf 104465417232526) (lf 104465417232526)) (lf 14631485652) (lf 3375457)) (node (node (lf 96217938911371) (lf 91262820859937) (lf 96217938911371) (lf 96217938911371)) (node (lf 12752216218) (lf 909811794909413402) (lf 12752216218) (lf 12752216218)) (lf 14832853149) (lf 9372062967922403770396)) (node (node (lf 50031738740763) (lf 639585922064695304) (lf 50031738740763) (lf 50031738740763)) (node (lf 112163609419908) (lf 891820483057057842) (lf 112163609419908) (lf 112163609419908)) (lf 61579966644268) (lf 8043699245025388494892)) (node (node (lf 100617059377319) (lf 7453232280287582666764) (lf 100617059377319) (lf 100617059377319)) (lf 59928551661581) (lf 140754468700348) (lf 9371873833230728282170))) (node (node (node (lf 110512261243017) (lf 1157532865769537548) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686289) (lf 909805198242299918) (lf 11879686289) (lf 11879686289)) (lf 65427317907527) (lf 3391869)) (node (node (lf 82209907429036952849072136) (lf 17247944754) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091053) (lf 747687706284572708) (lf 16980091053) (lf 16980091053)) (lf 14967038159) (lf 9150566932148176764958)) (node (node (lf 10478164998020239958042) (lf 7231871349203642138632) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 57729259987013) (lf 111058593857586) (lf 57729259987013) (lf 57729259987013)) (lf 8456634414) (lf 8043618181331607306286)) (node (node (lf 101716168335525) (lf 882782500563746828) (lf 101716168335525) (lf 101716168335525)) (lf 8117504253868195217548) (lf 3482023) (lf 9150512912042392404040))) (node (node (node (lf 42334217707533) (lf 1157554856136638478) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633258023) (lf 747682203894595610) (lf 65424633258023) (lf 65424633258023)) (lf 8120901657) (lf 9371864802941729341456)) (node (node (lf 14295670941) (lf 1157552661139882058) (lf 14295670941) (lf 14295670941)) (node (lf 9371806279240076607646) (lf 891802894360690724) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1826977) (lf 9297996775047603634216)) (node (node (lf 12819095707) (lf 8560199052099731406856) (lf 12819095707) (lf 12819095707)) (node (lf 119310502125705) (lf 8560199086184591867974) (lf 119310502125705) (lf 119310502125705)) (lf 65978550091828) (lf 9371927869829187059758)) (node (node (lf 475182) (lf 7231817309306648477710) (lf 475182) (lf 475182)) (lf 114912858300615) (lf 3375389) (lf 9372062994310682837068))) (node (node (node (lf 6346382602072256233604) (lf 1157554856941944858) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416622745) (lf 84670583029786) (lf 12416622745) (lf 12416622745)) (lf 14967070875) (lf 9372080980121890029592)) (node (node (lf 1261056277933719577) (lf 6124949611188743929864) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1515681) (lf 7453367402570055188518) (lf 1515681) (lf 1515681)) (lf 65978214719560) (lf 9372062974519473537064)) (node (node (lf 29140078370853) (lf 6051225687487578062860) (lf 29140078370853) (lf 29140078370853)) (lf 6040436811) (lf 113643749955257345633878072) (lf 9371846809433940754486)) (node (node (lf 1062946280693858444) (lf 738668412401909774) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 7583965257) (lf 3440961) (lf 9298239996915272777818)))) (node (node (node (node (lf 13221798021) (lf 1157552656710696968) (lf 13221798021) (lf 13221798021)) (node (lf 7583703087) (lf 8707745986390446866446) (lf 7583703087) (lf 7583703087)) (lf 1531274456747122756) (lf 3514795)) (node (node (lf 783713206245908618) (lf 1157536166049300518) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107765) (lf 1044919783730774042) (lf 8389107765) (lf 8389107765)) (lf 16980353229) (lf 8043600158137004769310)) (node (node (lf 102814874558603) (lf 7231817306008113594376) (lf 102814874558603) (lf 102814874558603)) (node (lf 47284235075655) (lf 107759924707378) (lf 47284235075655) (lf 47284235075655)) (lf 132507057627309) (lf 9371864818334892130348)) (node (node (lf 12215238823) (lf 747674512145039372) (lf 12215238823) (lf 12215238823)) (lf 114912724082885) (lf 17181958334) (lf 9371927876426256826426))) (node (node (node (lf 900812294652502148) (lf 141296640360460) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16174686353) (lf 78073245368334) (lf 16174686353) (lf 16174686353)) (lf 14564384967) (lf 3539325)) (node (node (lf 7674638256168252850316) (lf 1157552660737228868) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228341791) (lf 1044925280483164196) (lf 4228341791) (lf 4228341791)) (lf 14966972575) (lf 9372062969021915398174)) (node (node (lf 12684861595) (lf 747672313121783816) (lf 12684861595) (lf 12684861595)) (node (lf 44535120437257) (lf 129750157590578) (lf 44535120437257) (lf 44535120437257)) (lf 7584194665) (lf 7600959373956556062766)) (node (node (lf 128105521160359) (lf 891789699952721932) (lf 128105521160359) (lf 128105521160359)) (lf 8707854109071898083468) (lf 3408145) (lf 9298239987019668127816))) (node (node (node (lf 86321394720907) (lf 141296774594574) (lf 86321394720907) (lf 86321394720907)) (node (lf 3825655849) (lf 8560036932408750424090) (lf 3825655849) (lf 3825655849)) (lf 14564384921) (lf 9372062961325334003728)) (node (node (lf 116560313385092) (lf 141300801159242) (lf 116560313385092) (lf 116560313385092)) (node (lf 466993) (lf 909817292870205476) (lf 466993) (lf 466993)) (lf 1810593) (lf 9298059825442386935848)) (node (node (lf 14966579343) (lf 1044909888528777224) (lf 14966579343) (lf 14966579343)) (node (lf 128107668906181) (lf 1044943973389238342) (lf 128107668906181) (lf 128107668906181)) (lf 66528440148023) (lf 9372062977818008420398)) (node (node (lf 3020201997) (lf 8707556835206096961550) (lf 3020201997) (lf 3020201997)) (lf 122609439662223) (lf 3490077) (lf 9372026966613175435342))) (node (node (node (lf 7527046286980775231620) (lf 88521021800474) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8254890043) (lf 8707745992987516633114) (lf 8254890043) (lf 8254890043)) (lf 6241869901) (lf 9371657643955939688476)) (node (node (lf 1515673) (lf 630578722809937928) (lf 1515673) (lf 1515673)) (node (lf 2105505) (lf 882796794349125670) (lf 2105505) (lf 2105505)) (lf 136355549880520) (lf 8855220876281263800364)) (node (node (lf 99517413531813) (lf 8559982881516640485388) (lf 99517413531813) (lf 99517413531813)) (lf 120410416439435) (lf 69827377979451) (lf 9372026953419035902006)) (node (node (lf 1433647) (lf 7453232281387094294542) (lf 1433647) (lf 1433647)) (lf 16174948559) (lf 3547567) (lf 9372081016405773746266)))) (node (node (node (node (lf 40134926016521) (lf 141296371974152) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288670225) (lf 7453376396575170412558) (lf 3288670225) (lf 3288670225)) (lf 1777877) (lf 3441009)) (node (node (lf 927837191354310794) (lf 141298385207334) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685107381) (lf 1062934182642941978) (lf 12685107381) (lf 12685107381)) (lf 6376087631) (lf 9371783745845017919518)) (node (node (lf 120407194820747) (lf 8707556831907562078216) (lf 120407194820747) (lf 120407194820747)) (node (lf 118211393167559) (lf 1044943972181000242) (lf 118211393167559) (lf 118211393167559)) (lf 131957301805228) (lf 9372026947921477763116)) (node (node (lf 57727112241189) (lf 1044912086343630860) (lf 57727112241189) (lf 57727112241189)) (lf 112713566560397) (lf 1056889) (lf 9298276008120105762874))) (node (node (node (lf 13624254603) (lf 1157509776159227918) (lf 13624254603) (lf 13624254603)) (node (lf 31889461510195) (lf 7231862351899992031258) (lf 31889461510195) (lf 31889461510195)) (lf 14967038151) (lf 9371720687753653223440)) (node (node (lf 18388238362) (lf 141300398506052) (lf 18388238362) (lf 18388238362)) (node (lf 4228243487) (lf 7305793448880598712356) (lf 4228243487) (lf 4228243487)) (lf 778321) (lf 7600842277067709333544)) (node (node (lf 1302559) (lf 1062924286098292744) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485877828) (lf 891820486144081988) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1153054011597390000) (lf 8855355985369596788782)) (node (node (lf 128104447385737) (lf 909804098328018956) (lf 128104447385737) (lf 128104447385737)) (lf 52232104534087) (lf 3391763) (lf 9372081006510169096264))) (node (node (node (lf 112710479093899) (lf 141297579343898) (lf 112710479093899) (lf 112710479093899)) (node (lf 8120639541) (lf 747682208726433818) (lf 8120639541) (lf 8120639541)) (lf 16711884953) (lf 7600842268271616311320)) (node (node (lf 14429905049) (lf 141302814425192) (lf 14429905049) (lf 14429905049)) (node (lf 1564849) (lf 882796790993535014) (lf 1564849) (lf 1564849)) (lf 2105553) (lf 8855364989270316662824)) (node (node (lf 270365) (lf 6124958620587021942796) (lf 270365) (lf 270365)) (node (lf 7969930299079227113608) (lf 1044946172412493898) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 65978684325942) (lf 7527172400960118521908)) (node (node (lf 59926403915789) (lf 6125057700878335901710) (lf 59926403915789) (lf 59926403915789)) (lf 999913480378728590) (lf 3457321) (lf 9371927890719907987540))) (node (node (node (lf 43432789811215) (lf 891802894830452772) (lf 43432789811215) (lf 43432789811215)) (node (lf 67623924949019) (lf 7453376403172240179226) (lf 67623924949019) (lf 67623924949019)) (lf 8389369941) (lf 9371783744745506291740)) (node (node (lf 2080612379) (lf 639585917232857096) (lf 2080612379) (lf 2080612379)) (node (lf 5100863557) (lf 891803993872318502) (lf 5100863557) (lf 5100863557)) (lf 1117024664621220008) (lf 8855247897879028072492)) (node (node (lf 94569275629700) (lf 6125057699778824273932) (lf 94569275629700) (lf 94569275629700)) (lf 119860593516682) (lf 69277555056698) (lf 7600959380553625829434)) (node (node (lf 385063) (lf 747675611388231694) (lf 385063) (lf 385063)) (lf 16174948553) (lf 3391821) (lf 9372081032898448162936))))))
set_option maxRecDepth 524288 in
private def p21673 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd94272877305f6168c2d4877710321dc41f585a50ef6140c241859b05ee0bd46068049072a17fc2d5861d0a76088c3218b9f01710c263b98309181a1a640014c0d8b4620643b8806d0032137c17b82f518191dce2d188190ee201b400c84df05ee0bd43b98c0d8176304c321477380da006426d84df06be304434cc5a30b521ddc2d2877b10321dc4281806d0032180426f82f705ea00f401d8bdb0172213c34c864300fe1dcc18f80ea9033180440c8c0d11c130460068002981b18042d185a70ef216943bd84df09aa150c3ba8305075a0edc605c00d17ff00fc00148198c02168c2d487770b4a1dec26f84d50a0a1c0c40c83ad076e00fc5fac06b0005050e2d285a30ef60a7424385a90eee0fc411181630b4e1de42cd82f70ade189c31485ab0b5a17442dc8613026202b426280fd028601ec5ed86989033168c2d2877b1822169c3bc859b05f60c143ba8543088e11fc40c84e50ade189c2d58603083520662d285a30ef60c143ba85a70ef2150c2d487770a6e236a036c6010b46169c3bc85a90eee16943bd82f505e201b427284e90d962fd440c81c70a0a1c0c0bb875b0a8a206a5fac5a30b521ddc2d3877900da13a43658c0b17fe00bc01686610c86058422783f117ea1dc46068c138b4616a43bb85a50ef6140c30082f505d620d402781f10e052fd62d185a90eee169c3bc806d09d21b2c0168643005e19840148bff1816180426f84d505ee0bac60983b707660c1460a8bf50e06012c33d8c19827a305e0228002982b16942d1877b0b4e1de43ba8543106d304e2d185a90eee0fc42d38779089e0584606c049016230262dc85ad0b8e03c2403c05f000501b630085a30b521ddc2d2877b09be135440385050a061c0c3b88c11181a30241db804900d201b4321867b02c6088c243829d180e16dc2d585d1026530462d185a90eee16943bd85030ee2141438186010b4e1de417a82eb04c2098c12f86cb0cc21d6c0bb80c703ea303e0308002981b168c2d387790eea16943bd85431036168c2d387790eea111c2d2877b0a86166c2b786290b5a16e42d48777100e140c3b885050e06180426f84d51816301c1db835b11b5301e02480690c86058c60348078c02168c2d387790b521ddc2d2877b0b36206446c835106b6302c606861f0b5a18a45ff88070eea150c223856e900f168c2d387790c0220645ff88d906a22314194880708860c6a5ffc26104c61b2c0178660900f180440c88d906a20d6c2d185a90eee302c606861f0b5a18a42e388070b4e1de42d2877b0b3615bc2a2875b01e22ffa606c6010b4616a43bb859b09be1354266853b07d60fa41f887710ee6190c1db80b307c1302e11082230d9600b43214c098c02168c2d487770b4a1dec18287710a0620641ad88d8980f0fc40584c058b8a03ba601c22307e214ea600c2970b192fee14e84870ade16345fbc6270edb18c431746018b46169c3bc876d0d9609842d28bf70ef6166c3008bfa97ff032c3304bfd89be0bdc17a8069017518062a1844708fe15bc20c86010c4d2fee3b685a90b4a146c1c08bf70b461dd45fc8425060622da5fcc5a70b5213e23b6c5a90b4a14742d185a70ef21dec178876c97ef168c2d487770b4e1de427486cb0b4a1dec178851d0edb2ecc3ad854517d222b43b64bf58b46169c3bc85a90eee139c3b784e90d9600bc5db80d68b9b16cc2e64bf38052000a5f8c487026522b6474827d11592fbe41a81d7110d2fb62d485a50a392fae107819685130bac171828897d30bac171828697cf0f044664be5808204a25f1c14d02452f665ec886e97c30e2c1b64bdf89be136c008800506cd2f7602080029787123c08c813c8adb11ec24e8bc08577110c2cf825b0576155c16c856d178617ba5e8c3fb17a12f065e0813297b70b8c2668158822f045c0014bd9807a01ca5ebc5e704892f5611281f097a30c141af4bc7807a000a1b8c3f5095a2f445e384e306e220be22c8312905b20b441782f897a70c1424883ae97a312242458312979f17b416c4bcd8a6e14c25e3c3f5178e138a5e5c473081d2f260bb81c6978f0d141ed4bc5807a01ba30cc5b30c312f0e2d68628978313142e886310c212ef623a849d17792efe0b3849900da04f25dec441098a2eee20b86110c0318c430145e58536120c28481e1072a179430b86009773111c20d4bb7845a0a9c0bb81ea9117222c44682f8976b04cc12285d30c5617a25d9c177054e092a5d8c30506cd2ebe12381af030117ae31c85ea975b167424382d9026617b45d5c6310ba12ea616c86210c4617c2307c6310c391836262860d0c72183a5d3c5a90b4a168c3ed85270fa92e9617a82eb002e00440fa4ba383ee073a5d0c1fd039d2e7e01d8700973b000c00481ea973710f40754b9987860dba5cbc5a90b4e13dc5cac32906312e4e005830e9723004c0014b8f8b5216945c34b8d809e20d25c5c34709ed2e260ff81ca970f0e7428d4b85833e05ca5c1c20503192e0619783188e03004400146ff8026036237ec2430dfa1bfc281870096ff02f44344b77802a109406c45598ab21d5a37cc5a90b4a2ddc37c4b7d887a0c9a5bdc03b0166026a5bcc19903112dde2d485a50a0e14243a946f98df2140c37b4b75800a2dce01d800296e30e241814b6f83b205d25b6c1ff039d2dae0ff818c96d30bd4178818f0385) (ReplayFast.packedGroup 6 0x135426683e908e61fd21f4c4110b4e168c2cd8bbd09421fac35b80dd01a902361f483f10fb2195c1ed808d00050efe23f8bba85ab19841ce82fb070211fc2cd8543088e106c30186050b5616b430886330b1a0b541df474183d614721dfc59b118e234c1b583bb077e131238bc5ad0c0a106236ec0f30cf604ca352c2f7032e038c04786a48d970bdc19380e501221a960898bda8d0700f45ed45e381ea03a227fc5fd067a13fa15dc5a90b4a168c15d85e30ff9199e45588e305e20b8c3b7466589da1baa327c8bd07122352307c4e90db116de26f84db06ce16a42d385a30cd619b42db8664803f007c40b46018b4a168c2d387ff0b521ff426f84db06ce1efc273801d102d17a62d385a50b461ffc2ab87ec8bc7141c39142bb8b52168c15d45b789ce17f445b84ff8662230a010c5a90b4e13fc2d187fb0cd61bac3dc84ed0042205a15dc5030a121c7a14bc5a90b4e137c26d835f09ed01962d185a50fa2019433085a90f960a5c282862d0e2d0a5e03286610b4e168c3e785a50fa20bc4175824b0eb62382100c35b061d07862d485a7037213e20bdc2f500ca168c33085a50fa216a43e582eb03ea1c5c2828bee8283006c40b406582f6169c2d187cf0b521f2c03286dd09d2003c33085a50fa207842a187c5052e23642c481410e820bd41718b73041d05062d385a30f9e16a43e580650dba13a44028141044209840bd80490b4a1f4410080cf175a1a0a14bc5a70b52019427c41e18b4e168c3e785a90f96019436e84e911b61dc4365414180ca05ec007818080cb05ec024816d0b46169c3e785a50fa216a43e5859b00ca1eac22583ef09ce050438b81770ec6151414b825f0ade189c2d58bd682830874282829b03c214ec30785e280cb05ec024816d0b4616943e885a90f96019400c802d0c9e058c11183f1016216dc2d585e302821d8c0bb87170a0a0a6c0f041418b4601940178667005a193c2d387cf0b4a1f442a282ba80cb05ec00785a30b4e1f3c2d287d100ca15142a187630f8a05dc06784df05ee0bd403c8077007602e2032c17b001e01240b685a70b461f3c2d287d109be0bdc17a81410c9e02e401d80650d0601dc243829d02ee1d8c12f85d382be2ed2032c17b0cc2168c2d287d10b521f2c0328600828319842d185a50fa216a43e5814102ee18020a0c5a90b461f2c1f8822302c605ec024816d0b4e1f3c2d287d10b361d8c14b825f048a179c2f485ab0b5a16dc2f685d3015a0b640a08bf10d05050603d85a305ee04d45ed86a5028221c215dc5a70b461f3c227825f0b4a1f4414b816302da09142f385ab180905ee15d817b0b4616a43e586610a6e2382300c7170a0a23820bdc5a30b4e1f3c2d487cb0576139c3d584e90dba1c0c32786610b4a1f442a285430ec61f140bb817b0e2e180406786828e07137c17b82f5005a02ea15dc6610b4e168c3e785a50fa216a43e582bb0ec61dcc0bb87030e2e1a0c28288e1019e150c3e247738cc20bd4175801303e205fa381c5a305761d8c38186610b4a1f442d487cb09be0bdc17a817702f606fc38b80bb0c02193a3b8c5a90b4e06cc27c476f91360954127806c8577169c2d187cf0b4a1f442a28809052e1c0c2d487cb09be0bdc17a84f909ee06640df81b3065202ec44e864f0312062c11182ff057622ec18d8347118d1d6e2a287628e070bac33082f50b4616a43e585a50fa2236428281f10e2d1b2e2d182f505c6083444e81ff0e811a6632185228cf7174431885c48c4316bc31046618b4a16a428d464385ea0bac0f5462d85ea0bac0f6460182560744282804b00f220d22fec81310220cbc40b45e1802e16ce00581c689070bd417881c3038a050e004800280db168c2d4877700da1dbc1f785a70ef2139c2d2877b09061c0c282859b043a14ec30f85ad0b8e050c330826302c2112c07744838b4616a43bb85a70ef201b43b784e70c0216943bd82f505d618b42a2875b09061dc428188d903da16a42d3817709fd120e2d185a70ef2050c330826302c201b43b7844b0b521ddc24185b300d2190c1118c09180d16ce24185a30b4e1de42d2877b0c5a15143ad81430cc2098c2d4877700da1dbc273844b07de180426f84d505ea0bac1db81f505f605b40bb83410d9617f411081ab0b661782316c5a30b4e1de40a1866104c616a43bb806d0ede139c22583ef0c0216943bd859b09be1354470856f0a0618b43b885af0bf2120c1a0869905f60eda241c5a302861984036876f003200745fe86428287120c2d185a90eee169c3bc806d0ede139c22586010b4a1dec2cd82f505d61dd43b980cb018a1d6c33d829704be15bc0a1862703ea16ac0b68bd68ee7120c2d185a70ef216943b9877a8eeb120c2d185a90eee169c3bc86010b4a1dec381850511c21dce2a280cb0eb51a6602485a30b521ddc2d3877900da1dbc273844b07de166c131856f0c5216b40a181610b7219ec0328643044602c20a1c0490b4616a43bb85a70ef201b43b784e7089616943bd859b17f6050c281864300d21dc2241c06d0906005418844838b4a168c3bd85a70ef21dd42a185a90eee01b43b7860109be13542418771075a0edc01f88e10a0a2fd438144838a060bf445c406d8c02168c2d387790b521ddc2d2877b10321dc4281806d0eea0e562a188e086130054189406d89be01b400c84db0612)) (q (ReplayFast.packedGroup 6 0x97c2f685dd0b4a1ff414e815f00b2166c06e80df0d6a01b415e82d90296087c05486eb005e202a1cac6110bba16942d185a90ffa121c0af80590b4e1fec2cd84df05ee0bd42ab806d01b61ad425384c5028e01ec05380b70ca904ae2d185a70b521fec12f85a50ffa15142cd86270ade171402e866b072a13942d185a70b521fec120812b00b2137c17b82f505e203d405d8655009a05ec2d6821d038e004c37f8003084a18122d6c4df09b60d9c00a830501b10e5627285a30b4e16a43fd825f0b4a1ff42a2829d090e016417a82f10ba603d40b6880b038e06a4375405d84be057c22780ee80b316942d185a90ffa169c3fd8049072a19ac0b0844f04c6194c00680030b4a168c2d487fd0b4e1fec02c87670a8a017402f871f0a46183c03242bf82021e7214dc5c90c46177a10cc1610db901662d185a905361bac00685a30b52195c35a85a70ff60e543358263089e05842d287fd0b360bac17180ef0006171c01e85ad050a17bc3ce8293056e0b6410f82190caa016438f429b8b4616a432b86b50c52169c3fd83950cd6098c22781610b4a1ff42cd82f117661c7c14d80ef01c6171c0c785ad0eaa17bc15f821305b119b616c80f10bde199631585c68caf18cc60846538d1a121c23c867b01dd19362f782d88c670bdc01d86828c53003400185a90b4a168c17b82f505c600ec01e863304162f6c3aa86b500fa195402d805900ca148c15d8629113518ce2d285a30b521ff426a84cd05d60b8c01d803d007e0a2c23988590f3a15e43f846298b52168c17a82e300f607f410587548c3f1f8406787668c3711943f84395801a16a42d18003007600f41ca868d0c3618762d285a30b521ff42d387fb0a8615143f080cb0ecd186e2d185a905ee2f6c35a82eb05c621c408082850f390e562d285a30b521ff42d387fb00be017403285230e3e031428483950fc1183e28488e08c0b16a42d184df09aa0bdc17a82eb075e0dd4021804506e61fc405b813d17b61f5c32a868d0d6a01fc081883e8bfb185c2e54217842e14ea2ddc14107d20cbc2dbc1ff11310fa60ff8894811b16a42d384df09b60fa41af84f7011905060ff8892811b136c26f83e906be02342d485a70b460bdc17a80b10f721ef43d985bb11b615143b080cb01a216dc2fe86d90282193405d8b73017117f61f480b109b6137c1af85a30b4e1ef42dd88db0a8a1d842d485a5029214722ddc4d507d2136c2d184df06be02c42d387bd0b52169417a82f1043a071c00985bb0a3614745fe814903d219343b083af0a8a20dc05188550bb7010c00145bb8b4e168c3de881b0b63159440e43e989be136c00a83e906ca152200fc4eb003d16be46183c1119d0fa600a83e90a93109418843e9811a169c2d183e9084a1f9227fc381097f10941844479853a04ca1f4c08d09ca16a42d385a50b46166c26d84f90a3614745e88bfd0fc2194c1f882230a76187430f85ab0b5a18bc314847907d21f7223cc5a30b360bc420687df176611e43b2847f8a8a30021f4c5a30b360bc42218bb30eca151412f856e816313fc2fe88b3066622da046c0b10a860234330838107d2236c45d88c7088b0cbc17f43e9870222ec2d485a709ee0ca417f421d8b52168c10e84e70cc908762d485a30c1e1ee20a4c2f505e22f220a0c4e9028102c604680b10cc2087400381490822137c26a83af09aa0bdc1758c1901a90b562e3862b0c2508762d185a70cda137c26d82f705ea0d7c3de81490176195c00e82970bf90526330800d100e104406a40b18292169c2d1808d0cc211fc26f84d505ee0b54347829d07d215243b480c7000602c435b80f50b620ebc030805b178a00ec5ed40b18b4e168c26f84d505ee0bd4222801901620ebc02284bf06e6010c41f87d9016e01fc32b40b18b46169c2d487fb0092018402d81330e42195c2ea821d07e202c4254c5af0b7511162d185a70b521fec2cd84df09b61354266835f0f7a11141f785b1075e012401d8bc107b612a43ec45b18b4e168c26d84df06be1ef402284bf10c62194198880e87d3169c2d18661011a0b54347829d029211fc208859b09be13542c686350b62175c099812f00920ebc1f480c7000612fe07e85a70b460bdc1ba80430fea2f6c08186b687d3169c2d184df09b622ec46380d9000e0d7c40d83310f790b5626f84d505ee0bac060800300be0ebc022813c8293169c2d1815f02c21a3c33680c3101215243b4408d8cc210442d385a309be0bdc17a801507560c4416a808d02c2058c3368657005602ea046c5a70b460b5400a8411062219841d5808d097a130c22084490fd619b41f480fd0b46169c2d487fb0b36137c26d82f705ea03d406f80dd01760d9403686b70cae139415e814887d3168c16a85a7011a11043f584490cda130c25e801508220c4433083ab073a135426682f705d604f434784730b4e168c3fa85a30b4e16a43fd859b09be136c17b82f501ea037c06e80bb06ca01b435b865709ca0af40818149844614ec0a4861b077f18e42ed408d8b4e168c16a85a90ff619841ce801505f611fc2cd84df099a0efc1f4808d09890fa633082fb002a0e7416a83ab09aa0bdc17584bf0c0a04f41f446058b4e168c26f84cd0c0a1fd431986b709520f643ec4633823e000a302c5a70b46137c266849f09421f6435b83db0122000a1f4c5a70b46) (q (ReplayFast.packedGroup 6 0xaf200fc297003d02a61e0884880d30bdc26a82eb027a02a40014067803216942d185a70ffe008417b84df05ea130c26083f107d619643e880b7005a00ac034806700921bc433787230d22098414c8218844300842d285a30442088c378802d0cb10b4642085a50b4618b439181d9109d0afe1088758857b16942d187db004214a43ac42bb8c4a185c2de42b784460fc405640f182c203c212dc04b0e4509160038002818f031c001421f801a303a00fc0210b4a168c26f84db05ea0bc40e383650de2007c3df417b83b222120a5c43d01c902362d485a5011a0192095c00b06920c3a087c6170bad0296052868b0cfe043c33b40a5814a1a7c0818796822f045c140827b1161045e43d827d10bd01662d485a500ca148c15d805881572ea429d40a78042169c2d187a109d21b42052c10902021aca04cc281039901662d182f505d620d40f880590c76014431f4059809a013c33c402185d6016426a82f70b4616a4010868d0132001c053813d0b4a1ff4001811717861e743f8857911d102660538059106e02942d185a909be0bd417b80590176195405384d505d60084346813d09b6206c0518855008202ac335801d0f7204ac00a83af06be0f541bf8115013104ae2d185a905ee016426a82eb00421a34068cbdd027902ae2d185a9004202ac34640a58b4616a426f82f505ee016405d8655014e135417580210d1a04f440d88370146215405280410dd6006c33580ab8182000a053c5a30b52008434685a50ffa169c3fd85430a8a187a052c5a30b52137c17a82f700b202ec32a80a505d61354010868d027a16943fe85a70ff62edc3b38545103620dc05188550082000c00981ea814b019402c85a90b4a168c38f852305762e32046c523057620d202ec501011900e617582f503d616a42d280650a460aec5f740218b4616a402c82f505d6008401c81eb0e3d00e62d285a30b521ff4243815f00ba16ac2e8859b0b4e1fec31780a50a0211fc3b3829d0b1a11e42a187e101a200e402c84df05ee0bd40e8804b0caa02dc0538002814b01742d585d1014a02ac2d185a900b20bac17a802103ea077438f40ab8b4616a402c82eb05ea00840fa8bef0e3d00e601080590b52168c17a82eb00ca00e40fa871f0576014441a4039804216942d480590d3100862d285a90156146c2d485a30b4a1ff42d387fb053a01742d5862f090e166c05585010b1a150c3f080390042002402c83050c0a000a055c03900ba16ac30185a50b4616a43fe848700b2169c3fd84df09aa02ac1db82fb060a1f842a18bb88157168c2d485a50ffa01742d580650ba2121c0af805905ea0bac23c805103e21c7a01cc021001201742d5862f0c0616942d185a90ffa0a7424380590b4e1fec2cd84df09aa1ee422580390fc2150c2c6850106220edc03282fd083502a628084df09aa0bd4175804503e20ecc15d8064814f16942d4805909be1354021851d076500e6010800902da01742d585e70ba216942d185a90ffa0a74243815f00b2169c3fd84df05ee0bd417582e308f204bc07e80a70ece00e432a80b7015206c40df848301120a1415f86b48153032c01b40398b52168c050804b00721c7a053c54504be091201cc00902ee032c01c402180ba16ac2e885a50b4616a43fe848702be01642d387fb09be0bdc17a80bb0caa02a43f080ab0a8a1d9c23c804b0e3e05dc05380cb0041029e02c85a30b52137c17a82f7017619542d287fd090e057c02e85ab0ba211e4026817b01521f8426d80a7176102ae2d485a300ba16ac05487e10c5e17442d287fd053a121c2cd858d0a02168c2d484df05ea0bdc02c80bb0caa16943fe848702be135423c804d02f610941db40a98b4616a426f82f505ee016405d86550c5e180c2e885a50ffa0a74243815f0b4e1fec2cd84d50a86111c2c6850108f2106c02682fb076e05ea052c5a30b5216943fe829d090e0292053c5a30b52137c17a82f700b202ec32a805d0b5617fc2e885a50ffa0a74243815f09aa133405382fb060a019402683ed02620e4407e8369107611cc30d40a78b4616a426f82f505ee016405d865500ba16ac31785d10b4a1ff414e84870b4e1fec2cd84d509f20294025804d0e3e05ec0bb83b70ece140423f40a582be04ca02ec5a30b52057c2d387fb0b8a0174335844f04c603ba02ec0590b4616a426f82f705ea017432a80f5017501762d185a70b521fec05487e9088618442ee85a50ffa121c0af80590b360174168825b00da036c07a86b5094e13140a580ab014e202a02ec6270b4616a402e87670b4e1fec05487e90886029430885ed0bba16943fe829d090e057c02c859b05d60b8c16c861d01ea15ac2ab806d01b61ad425382b7098a1e7414280fd072a051c055880a814b16a42d182d7043e086c375871f0b46169c2d487fb0b36187407a80a50add02a62d185a900ba1d9c31385ed0b4a1ff414e815f00b2169c3fd859b09be0bdc17a80dd01be1ad4036825b057a0b6430e80f5019602ec3f08655088e087c10d856f0dd61c7c052c4e5029101762f685dd0b8a16942d185a90ffa0a740af80590b4e1fec2cd84df05ee0bd412f805d0cd604ac25e84430fd2037406f86b500da0af416c814b00f602dc32a80a90b52168c16980a50296037435a40a98b4616a42d387fb0256112c3dc84430fd212f42e2805d0cd6) (ReplayFast.packedGroup 6 0x132c1d9403980260602014c163009a1214099401f84c6113c26282d501dd006e00f800d16e6006a00fc01f000e135426f802900720ebc2ed801a8073006c00f85a50b460bdc26a82f505d61f4433081f10e46023401c805100120344348401f8b4a168c2d482f709be0bd417580bb0cb2007c08e851b03e104762d185a50fa21c8c027808c81e707fc44b401f89be0bd417b80bb0052006c2d285a909b6135417582e3075e0edc021801f07aa026c106832306ce1dc43a0401f8a0200842d185a509be0bd417b80bb0cb20fc411181630052006c03d85a70ffe166c26d82e306be007c3df84e70162300c3b88625041a185c3ac85bd02820fa419880ae8053168c2d284d500360054001804105d60bdc01d813d0d22137c17a85a70b5200a402180f301761964010815f00f6166c272811d0a02300c31286170b7a0adc0258723009a1f4403484db020613e45e88bb701b1047626f84d505ea0bac0f883b300b1040e00a854881e70d6c27b40298052019e00a8002805300a400d807b0b4a168c2d387ff00420bdc26f84db09aa0bac01d8041027a1a440af806709ce13a43df86f106ca00b400c8221005e196433783f104c6113c60480ae80530bec00d85a50b46169c3ff802105ee1354175831501e61efc1f784e708960cfc2fc86230c0e00a45cf800310660104435813d0d2204b421284170fcd00a60058017005103ce00d85a50b460bac17183490052005c0018041050a045c3d140679152006c2d285a305d60b8c020828510d609ec3d14029803616942d185a70ffe008417a82f105d6071c37884e9110a2e7c41981eb03ae1c8a00dc5a50b46169c3ff802105ea0bc410c801b0052019c034884d09ce13a43df86f10692071a034c5a90b4e2e2a033c029043216942d185a70ffe0bdc26f82f501e601a432c80b906a2019a034c0290036200c010859b09ca040c08e806905a2012428082b70576300a08ec4110052211c2d285a3000e0324406866f003a0c02081c02910aa006c2d285a30b4e1ffc17882eb0fce151c125876a80d316942d18029023a1ae44108069109e000c0148821003616942d182f709be13541758211027a20fc3488103009a1fdc3e88375075d08462d485a509be135417a82eb008a05260f583af0a450476014801b0b4a168c17b84cd05ea0bac1718159178e000c41081130d2207ac12d4029843216942d182f709be133417a82e300ce00a41a880b90cb204740a4815901ba036c3bd85e9103a028c41c81ab801a2f1a0a4c21900ce00a41a882f70b46169426f82f50172196417186b900fa1d6410885a50b461ae4033821909be0bd417b802906a202e432c807f0fb60c7c075807d0eb2063c5fc411d8b4a168c2d387ff0cde113c131821900ce00a41a884df05ea0bdc05c865902c60c5426682e3087a2df407787ed01ca170c0ac86390c1610c424e87f708e20f7a014c0670b4a168c2d387ff0042047427486f100360bd417881c70052086401781c305d60b8c0018beb16d20af4125831f0d96034a08ec01b11b622142d285a305e20bac12588a904861daa033c219005710f4192401b8b4a168c2d387ff00420bdc26f82f5005602e432c806700361efc14c84e7109a028c1698832803716a408e85a709f20ca400d80ed00ce047e0cc8022823b047400d85a50b46004c001806709be0bd417b802b017219642d387ff0042136c1788367038a1bc40c0817f09d2032c426831301460184419411d8b4a168c009800300ce008426f82f505ee00ac05c865907e2058c10c85a70ffe166c26d84cd05c61dc41b38149063e1fb422181ab02b2044c08e811f0d221e8c3fb829101e6028c2b641ab8ee2006c2d285a30026000c03384df05ea0bdc01580b90cb2169c3ff80210d7203ac07980a300fa1d640c786f1030205fc27480cb1066018418941498ee2086400d85a30b4a137c17a82f7005602e432c85a70ffe1f6c19380dd0d7201fc079c855109a159442b401b8b4a168c009800300ce137c17a82f7005602e432c82190cde007400d87bf0de203cc0d9860103560c7c15e818f01c61a940a441ab89be0bd417b80b901ca1b2c0a4c63301aa034c182814900b103ce2d185a509be0bd417b802b017219640b185a70ffe113c13180ef0b8e18ac2dc85cb0c2e1894033801b0de200743df8013000600841f882230432166c26682f105c6071427283470a7601a415b82110eb20af410283df007e209a033c02b0432019c3b8843d0b4a168c17882e3103a17a412a877a80cf206c2d285a30b4e1ffc2d88816805705b42d285a30b4e1ffc010801905ae0884033802d00561bc433784e904c206ac0b0844f053603ca033c5a50b46169c3ff802105ea0b8c1c884e90de206c4033889d057e2152033c5a30b4a0b5c2d387ff00420e4427486f1005e19bc0d8865902c6019c110801905ea0b8c2b4856701e6171c31585b9015e0844101875880d301242d285a309be13542808069076e1a4402687d0835709840d5439184320b5c1a88013072206c407a8030872321342d285a305ea0b8c1c842d7802616942d185a70ffe008417a82e30f7e139c14c884d05ae00d40d8839191320afe10282be85af0bdc26f82f5016e0b4e009821909be13341698003064200fc1ef42d3887a086214cc5a90b4e13da10cc2f505c6137c26683e1041e)))) (q (q (ReplayFast.packedGroup 6 0x1ce617a82f105d60b8c4198831065e20b2395c2990b52168c38c85270e3919860c985ba88371d5433084db09be2e3c1ae85a90b4a147428d81d107461cac13081930b76072a20bc4170532106a395c2eb05ea07ac0e884db09be0d7439580b104c316a42d1826105321ce4292873c8e5706c40cc872b113216dc0c4472b83620664395829903951d565c785a90b4e169426f84db05ea0bac27b851d0a3613e41af83a3037e07aa3a6c1d702e119865c78661099a137c1f080430b52169417a82eb0a3a146c1d181eb02f2000a395c72b07d2072a395c3190b760cbc0c488928cc3133426f83e10cc21d543958043074616a42d282f505d62e7428e472b8326136c26f835d008616a42d280b10a3a146c5fe8097029a1cac17f88928e571d34144886b11be16dc140872a8eab16a42d283810a351d360ff84168e9704f415480d68e83005c18742ad855a07c239dc2cb02b11cde29b850e8e630f14394c2030c251c9e422884709c51c8619484fa8e3f074436e415382a6082404f470183fe0622309c61303951bde0fe86d68deb07740e646f1849e062a377c1d1030609041c085090dd70c4c20885508dcf02e4039463183a218c2371c0bd14a11b8611681f08dbf0a9c11282f88dbb004c0bf46d98aca13ca36bcb7902fe1b560e881ca8da308c429f46cb939e0cc447c46c994060cc447f46c78c1a119a362c33112391b0e1fb83228d8306cc0c946bf801e2dca33fc1dd00a5184e1b585070a6101e61ad867e80eb01e40008074831f063c30946bd84d615ca300c3c30c020c6235bc41106051ad61dc8b7c8c370ca430d46a5884a0c4a34cc1b704a20652348c3c106d51a3e29b84f0836b06d40c9468d8ae613e2345c34706451a0e0ce81708cff002c188467b87820c7233cc015061d19de1a383248cdf0e241b5466b88aa15ca32bc24302e9195607a8007006d194e1948411062118fe0ce81888c770cbc18d463983fa072a319c333063518b600b81d10c5a18c60cc817e8c5f06640ca462d8702141c187832909e118ae19e89188c5315942a7462787860daa311c041029a025a310c24903050ea61d483128c3f076430c461d86620c6a30dc605064518660d481708c2f09340cb46158332064a309c19703ee072a308c171039606640fb81928c1f00f4380460b854207c2303c017062518161dc836a8c07005c0c1460186d60ca41c0830e8bff00f409a81268bef0e341b54581801e2f1a262c3c30639058631084c4803f058400f456f808a1602068c59d01a111fe2cf847e842f168410b405d80ba006a0afc59f0add04c60af8130825f057c09740ad82c602b2077c16101dd162e2ce858a8bb317dc2ec45fb8c2e17ea0aec62b02b902fe31880be8be718c42ff44c58c2a13122f8c6130989170630884c485b317cc16c45bf8be20b6205fc5bf017d05762e080be828f05740a340af82c602ba08ec5a5023908462d2821084b705ac12d413382d604ca2fcc01706210ade0b182b68beb168460145ef87f62f4a2f6c26d176517a60098bae8bcf0a645d340bb82d602ea05ac16b016902e60b580b8816f05ac05b413d82ce04f22a0c5a90a8114fe2d4853e8a7b16a429e45738b4e15ca2b8c5a70ae105660b281588b33168c2cc45978b46165a2cac5a30b2916462d285908b1f16942c745df855a2efa2eec2d9098a18642fa45d783b205c2265c2d90bee17d2059c03b016601ca1f1c19f03150e46020839087bb0f8c26583dc8ba70e2417f429788220c020f0c1e1052d17461ae800b06c9172e230836e8b93169c2d180210fb2139c3d845678ace0f0442545c5804216a42d285c48b8f161c46d45c58f1a15dc3ea45c38b2600822dec14d17c9129e0028bc6893b045c253849c8b63169c2d287bb0aea1ed22d6c537118916ae27486d68abf15942af441b8b52106c2d584ed09d21eb22d5c5a90b4e1f4c27587ae8b1b06940c5458188e20dfa064c003019203922b6c5a90b4e1afc3a284e90e8515ae01087d909d21b8a294c1170939105e2d38416883716a42d3841a882f105c29486c509ce1af22b4c1d90399159e1e283cb118115662d385a300421fd427486e68aab16a42d280210fde15dc3c845498b0e1602130c5a90b4609822a1c5930b0514ee43588cf098311941b744178b52169c26043618b52169c2d28360843b169c2d18021043a105c27587bc8a5313a4275873a898716942d186c90d8e15d436044c18ea21b0c2768738897b053407544a7853216a42d1878d0a4e1e3a24ec5a90b461cb439a85250e61120e14081ce88f321ec05e88b0888f16942d187490e8e10c62ba836e88371b7c37084e70da9105e2d385a3043a1bba1f5c5930a650e5606080e280db169c2d1806c844316a42d387450e86139c39b406d844201b42aa85530e4d01b62d185a7044201b42ab874c8723053404f436388560c721b0c7f90dd213b43db433f8af615e400d42f78782231216bc011061d0b562d280650f1615d43c442d38712218a168c6f70a4a1bd215fc20303950af61e2836e8577080c0e7429b90760e3447242998a5614a4010428580ca16a42d287c10a4a1c3428287c284c31cdc3d885270f59096e11780b684431ca42ac874a84330d8426c836284230ac42c8420187f6122c2714133880202da08ec4930b1d034614e858a811b002c1004051898e) (ReplayFast.packedGroup 6 0x169c2d285a30ffe017429b841b8b26238a203c4eb061d05de0bb81ec82f3139c19484e500ba169c2d284df09aa0bac17181790b7622d41d6832509861f3417e87e3080e1fcc19f82870f3d05e626184e70652139420d81790822152c46944eb85ea0bc42f044c380ba23442c388d2889709f40e7441b8652169c2d2836109d6139c3764417836205fa1f7cb9f041d0fa626f84db0ba1029e1f480a7067e15621f4c5a90b4e16941f4833f0aea1e6c3cf84e90d9d0fa62d2855507d213a437285770d990fa62d385a50fe615dc3c943738b4e168c3fa833f0f410c1e0d5847285a30cfc2d285a30f0e15d43c2429985ea0b8c10641c5808a11c40e2837c80bb01740fb85a90b4a1b5428e42938aca156a10fc1d7039507161c082fe828708140c4406d85320dba031c0410242018c04b405d80da16942d4851b00ba0e7414c8381028607141b588a6838b0a641b58203109601045bf41438b4a16a428d805d0a3a0bac1d582f503d6050600b800280bb16a42d2851d0a36137c26a821f00ba05040c9806d028616a42d2851b09be136c26a84cd07460fa41018726828301b40a181410b4a16a428d839d00da0a641c081c506d6225a0e2c1ff00d905e617a82f10bf216cc188406d8b4a16a428d806d073a017426f84d5099a10f45be832507be0c141838bdd179501b60a1806d117a164c45f406d80da064c0a185a90b4a14742d385a300361d5c45d85450bda1c92036c2f105c6095402e843d00ba050c2d285a90a36137c26a84cd05ea0bc4193806d064a22f4475889f06920c1c1ce8069103a07141ef88dd034a2f7423984c282870a4c0a185a50b52146c168851d06e605e40fc82eb05c60a1c2b7852886e70bac1718293050e050c2d285a90a360b4417d805d09be136c5fc802b06ce0024001804506e614a2149c5a50b52146c16883a30c8614720a1c05d05a216942d4851b0746050c1f482fb0a3a137c26d82f505d60ae40f5817903621dc414943e980860f5404d87030645050e0c985a50b52146c16883a30a3a190c2d485a50a3a146c02e82b900860f5404d814317f90d06101885485a30bec2d485a50a3a146c26f84d5043f087c1d7429386ce0c8c0fcc3730005052646f859311b9017602e85a90836137c26683d90b4a0bd4175814903f20a4c3b881eb0a4608841c086911102075c4184293852601742d485a709f206640a482d1172d0a4e02e85a90b4e13e40cc814908360b4426f84cd07b20a4a168c2990782062444a40a9878a02a215cc20303fe210a149c3e9088e23320fcc5a70b52017427c81990e0201742d485a709ee13e40fc829309be133420d83d916f6052444a83c11086080c22388a0852716a42d284df09b60bd4178835f03820eac0f4852283f316a402e85a503f207820a4c2eb083601740a482f517da07ac46085a70b5213dc19484df099a0f64149889703c22e7c2b383188527169c2d484f905ea0bc40c28b9703822dec2b342218b52168c16841498b4e16a427c81990ee21c0444b405d8836137c26683d90b52169417a82eb00ba052428e81d103d6088410b8b89112d088646088cf09be136c40a8365066609820a4c1490b5216940fcc3ab0a3501760a4841b09be13341ec84db00ba09841b2800b03f20f1414c83c11092000c20d84d5099a0bac171804110ca2f9c239828b08ca0a0439742178362064a0fcc21703fe137c266841b07b2179c26d805d04c20d942d385a303f2064c2db88a1086215aa0fcc20303f2137c266841b07b2179c00c802d005e088421885a70b4600843ec86510cd20fc40578263089e16e433280f0844307fc10180190b460bd4175873910b222842938b7b036220ec0f5888d03ae1c7210bc4df09b6133420d83d900ba09841b280190b52169c2d285a30b361d243a187470e8a085c2b68539005a00bc320865f02c6098c22782210e5a0a4c15c866c844309d40e7421789be133420d83d9042d017620d84df099a0f641948661078201741108217888e237a02ec6610782052417d84df099a106c1ec84170b8a14042d385a307de149c10b87d90c4a112c2fd8341003201722e2c8df05d60b8c2e2441789be133420d83d90bce19841e08329082e0ccc2e4852708621ce62d482f505d6207c10181ff10b222845bd81b1107607ac44681d70e311bee1c0836a8cc30ca426f84cd08360f6446186610442172429382eb05c623342e2c2870b8919862d485a50532198427380210ea623342bb81ce8cc30a642d485a70b461d4429287568293137c266841b07b2136c1ae8261029216ee46788c1065e22d20a4c6fb0e720f040a488b70cc2237a0a4c4db09be0d74266841b07b209840588417044216ec0a487548e73136c26f835d099a106c1ec82610162230c459873d04420e2c1e2873916f6212237dc4db09be0d74266841b07b2098437d873e8eab136c26f835d099a106c1ec826109aa080c39e8727065e213239fc8cd117e0cbc46f46fb89b6137c1ae84cd08360f6413080b10b52135437d86610e7a111c1e2884916f60ebc03285250e7d1cf626d84df06ba133420d83d91186105c13080b1040616ec424814983620522330c4db09be0d74266841b07b2098405883c1065e111c2db8661040606c4426814996f6052237dc691116505262d485a509be135417a82eb02910b4639582d10df5)) (q (ReplayFast.packedGroup 6 0x8742d885750b561eda058c0f30b6601b2054c0a907722df403640a980ba2364079836b0a760e241c688b70c1e20ca036c06d0162061405485b700da02a446f80b1030a03cc26f84cd05ea0b8c1ec820d0b5e111a054c0b1030a0bd4171820d099a02a405981410512137c1ec849c81670bac17a805d03da02c40c280f30b52169c26f84d505e205ec0c784f909ee07041ad83ad0166178429c85c6831f05ec17582f500ba07b403685af016201b402e88d9030a03cc2db86f906d505ee0588185053102a605880f309be13341ed817b0152061417a82e3041601742d485a505722e5c3a3856d118902a605480f282f7137c26683db00da03cc2d78212828301042d485a709be136c27c84f7037e05041af40b189be13341ec806d031e22640f080b102f5084e02e88d905ea0b8c426820f042505ee02e806d11b203cc33788b681630784058805d00da236407985a90b4a0bd4175817b03da1c6c38c850306d5078603685ae82f7017417a82eb05c6005c0bd8417042e0fbc0f8417b802e01b446180f300ba137c26d84d506ca0c3c1c083b3173e189c42640b180ba01b446c82f505c607440bd81dd1066003c20b80b1173e083c13040b189be136c1b2805d00da236407984d5075a22dc05885b8831f063c44a805d11360b8c17a80f303c2082c42183c30427080c2d641e1831e03cc02e889b04260e3441385a70b5213e40f081bf09be13dc26d8b9f06bd084e0c788950d2203ca0f0c05d113616a42d384f7065213e417a82f103820d6c2e98892831f0bac17a805d0ee207b42d485a709f203cc0f082f70b7607640c7822083c303cc2d485a709ee0ca402e81e1063223120f0c1e105f61dc417582f500ba07b41b5836f071a0e14109833f0a961cac0e54213839e073410985e703b217922d6c5a90b4a1d1c2b6c36b0a061d0a130c06d118603cc42683c309be136c1b284cd07b6098437d87410161159e02e856c81e716b42b3806d119e03cc00a81e08b5b159c079806d119e078435280f30ace01b4467805d09be13541d98771110623440ec82eb05ea07b40f08b9f0ba1159e469805d11a2159c467853702f216b4277456780d222d40798771110616a42d384f7065213e40cc805d11a216940b8817305fe0c0428385090ff2151c46940f381e601744688643119e14dc2b380208c87225c2d485a716f213e2320c79502021a2210ec2f505e200145ef81c7043918960d5886e8bf72f1c437436180ba0d8447245c58b8a1f1a2f0c2f505e20bac17185e1071a20b41c485e180ba22e41c588348ba3137c26682f505c60f7c10782208167001405945c98a8a05ca292c52506d5171e03286f30a4e1c422e2c5a70b4a1f3428287128b870e2c1b545bb91060f0444045b38d6a0dba2d6c56511a9166e01e813500ed05ee02e817b11b115b647181d91111154e0108503003513a6010801b0a6e171a261c04508e20df21a0c5750d3d0a163bf85250f0d05de28385050f15045e08b82eb05c60a1c02e85a90b4a1e043c2877d0a0621bc05e88aa80db0d042dd855302f2017426f84d5099a0f6403683b302ee16cc1c6883082ef0bd4175805d03e213942d484df09b60f0414281770ada0d92036c4df099a0f641a0806d0aa616ec0bc84e50b52136c261836502ee01742d485a50b5a1edc2cd87ac898701742d482f505c613a42b685ad173e212410783c5098515b62d485a50ad916ce02e85a90b4a16b43e487c10b37161c5f344e98d220dac1e28b9f10910d062a985bb09ca01742d484df09b6135426688c709d20d942cd83d90a6e0f043e083410a61166e27284df09b613a41b28553118e16ec2d485a5099a0f642b6c53707821f54284856d179913a62a985bb02f2231c2d484df099a0f640bbc53707821eb2036c5530b7605e4272805d0b52137c26d84d5075a0d7403688bb071214dc3d2406d89be135402e83ad09b613941ae817709d201b40e6833f06c113a62d485a50b6505de02e85a90b4e169417a82eb0f4a1ea43d3859b0a8a13a438581770ebd16ee26d84df09ca16ec1ae805d11c205e402e85a705d60b8c47188e5050e22ac2b2827d0f0516ee0bc80150b7610ac02e84df09aa1334212831317962f1c1d945bb80ba0c6c46245b98712166a2d9c5070a121eda2cdc5a90b4a1e9428287a88adb017417a82eb03ee1cac0f681f1042e2dec15c417782ee1b4a2a9c8c111aa017446881790a6e008427785530635159e46b859311a905e62ac81790652235c2b38be706d515ae3028b7c8acf235c02e88e507020d8416b829a8ab30ca40154555870204ac1b0454b80ba0bd417882eb05c623940ec888a8a732fbc0ec81dd1049139e0ec81ca868307dc1a08b7b0765130e1018742886305e4203c8eb0aca23a21b9c009082d01b603681ca86c3235c1c488be82f305e4010837306c215d42c3840706da234a203c36102f200842bb85a90b4e101c5f48798880f0dcc272832902f20e041b0850909da101c21842d385a621a2203c05d0b520c3c5d284070d7510c61b983610b0e10c21b0c5a50b4e16a40bc87f906520d841b984e50a160e04203864f0aca10c6469838911750dce0bc805d0b86238a0bcc1790652139c261853700ba137c266837305ee0f6421885c886e70bac17184eb08620dbc230828706e514a62c9855a89d70ee419144c389ce) (q (ReplayFast.packedGroup 6 0x137435e401d803a03c2266c10502ca059c25cc10b0ce912ae26782e10b3103be2e680ee893b1a1c08086ae892f040424386b0891f05940b381690cba040432d447990ce208c1c6886c888f0bc4034429b88360a6a218c2030a61045608a848f0279107e1ce837c88370c941fa832683d70abc11281ea882f0df41f9837e87330e64261440789160eca1f7c3f70a810fa61a4832487b700045f143b589721662145c48b0bf20fec14543a980220ea21d8c41d06210eb620f8435081d0e160a084ad06f90dc60b58167001e01c20a5c16502d2052a1b0c5870a210cfe0b2816901c90c8e07786650c990c1e136826503290be619e830084b7003c0f4818283e700c401b840104b507be0f782e703e50bde132818085eb0f2c5c042f188b2114419242eb898e134c1ef42e383ce078c03042d78556047216ac04307aa0dea169c253032d0b460d880090d8206041b982b9832a0b1c132800485370d9c192428d851a0a661e283cb16390a3e16684b902b10a3650283c1140d09ae0d9826b03290a2e255806908a611442fc428987160bfa0ddc00903760602130c33d05fd08be1ff8540844300240d88212843b2c7c1988b12842705fc1538180841b06cc0ca420b876a134c1d8420186620bfa0fac1b90325038625b83dd07be0fd4070832483c311942c141c1836613f20c7c16b02d200240d8803082f7125c2c7417987ee08ac2a04177895e01a20a4c31b0aae062a098c4870eda2eac2c58281026105061ce837a825708dc05d4117834a13ca084c3ab05ad01de03b8071045e02e2002c0050dbd03ce0028200815300141b84069800a138a030c00505f1017614682db051d00861c0801b87720dea002c00500ba006c0308021083501862c988e68043006c00280f304fa0bac17182870b5216942c3879b004214dc0a4402185d60b8c143801b0b52169417a879b00421dc410685270e65008617582e3050e006c002805d0b4a0bd40f687070b26159a00dc1090036001402e85a70b460bc417582e3050e008445588e10cce09f43b887a1049615143ae402185d60b8c143801b0042001402e85a305ea02a42828587115a1c240f8806100d2000a084c00500ba042427488d882130bac1718287000a01742d385a3021222ac47088e304fa15943d041098a6e0082079c593115d01ae32086b080d301745d284df09aa01ac1db40658e661cd42ba872e800b16a42d3800511be13e40cc870111421dc4034400581e6019402e88e505ea0bc417582e309ca0014084832907d2045c445812b0a6e13c4318850e82570bd417882eb05c6045c44584e500ca017447288e901e6001408483e906521bbc09584f1033205fc0f88b9f057e2162095c05d0a6e239208bc00500ba239447485a90b4a0bd417882eb02da07640f688b104961bf2084c05d11ca0c3c3a0800b111a187c40f400581e60174472800507020e7c41d81dd0e6d03ce032810901e6237a084c5a90b4e137c26d84f909ee06641af81bf00d103ce45f8065119a137c26d84e5065e0d7418d842b000a0bfc18083810822103c238811680d322342a5817080cb017447285a90b4e019446f84f700d20ca445f82ff071e20ec605800480cb101c02e88e5000a14dc032406d87aa0dfa032c4ef06520c8c27583d5179a080c42c400581e601b400283810ad500160028065021203cc02e829b0b0211e2032c06d000a04241b0806900ca237c2aa881f05ea0bc444681c7028218642d485a502f104260028177031e0424095417782ee0424002832902570bfc45f4109800a01b40958109061e0ca403488df00ca05ec0e8817f03321a3a0bdc00500da0194034873711bd04ae032800500da01a446f812b0b520bd417881c7028214dc36d4109800a042400a88be8213001417a82f105d60b8c084801311150426006817b02da042417f818f800a16a42d38329086213dc46f417b800a03cc02e836100220a6a0bcc5090a0e1ba20bbc06d0b4e15643d3414191be207c0d4888c8213019402e85a90b4e137c26a82f505d60ecc0fa85c481671a0435181010f1102c6338869502121a4a03fc07f06d5029e25485d480cb0174472800580da017426f84d5000a01a41d680a70162106c03240b180da001403480f309aa13342f0830701e601b400280690bc2017405380b108ca1892058c05d000a029c2d485a709f206640588771110e238c02e85a70b46164c00d87f50b922382058c05d014e238c2c98666814f137c26a805d00da001403483ad0152164c05340a98aa60192053c00500da01a42d485a709ee0ca432782ff1179016600b817e800b02a407980b108c20cfc2328179000a073402c80110282029c0cc868f00ba17ea02cc0b100ba137c26a83b300da04ac05982f501760bac0f88539002e060c1898177019e01620bbc2eb00ba137c26a83b3067e0b8c2ba828700ba16a42d286490f36013c0bb883481670bac19f846105c60a1c16a4005816203cc02e85a90b4a137c26a83ad000a178403285750a4a1f22002c4df09aa01741d680b108c20cfc0798465000a003c0a082d5178e0b4c437400589be135402e83ad015202c419f80f308ca05e42d282f505e20bac0f681cd016606640e384f1000a05041688177005a2f620a0c2eb05c62f1c14540b3815202c423081790b52169417582e3014e0a2c01e800317be) (ReplayFast.packedGroup 6 0xeba271c11900051386114820e82bf2fdc0af44bb880612ea26fc03f04891376011830101da104406b44db800e07ce07a81f2892b034c06b84950279038607084b70e76065a223c44707c1135e00b818089ab2c0c577838f131d134e2c98a4a899f09bc07144cb8806150225dc237016d047628f851b055e047225cc2c904a912c614382c502450d2e1a586c309ed058e1cf830e8203058c080428b8516181a255c135024112a6043846104ea04fc09444a58026001c493449d87fe1b4224dc24101da035a24bc1b90329123e0df8009030112261ea8326889f1134227448783ee0642227c319089e0622242c5930af911e61c08520817308cc05c445589621652227c1990e41113629a8530886f074428f43f1849e2e0a1f6c1d70399085e1408ba0831f063c10b422183fe1b5a10bc221042e06c41b9819503020894163830700c10ae636081b303020ae40bf4005860e00121dfc389077d0f662ec8608879b0f5c1e88068877f186c17f43b583b218421b1c3b906c504ce0188133006d0ec61c7844480370e0400d8318874729f413d8b1a838f064c0cb8267038d0e4e55b81a5154d056e0d4815a870b0cc418c437f865e05c4222850709e10d462158326869b0ca42158324868304d406a42a7833a05ca0f6c2a703d90bde12582a901a9098e197826285e70f041b742ef87a60b6621c832685a307dc30a817281ef03d407b80df032a065c11381c6859b0cc42e942a587121a42148c46506d905de1bf841702ed09e64e983c113a1098e198890684b302f4503423d85022db2111c3310601086e1a68211886e0c920b5c48909220df20b3c0bd13e105964e480bd13c105861a8832482b705cc2a384f28293090c18185510a1205d2098c32f060104b613e8568825709f40e6410f817a272a083c0170ddd04062d08160803f167c00f40ff84ce0bda078c39d070903461ab83b0816700342cd40b183ba072a056c2cd076902ae0c782d0814b115435e407d880604aa03dc49b042101ae0a484f280cb12342c7404d854a163a025c00f03d205fa014ca21078228a200ec065003a044400e8065020e019400e816502ce0434339401d82ce007433e806502ca12e200ec06501fe00a402582790039012e0b5816500ca03fc080863d00fa059c2d0859d05e61ac428985150d4601d402688008053133c170859902d6059403280ff020218f411182f300fa059c10d80b10a2e1a8c28a849700d60a44280834101a218d40878028803b019407f848f003a113c177823c803b059403280ff0202123c00e825904c61a5c269823c803b05ac0b2806501fe040431e8291091e01f428084dd02b6059c2708bcf05b217f400e86a10262012c03d85dd092e121424080b301e21aa42898019060a0bcc1b384e5015501ee03280ff02020594350807b02ca019407f8101099e059c27082e1079a1a9c1f0831f0d5612942cc80a48097056c07f8291179e04c426586370b7e12a40b5816500ca040431e807d0a02133c0b382e1025a02b425d804b009a02c4059851900d6121c2c5413182d6059403280ff020218f4148807d0a02059c1f683f101660bcc289851700d602c40258130825b16fc2ee84a9025a02b207fc06502ca03fc34d40ab84460fc4055416187e205842fa43238b8217cc1c942f382ca059c34281010d5908f6032823d0f2501ae032816502ce01aa11ec16502ce12720b4c2430297075c0ba407f847a0632032c2f302ca059c0928877099e0ba426b82e10b3201fc2c7816902ca059c09288730b26052c03285790eb1052e0b28167024a133c0b584e1040620f404e832302960f620b4c16502ce049443985930e9e05a4101836f107a0c8c43342f382ca059c092887702ca059c092885d056f09f45d141478b2615820a2c03f07460df203fc14502ca059c092807f10ed05160b28167024a21dc0b582e909ae163c15b407d85d201f40a2816502ce04940b584d70b2221dc0a384ab056f0adc2bc85750c950ade324857b0cb1051e0a2816502ce049443b807d00ff05ac323827d10b901f60a2816502ce0494226886d00fe051c43382b7007e010c411883d03ba01f215bc38106f9051e1c0886d02d6059c1b4838908f2218403a801103a201c401d84de80ff05940b38125028a21b4226816b00fe07440ec81dd10b6208c00784d500dd01fe0a2816502ce0494226886d09c2135c17984db10ce0ecc024836d00fe128428782b70b6a0efc0a344df80fa20f226dc16502ce04940a284db107a072c191c04302d6059419144db889a01f603e81ca86e306fc0bf42f3828a05940b38125089a0ba4179837103e21c3c38282e909ae164443b85790e290dc60b5816705d20bcc03a81ed06e2135601d803f107a01fc43344cd878a0daa226c14502ca059c09284cf05c221dc22684878b320d061a085790aee1aca1a0c3410d3511360b28167024a051443b84d705d21644358869d0af612ac35c416983ee05ac0b283b9013a05a2191c1f7012d05a6040883c828b05a4088814482d305140b2816702d2041c3394169821a051626684e105e613540b484cd0cc60bbc3c984db02ce19f40b5864702ca1a6c0ad82e909ae1134111844f04c60a7424381450645121e24383f1003d136e26684e105e6168426ac53f0f2111362c88640803b17f4226801c85df1374177857289a7))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4408b81bb123518ae53286351516290c21e8a8f048618f419383b90c562a4231eca55033e2a3c31bc24302e518d65328635148610f41938a9307722a4431b8a550d8207dc1f54637887a2a4419383b9152607fc1f54635887a2a4454781611236090c1538a55064e0ee4315ca9305a30b441f541bb887a10042f185570592095412381ba8c170d6431545fd8932017c09e402980520f2c1e28b4e8b2b0f042e144b5896a16522a3c1d903ae26820b7c16f031514f629e827d04f62a7a29ecb39050229a21fbc3f707fe151a157cb87083e0abc28f441d8a3e146c157c2af00c90d1610181ff13ed0a7e1a2829e87df0fbc2a3853c87eb004401f8578868b10741a2830a853f0a7c30583d307e912b6598858716550c1624883fb060a0d142fe840e891710cc212848b095a2f2a248c48b0922103a318c00b17b917c620e8472887310e413d8281164d10e6531827d151110ce212840e879f002c001431f8c6210e42198235079e0c7c2f8830a8c6310e421982350c170a7c2398378845b08b4305442180222ffa1d4c06908420ea2315c35500d108d61cd82348a0b164c58d407d8176141403e82ed0d190fd62ce806886f70c2c18983f506f518961d2835517250f661ec812e8c370744095447388da11ca1d1c3a30c2b0a0413e8a608ab3280c0fe8ade89d706b40d78060869b075c308433f8db20d342af42f98b2615620adc33d02b60be216ec0f5067d09b60cf8142806f03d40198037046602240e182dd04da13ac069460983fe112a301c0150c0117ee0fb821e8a83010404f4533946a2d6c1e18b62895700f425543a18aca15721bec41706fa0e8403444f785020aea108c345042112360ec82be88e711a403441a5848616e2035c333034a01aa224c48b00a211ca1afc4fd07fe0d7a155c48d055503be22480ee88ff11fc27b42d785ae180a291c00d0a65058e0088162880300240c740b9875607a416b825a805b100401680b885af016400b83130e820b5c2cd852288af17ec0eb81d912d111462288456846308c42a04429879610a22fec46f00d111ae2358423081d17ee4ae81dd13d517d64ba80bd133517ce1ce882f0a4d03c61ce814101e217ca285c5370a1517ce184867907ea109a1b1c20306c5006e197801a8af700fc00780028aa70ccc18c4533826a2f12265c39d0aa509762bd8532806703d401940ef84ba10640778608806700040194237846e132a0acc15901c91536121854c868726f40ec8984846b0e5c03441c7846a071a183c015182d0a7e1e78342844f089c0cb8307053d17c621c842100d10c5e198831706de10ac23083010822103a2f3c39f0e8100160ca8181000a064a22dc20905a50ff61e1872886c70f2c5e640b787220d8c25e408b87861bec1894035837200d2036c04300d9016e22d8572806b064c1ad800b011a00d41fe80030116016c05b45e5871e0774288430f8cee1a2c1a384af061d178625b856e8bb30e3c100424b84ca095416d824a816b08cc05a45d5849e16321f9c3fb06c908e60cf82390315038e07a80e2861f0054187831107e6109a2e8c0d704ca0bda154c5df09322e44301805f05511736101844a85530aa409e45c9864a155c07280f906cd171e16982530596038a2e2c5c5065e1b122e2c62b150108e611c81728b7f0e3c18140f781ee035c06a83070b7d0bde17b80d68b7f0aa412545bb83ae04aa2dcc1a902e516de230836c826f0b9c176824a8227001c07a80d501ae04dc089824b04ca038a2dac389088916c61c486268b5f0f045c045ad87820c622d5c46104fa1522010c31900420bfa00dc01b088916a602082448b4f0e3439b45a583be05d22d1c74b01a9115e22b80d485630e341b042ab80ca0aac15880d88b430b6c173820e84532f5411282db041d02de11480b68b3f12b41ef459d88420c220f5c51b03d6147a2cdc23509ea08ba2ccc357062116460068b728b1710f420745838ad625bc0ee8a4685b301a41e682d888bf0f6c5ee427388be09cc2b942c385862b240ee8982858707640eb89b4853f0a7c16180608afb005c0c9819509ae00160bf82c7000915e60a0841f0152149a1fcc3f90a0905ae20b843d07aa0f4c207816b088d0e4e1c9819d03522b9227bc939065e24ea10ec21d08ff0ccc19e8b0e84bf109c188415989ee05620afc25f08fe15140af457783ae264a2bac575134e09ec4be4575850209f44b9456d829a04822b5c1d703b225e22b3c7170be115860a680e48ab314dc297455781ea03922aac2e504da125200ec461081d001600e8004884f00742134177803a05da223c01d088d0ae600e82b8879b00741e642e3803a0b8a145c01d051503ce00e80f2815300740544069803a01a2030c01d00c10d0e1cb834306f700041bd434386860e5c18745538796080c21881cb0a6a10da2a5c2c701390d261a4802a8a8f0e740a08001061d14ee1e084c086e300241b8453987860c6219fc00701a90ba613a854285c3075c04c401d803a103419f401d85d20b84143801c8a4f0e741874525884a17e228cc3cb063114561a383108a270e340ee83608a1f0f14214c20307d5045e2b28116884f109c21480688a130ca427e4227832a089c0cb450785860b4a1aec35d06ca002c1894505846602ea281c28104fa28f227bc2c901d10aae155858e89d7044c0ac44e987fa) (ReplayFast.packedGroup 6 0x292a077c10101de28fc53e851714ed03be01c810101de04c41a5815b02be05842da832f088a29a429c838b13ae25e45ba83e282b7299c5408a9507120bfc31385c513aa2a5c5ba824304cd04c65228a47077e29042d883b107d225ba080c0ef006e00e4080813114fa298430a81cf03ee064c0cc8173048629e2098c039006e03bc080834b007200dc0b8813102b606dc2b282430a9a05d40b9858503a206642908195070209342228439047d06de542832f088a0d3413e844b0a720e044bd81cd03ee27640e8819316ea071c28f415b95122a8c1a6832f02b614e411c413194c60d341978131088a14e41c384d7046505c65338a9b089607dc0c9819902e6090c54b4101947e291452681010b5e2902080ca3d089607dc0cb8193049a066419f8a4881df0f9c0db8037007203bc5388a7b14fa29841e08a7904860b42077c3e7036e00dc077803700722a945438a6d04fa073c0fb81f512420f041c240ef807204040af8161076a29a429e844b03ee07d40cb8193123e09340cc8331044608fc17f802308fa090c077416194c604b4541415f90ea21e454f8161154504060808038828f0f0c1c24101820214042728593059207dc0cb8193049a06640a3855d02e605c422181c90a8615fc231815e8593112c16483ea82032a241a6850109ca0f043488385070e08e42628203010a10c4217842d02010f9e01b81b707ce2a9421bcaa114da0ffe121835e87cf06dc1a58a7d006e29e453082430c8602921a5c351007106de01b8039147e292c52681b714820f041f5838503ee07d448841b7947e06dc01c83bf148d06de01c80370436292c52680a5036e15cc287834b1392086c21e802b05b2140c27a8491086e07321f1ca9d034a247a1adc3ab061108e64ee823912450b261e08a6284732dd44be416187122dc417f866f06da104c20a83e7093e1b1a035c4fd07fe14fa01bc03714ba01ac52b8a3b02c200e452f82391226002c52d8565149e090c2a686290b0e104452c831106260e041d3836d0c161184125c43b081d08e652d8a57034a293a035c03702c200e40358a5301c70054081842506260ca41c0831b06da10ac230843280d70c3c0b0403782c200dc5258a6d00d608e454c406b94da2a8412182a70afa248201bc2c902c20d6c24d806b006e10fc1f18a67152e090c13e823e806f0054126824f14ce29ac48a819f0db2092c12280e3065200da035c117049e299c0358a62893712fc21e848b16f900de259803686b70c3c01c849b02060ca41ad85ad1231126e0ce8015020610941948023093605ca164ca4d0592291451e824f1492134c1d042c9807205842128015061214541c086911481099e54a85a512ed05861648a7b14a200e451f816114e2294453d826714f9145e30a856882c3058453a819f087a0c9419486d914f10586530824f022e058448b4509833a1c02164c03905922a945258509150e297412ec3c103fe073c12e836e8a1329742848a9914da2e141218aa08a1329745508a6d04860a9c0b0892089bb174c4eb4161887a058226bc15b0b7206a4077802288b3090426e443f87c62a6a204c38b08890b2601c82c914be0d4452984290782272c2e1838512e22dd448942c980720d4416443e99482291c4e4838916ea080448842c985922daa1a8cb7d087a0ee4192836f0652118418084110b150b261278a6314de099e0ff83c107d505be0b7823e848f066432a4233939a24545ba8972831f06743784117833a062a052c193032a07dc12683eb028e0ee41a8408986c2161c1c086ea80b30914019865500b208cc13381c280b3091400385e301c610fc01b4039811200e4004818f08b100e601c805914aa022400b83e9014a0ae421284bf020610241f940598072022400b891b1522299454781171516034425f8a9305920e0454784d700b2091c0e8857306c213e428b8a8c80732a4448d8a73007214241f48a7f06622a2c547808900261636002855f83321b62284c089052f004c15c403992362a445328a55049e00e42c68a8a807329cc48d83e914fe0cc414b808914aa0fa45328a91014a102401c82c983321bc201cc039048e15cc164440989a213245e540898112290c5328a8f04862a4c1afc643056e064a164c35f09f1092e07a85e3084a1742044ca4314ca29542048a8f048602940b9819900af001c2ab80f5048a178c16480310496095404480d305da015c09944099236299454780ab84860a9a052c64708562a4454780a50abe2a2a052c0a5015629cc00b82b908b102ae052845908560fa453f8641015618ec54540a5814a2a2c22c842b07d229fc2048a730c66246c005842501ed102631a80a5948618bc22c842b07d229fc20481b9014a142418d4409948618bc48d80df0c7a29cc20485d1802a1742317c4590c5e2a3c31b8a648c8f116412686470c9206c40ca46498c8e116421583e914fe246c324863315151926126820c8c8f290c22c8a8f049a299412181950c8706640b94641923618f621583e90c3a29fa31aca8b07d229fc215863a8afb109403c445994aa29945b5824f15210fa631a8a8b08b229cc31e843d064a0fa41948a65151e1904521857d03321b645484641834a246a08bc1170c570ca408144598c6a0bec315863d087a0c94200829b09a2132422c8bca8c7b18ac31a8a55087a2a2c54783250652)) (q (ReplayFast.packedGroup 6 0x93425e8a5104fe032a0adc29702b505ee0bd8001087a0da4187821b16fa0f3423580370312078658d80c5163106261b48001087a2df41e6846b07c505ee052836902b6000421e832704220f34248859c82b710f40008327064a0a6c1eb84d105e211742b08bca814b00041a48019014a00242008bdd0dc60baa052c17b069200045ba8b1b15be2c64558899902b602920bdc43d064e00041dc836906de11842c580cd07c505ae56a8ad1156a1754494410b83b20262079c33d051103862ae8545047d032e2c981e0818f07ac0bd851c80cb0c14296404d83ba169a000c04d0002038403280c7019627544ed89dd139627342c9824f07422762065c00100ca02f44f8823d141d031e026843d0436106c1778473019601a2032c04d01c20a7c21e806504b10006026829f00010166190846d01e500ae01583eb168a2f345a4402b968e2f345a5400180b200ac0268259087a03840858a4f040a2e0c0c48b89049a06640e8822101d205f400080c682170134070810b07e21734552410b8b9a297a070c471008a05aa02cc02b017a01641028483009a02f40158059040a09642bd89a71742042c00980e1128a028c041405989ee2bb2015c04d04b210f40fc83df08362df4015840109860162032c3df08362df4015840100b30ae41b383d300b1015e28f851b03ce0192026c27b009a28b413d804d140e0964517827d00ae27dc127818b03321c7c0e64057809a09ec5178259052e28a402b8a2a84f7013420283af03fa10bc1a3804d04b20ebc14b827a885f096414b804d04f62cc2202c3af04b20a5c026827b15c50c7e05e803885a32b8c2e68b0884b3096414f82d104b10a7e14f831f03f30c9c1ef81f8877f02f4571425984b20f7c000843d077d0f7e000843d083600ac5be83d302d611c402c8472877f106c5be83bf07be162c25b80c8877f1034193841b0b3d0e4e05e8a4c86ef10ac207405b80b613e212cc259087a106c5be800307a60ddc2c58423088d096612c804d0726013412c827b877e013413d43bf961206545b3439395c62cc45038205068f2cbc35a83ea84f70d142254259809a096413d8ab5067f279c2e68ad684f70134133843d064a0c9c20d83290b3e103c2088301142617345a14267869a267212ccbc7006e013412c80bd09ee2cc207fc27b039d0386200843d04ce03842f1404d86d20b4407f804d030a0da41a88a03017a10c44e743058a6a04720d2c535080903fe1b4804d087a106c5be83df096e2e6c1268b8281c303fc25c40cb8846162a054c3810521013602680cb06d22df405480e1087a126c22740a986d22df40158305087d016622e815880af0adc0cb8193049a066419f404d809a016402b835113e5016600b843d00562df4054843280af0d44259404d809a032c02c89f113fe277c21e89fd034a015c47e4059809a032c02c834715d60d24574892d0aca0e4c31584f2868f0da405e8347006d0166217804d01960d445548af715ea10f40d28058871b17dc1c680b1010219fa1d7cb7d087a106c1ef84b705a2113a00ec41100390d1e182802a85d72b7c1a4892c80b324bc57a805780b2015c194855e81970da42318297019600ac1a38adf017a10c452840cb877e0da42318297019600ac5be83b908620d1c52884c115f1032e1b48463052e0bec21e841b00562df421883df05d6167c25b858b01ca004c065818109ea134c12d83af0239134e57380bd14b112ce57c850f15ed12561c5829088c71394026444f88361722221c39d02390abe1ce82ae84e309c42aa416b82d62df21bdc39706f50fbe11783ee886f0e7429043e787361672168c43d064a0c1424d42a1817a2bb2062c4650502150a026c36907ce10dc1f182d106d210f41928327060a0ee420d82eb0b3e0f7c2c58151173603940d58253018a0ebc0928275009a0a1c1508521057627ac33789e285a310f4192830505a2110a182c43d060a12fa221c43d064e0da421fc43d08360f7c264815104ce0a6a168c43d064e0ee4192832908360da433b82eb0b3e0f7c2c5815108222e6c07281ab04a603142f7812504ea013414382a10a420b4421f83bf0b86271221fc9b10bee2d2a168c30105a20aec50c42d1825a090c1688b48886f0f9c1b483e306d210c621e841b16fa167c1ef858b02a22e6c0728269018a0954160812487cf0da421e83e7156e278455e8677064e2ac41dc836b071626040d584f7006d0f9e21e836907ce00dc19383b908622cd427b8a08886310f433b84c106a22c6a1f3c43103560f9a218c9f1085f2bb41e2820307d62baa1f3c3e707d30d344b043e7878a080c10f89a707d626921f1c0bd006d0ec64cd8b7512750ea60208066869f16444cd40cd97ba033422f40b7849a02da03fc07f039d0d2e2c889a08593041402a41c3838604ca09bc2e7026e1252133c43d0aad08ce1e181fd021b021c086836e84470f2c102844e838f081431f41b7808a09120dac00b182d06561278b6a81e70d3c0794021866200820b8c04300cd0586021824482bf076431c415b83321d3207bc3330b5903be0eb8b8881bf0f043094037806e00e407780df002a109418480f702630e042db843281bf03bc01b80150d3200e4212810301a20c2417b835307020db423084330876037c1d48069032e0e9c0fb85830395040610381b481df03bc01b8aa5086e) (q (ReplayFast.packedGroup 6 0x1ee29d894501ee2cd200cc05900c6000403d8ab30002025c00c834d0761025e0008b25164e031453180410202038434c845b016e0184230809681c305ec2fd899a80f701641b4807b019a05da04bc13b05d215b203dc06300b20f0403d8945062e038c58d407b96ea00d44d385951635018e02c807b01f60da41f1809700b2018c13e85bb0b2200044db80e10a85018e02080fd00022d5c46588c900ce2d04031812680f701641b483e301f6025c0a9844b03ee07d403d415380020d34093c591137103ee02c836907c6033602c80cd05e50386230815a812f01641b4801d017a00dc2c88001159e16a415b817a80f705342c8809680b301ec0708059000201ec07081e7024e03ea0a2c5a90071049e121817502e6075c0cc819303ee112c10d40fb8b2201ec070800103ce2d942dd89be81c30384021800101f603240938145164a2cf458c8a6d00420a044a184df07da26920a2c001008603ec0a9816108720d340a2854282c3010c0b2828107da05842c88999004223c20b2c591069a25ca0a9cb2716360d340108178824f038409380c907fe02f42c88164828b11840a2899a824f0384021800101f603240938b1714d62cec5918021050225041f684df1345049e07080c9017a0d342c8897a81f7010c07d40e1800200740dd8acd159e07ac2c9827d089615fc0fb861701c101ee0fc82110002079c1128b2f1662164c256857f04ea12142308b2b03b20a0401c804102a6049c2c8807b03de1c8a112c2430296195c2c88342843716444e04211800208440dd821b019214f41f6834a8437000410883b50375084600082110436090c0b98199019214f411f824d090e073a10dc24316dd084600e8acf15922b34102c59304fa161c2bf41f983f22d845698b2d025a2d920fcc00103d607e459d8b3703b202640648a6a83f307e406480bd153907e60968591069a271a0f5c01d1595079e00e8ac683c3076428841c3878217da0ddc01d1565065621b8231170d06262828b1882a712d40a9859682f7053404bc0410a82025c1fc819282f3251426f89a682cb0d344be405b80b613ea0a8c32f0662253a0a0c25304120b3a063c225018d04e6238814481e30e041f084af0d6e103a065c4710ade130c20b83e1098e17841838123026a0eda064c0c90bb5007600e81390196050407882bb04fa05420a0c9ef157a2b741f88aae8197032c00e813902f205041e0803117022adc4f485cd15b105061e0836902f205040d58165006d05060a0859512ba17344c0417995622b142e689e282cb02f42608abc82a309745534139827200741b4815102ca05de29d803682cb0f042e5815b97ba05342de845f05460a1c160839482a31a441c58591130d04e600e80cb15620f041b48ac50c122aa409c84c1006d04e61b780cd88c202de2de845f0546141c143401d819a2ad4066813913ce080c1e5801d016e054403f8aac82a300c45c08ad08273033455a80cd07c616a400e40cd803a04e40db80cc8273058400ec0b702722ad44948ad515ae0cc413e831b0602150c215801c827302dc09c8151019b0334281815b017a0aec4f0415b857627220a8c0450282054455d85cd13d905460a8827d085227820a8c2bb004223ea0a0c92b13de04fe19885188273176c02180c9027202f401089248273008448840cd87262af2064c04308e203341ed83ad081e04e40bb40b781962ac405e8a3f15862b14560827d0b2610a4225857f13c607dc05b80e081470df40a8843b0192103a018c00701ea125c0dc81f504a61384018408581460f2c1018084826f109408940f193be09744f740cb81e2032c0718ab48267002c21280f505ba168c24c830881e3038c065833f002a2f7418f40cb819603c207dc39d0282107c15783f708e617c418583570b3605e40c940f181e200542ed80bb01f62b6c2e689ea81f703ec13e85cd039a108422b40fb95b20d8c4f740f1957203c4210898081e3077400a82bf0bb62782072c5870a19032e07880450086132c0b240bb802a040c068835307ce01a4239843b0865027e1ce84be81270e041b04083827e020a048c2bd078a080c25482ba80db0e2c266406387160c0c1b6836b08ea127c1448467066a0ce4306402f83ae0afa013c137038609c40994001887a00042448063005e009c01c4063887a00042b08327064a106c1eb845d08d601a2013c0fd093601b4013802f02b6018a036c027005e01b405e8ab50a1224f2036c001005e02f45718059956a16441334027805e000421e80270126016401c8027005e0164031c3bf017a08f45984059887a00041ea806d00b20b52017c351005e06141b4809100c6126c01781850122018c04f8a61163611942d9409f805e061404880cb00c7000421e814d00822f742b084bd04d2095416f82c70582027c04b806307a202ea065c369093600bc05e819514f502962a58254812300041a4843d005e0614049809103c22982048c001087a00bc0c2809303760242049c14d00822f742b084bd01f6009412a82c7012d02461b483e2805f0d440524027887a0c941938001005e000c5f9802703260254072402f887a0c9419380010122024c072802f032502961b4800102f6029400b8bdd093502960bd80a506d2000421e815b15f22bdc56f8af501962bc410d841b16fa0b641dc846b09822942065c5930742) (ReplayFast.packedGroup 6 0x3ee37b8a0681ef0c7c58e40f18dee2812070c1210252033c061828b01cd032e13e86f4818f137c26d40a381462d4a054c01507360e5c305825e8147050c0cc8089830205fc12081d1011100a6000802880db122c25f406582aa0502031c00d0681016600c8006806b05b4003402f805e000400e89e480670e9c2ce4031884e1664034402f8002001c00e8aab159e00040fe844b1565001e0518007003900a631280a8800f001c0148a0f014601640178a070a7600c401b402f941e00bc4e68031894e0fa2017c28107da032a014c0590146001c014803507c6129c0178063048a0f04018803280c70f8c25384570c2100be1a689668053001c02c84df036e02f41a6895a800f018c05180590052001c01781b7094e0c5414680c7094e2e045948595133d00be003805901460c54031802f051a00dc03281b9092e07d4163820f04562e5427d4065862a0a345c08b2909822cd2017c063000e00a402c80a309be031c17a802f133d018e0038029014600d402c806300ca2c42031c4df005e2662019c11308460c64194803309d208dc08e400780c6001c0518059005202f401b84a707860dac1b784c5070211842158245081e0c6408e8329097600ca031c0a3000e02f401b8059094e00a401a806300da031e24b81f5058e1684107822b018d01b625382f5005e26ea031c02f1355001e02c80bd09be001c60b82bf0b9a075c4be4029806a01640518029091a2c540318b2b078601b44d084a702b600da031c4df0a8e0afa014c0a3006a016403180e1005202f401b84a707962e041a68031138500a607080bd006e129c10582a503de00a41a182be80530c541ee81df071e111438680310051038607080bd006e129c01789ac81c3146419482470bad018e02c84df017a001c60b80f0806b03840318059001600d407b862501460c540548a07051a13fc1b540f781c2018c50580a300b2002c18a80f7140e0a342fb8961094e273429d8a0e81ef305c4e681d9024d032e26f896080f72f1c4b0406381c2032c02c800b01ee018c051860f0c0201ea07bc0e100b2002c05180f70c02123459540f780b206d4065c0f701c2032c05140f780b2002c5ff813281e315ac15f40e180b2038409b83ce81c3016405e83cf006e00fc09940a98a4e17cc1ce819506ba124c2c7844305ce0fba031c0450af101660318369014602a402c88ff062a0a3407083851405038603180a901460da4065c315051a03ea031c0a900b2281c03180a30152016447f830701ee280a02cc0a301960f0c02c80e1015203c41c2806587860dac1b784c507021184215818900ca103a078c94308522512065c05901c2028c05480cb027e028c58d84291631032e03180a3062a24e449e839908e215bc07884c280b3038405180a901960f0c02c8939054a24fa065c0e10152018c05180cb07960162065c315127a01140654059870a016207dc62b06310386051862b0a3102ce0d588ec815302cc05480630146038407d824302ea05cc0e881d903320f0433d82f30d220c64215846107020ca420784110a9e15442b184ed0b0a13f42908a3081f706ac4b585bb14710386515824306be28ba059c0a301f6018c070824307860dac1b784c507021184215817502e614e420781d103ae07640cc8329082202cc2a785510ac613b42c284fd0a42270a070c0a300c603ec1e1811106d60e04070827d039a07440598101070a0432088c603014503ee051806301520444121813b027e1734246814b16862d8c07d89c0827706ac0a588f2822306ac01789be8153018c05180a9022206ac09d80f7121e16ec476413b943a16ec4b141118356044407b85cd005e23da088c5cd005e26c2086c8f50b762562080cb4d0b7626ba07bc331038902a6183806381ee018c4e68037181600bc4b9406381ee028c18a810d00c6281c05486c9051a0c62054c425061202a45074063821a03dc051811100c604ec1e18385020104ee45188a5165a2c441988b31070a0c0414083c9077a1054209834d0ad20c8c17f406380c624f2088c10d01ee028c0888153078604ec0adc4c11671054e595813b802a1094001835b008d044609d83c306de04442b4413b82162cc2086c0f7021a302c4b081d7024f0264507410d814603dc0868127057604fc1d14127981600bc478410d81ee043424680bb01ee028c2658b330842151c30c410d821a075c0ec88f107ea24fa086c099128904060628b1a81f710941ad40f7814603dc05e88f9006e277409685bb13ae256c1fa803f0042273a07bc3e3017a03dc121814b181615d415d40f798162a8c2dd897a81c32d341c28958819b255c1988b46818b0f0c26040a3814600045678ab304fa0aec4f240a38002028c0628c0b163a28145938299098206ac53140c5814600044cd81d7057e2812051c0010146289c05e89d1035616ec4b240a38002028c05e8037018a03340d585bb0a1e26da066c1ab005e26e2062cb55035616ec4d940a39816028a05bc39f0985028e05e8001016e03144ba804508e204b41d680a31369031600085bb016f26e40b48b5c812f11741b2407b805e2672031c203078a043202cc48d1629006602c80630002006403d8b27164a2c7c04b893b000203142d48a62812f000455981a90e9a0d3a03dc01900b20da403180cd006e01ec5ba81330a762cd458d8409134d)))) (q (q (ReplayFast.packedGroup 6 0x1c60068045000227d4238856f083e0ee44f98385048a23f2036c46100da01d2006c00113ea27dc00680e313e500360b389cb13ee00044fa800d12be0e2c144844506060ca419889f9082223f41228655037e044a006c00113ea059c4e589f7007a129c47e82cd066218744fd82ff060210ac006813507021044207807700e2100c20e40e18b22001a06ec0bd141d01de006807681af10d407c8158815f02bc0bf40ab84a202aa068c1ad0db9033e13284ce818f2bb405e8a5e815f13ac17186208157094c171402980160e7404680288137010404d40a98106093c13e816f0255029e31486530db10296122893681470914499409d83be169a043c0e315bd020e000803b810e020c01d80ef1336142426f893a810f00ec58e80870076266c04e8a05174210e401e8090813b00ec04185090761021e01d8083164e00cc0eb8099006e020c0eb803b0e9a18e40ce8a050b5224ea041c03b00662aca037c3d9083100ee04e80830076302c03780ef12c209b4111899e80df010c122802101de23c201dc09d0106021c00680a3166201bc503803b048a029449e406f842e00e401e806e814700cc05380370466028c12e8a0e814f02740418087001a029401e806f0146129c47f40a3813a020c2c88087810e2cc44ce81d70c721a0c04c8a07028a24f2043c087014609744d3408783fa18e41e18b990a72189c5d08b830286087c0ea81d3010e11dc250832d06560acc12b882b10521772041c033003901be09a800d03fa18e45d081d104ea01bc25580a1010502960ce833108b20a9a051c1d70e9a170c1c5805300aa2f841f6868302ea066c1dd80af020a11ec14a80a7025d02760198185013a00bc00a8a030ab2028c0af8b150c72073c0eb83a30272266204ec0a30086091400a8033013a142449c40a3802a2c44587825d1635027600e8abe80e700fc1cf8163005a01ca04bc6cb09ba273a045c0090bb501f62c3855080f30cc423c82fe80eb04d401e84b10bfd01b6009824903ca060a02fc371037e031a019c0130441009e067802d00e900560198591004e00cc00080150c1e017c07880bd0dee274202fc027097e00cc1cf84250bf20ca41c0801500be00e405e80fa80c712fc00a81830bbe2dda019c027084a17e425f83fb00020054019806300da0d9406f84d1024d01b60458027097e061421285f907f600cc031801501a201f41d4806d0922000424c80d501ba01e41c080970146181404e40a388722e8a04bc00101ed022e01983a9002a03440138063084a17e425f83fb00fa00cc194818500da022c248406d80f201b40184063804e00cc21284bf0b520aa416e405f86da11841bb831a8067009c00a8425000217e403184bf07f600cc1b280df01ae114c21984d10b46035408d8249022a04640708079049a11841c0836d030a0d140c64033804e005421284bf0bf20fec031807900660ecc24c86ff0492048406a80dd080e019c0238125050e0b7c0f8817f033200041c0809700be0dac14686f1144a26dc1c68b5880bf2d445aa80a3143d00ce21285f9097e0fec03c803300be00c204bc425004e17e425f83fb00c601e41948121011710ac18d4079884a00541f383070b4602ec06f4063804e10942fc84bf07f6018c03c84250251018e25f80a90876022a013c0270b22039c0138171084a000400a8185012e018c01984bf074a0c441c080a506ca114c219846106da05aa052c171002a0344018807d0149018e073802702e2018c0138171024210ac04b80e7084a000400a810301a20c24194835307020ecc03e849917ba035401b80dd01fe07dc04e831b07720dac563409781ce009c2128001002a02ac0888033097e0e941888097024f2f742d14111804e00545ee802702e2048421580e7084a000400a811106520c42090c103097e0fec09340ab81ce009c0b88015030a040c068835300fa04840198069014b2f74036c425002a02ac0ab843b01d601b4052412182060d4c194801501ce009c0b88001024e10ac5ee8111863610e42fa86f5022103fe07f831b159e119456340ff86da03fc55a40e7804e2dd42d4813281570b942d1813d04de0362013c4250002005401384bf06b60e9418881310156037c1b282f70ba203541d6845305ca045407340ab804e12fc1ce8033074a00c40178131087600040558120826300542128027062212fc1ce835b00f300cc305805f80be11bc125405f808e019a013c05f004e01e4031405f884a005402f83550621017e25f802702621094122805f05b904c621284bf02530ecc24c82dc824f12fc2038432804f01e40138127072e12fa093c30707ce109400a80df05ee035c2d182ed03da00fc1cf86e681bf000404b8102804f01e40c28421004d022e00a84250116040c219835908e5022e1aa8397061901e60178015084a01e405d808b0002037a031c42500020054189831107f60d9426884c901f2114c1d98063179504860908223140e088c093818f145902ae21281310611022e01780010252022c59086011415022e01780ab0116252c0c78b58815700bc51980ab121104a65958b6101562542093c90507e22552090c949038e287a013c0150bb606d407a8026823b02f4253803882230b0c341894a81bf07640af868303fe240c06f890480630054018410d802a04061ce852706120b5c08e81e3045d) (ReplayFast.packedGroup 6 0xdc000827d0c1215a452c809f14a216ec4b884df007e039a012c05903560094000802f008201fc078898c80ff00545a085bb135101060008105010100be17d8059035600940008041005e020443e887f13062b340648bdd0b52093c56384a501e62b3c0c5838b17c20a2419b833b034207ec0d1812b06d6032c24f847503b61772020c0590356009400080f1131a26dc05489b8804b016403f81f7004a01040608203001903c60a5823b07d903061c883b9013616ec1d480f1070a16a407b4041805e010406483910356019c01883b912fe170c554402580fe0424064801d03ee0e441dc8bdd0c461c040ce8187020e0534020831d0856158401280c112a6172c09141078486041a084c1fd005e01c43808243030e041e0ba81c9047d01fe03f80590896026a079c0f3039d033601980cd013503ce05e800104fa01fc04d805901e62a244918aa300260ae454d833303960744552855f02fd03ce13e807f01360164066c0010b0203344a689b91722004c02282b916aa2d5c06a80f31681033606680130572041c60b801301aa2d0a083c0cd00262f7415c810701aa14e450e40d5800212fc21285f907f60d9406f83ad09c60352083c32905722f740838333128e180c48741078a4a2d1a066c00105f62e44009804500820ae40838109065e0332084c2ff063214e41c480270a65041e15c8b5f16ce2d940a8858c81bb000406e4105802a2afa080c001140903fe128825300c103ee2e28a7081332c74146893d0aa62ca2025c0990366016c24e804b0da103e626c857281330264135849d038101b60368a0a81ef06ac47740f18356262a077c9910356295a043c385010d03b6300803081cf294c0108912818f26245738ae10bb224b204cc1af013102961c28a5081370294018800115fe026c0718af8814b029457c82a1060e297a052c0c701ce011401080a481d300fc01040e780022bfa039c01100e502861f8808280ff01fc041409b813616544cb409b862a0da42c8800d07860dac57f820300620f0c1c48b0b0702072c0e8844d0a3d02060008aaa80a70ee402981cb014202040fb809b0019026613584f8811312fc1c08aed002e02245ee8291149d02260008ae1002e022203ac1cb0132057403a40dd81062b82065c303157e2cfc0b48b0e816f004c5ee40898c02003203cc079011102ce2c8800c815f137c018408994b62ba4044800d008200040648afd006202bc0338af4815f0f042ca8385132a2dd449a40898b9a2c3203cc0bd15d101460ec857680632c245718051131e01e42dd8aac805b01e4016803115dd00b605c802d160500c6582816d00022bec0188079023a2b8a03cc00115f62b8c0578aef00f2002404440af802e2b8c044c0bd00722f74168800c80fb0afc0064079931e01e40188b0480f32c242dd8ae2806324c41988aad1612004c18d8301006210ac2088b0315c6103c155861b00f100c60168aef0a0200c417f84d500a30efc0d58038806300b4577800115f60cc41978931160200c403e8241091e2ab40a48ae2806300b4577858700022bec208803106620bf4498836103a20dc40f08aac80632b8c0008afb063610ac2d5840e805b2c24280800115f60efc01c8b07015e005c582808903322f7421284bf06220e0419483fb005a0d8418d86d903a210ac580852308d6014401840af955a2c240968ae280eb0ad410a864c809713642b981c0804f01c4003804b00f601d4483890f015e0c5448685930aca0e842ad824d085603ac0748027015a09cc10c890104c61ef203ac07b015e001c03a80170202009c215863301c628a2013c007004e005c0808003008e02cc1298096816703ac0a7809680eb02bc03d800700ea0c6c215809704a603ac07482cb01da047c0c8404b801206c41b9804b03e502be000807b144a001c5108565140a17a42b88007012e094c51385290b2610ac075814f051e0b144e8827f0f41025e00985e905c602ba03dc297000d01b603d80b300da00cc00680011422240c1c485d316e209841b683290822288423081c1081e09ac335407b80da000450288ff059a280a036c06d016e005c04b80cb038601ea04bc0b700da01dc1b489cd012e01c2065c0b7016601b603680b7800e0054006406d80e200045028a270a2609f405e89650a9201b44e840b380e202cc04b80b7145e243c1668a1d002e070c5e3896c816f02cc04b80b70b02032c4b388ed059a258a05bc0b3012e032c05b80e312cd02de00b8bc6812f01dc28080010072277404b827d039a041c13c836a816701dc05b80b3060e032c210895a816701dc06e80b311f2032c010803f12b502ce0228021019602ca06ec0cb1816258a05bc9dd121e15bc18383b9070a287203bc00100ee001c05b800c80ef01dc03840b7817a00ea044c017011101de06e80130066003405e80770572282203bc5870a6e142c286810714060cbc14084830afe14ac18c407586620ccc50a407180ea01c400b807713b202dc60b8a2a816f01d400080e3144501de05e8a0c804f096c0258109075607a4013835a80eb01d40008a2280eb2864038803313fa100451b885310a2242c19883850c3a0c0417f84a307ca10b423e856680e3001c4fe802f147202a451b400d93e2003400089f51402043c03889fb00ea0ee4065895f09be02dc47e838513e501d6006856f021d)) (q (ReplayFast.packedGroup 6 0x1458d40138012000c00980051629004e00580590d7e00240028b1313321bd4026861501922c42005c00900be001456f8013000a002c0b6805f002e01842ed80308027002c02f8009001a0f2c10180030a620c6415f83290026040c579401387fa077429b803115e2179c4c8400b800a017c00580310012000c00980e315e5004e02f800b00620024008801d15ca187c04e805680170024001800b00be004400e80430136004c0288ae50c32028c29b80e48027002402f8011013600740248b750032076408580128033000c2108af2802703bc30c80f71225004600e800d0406000c15f84e700a22bcc008842101d9002e02f807880130014009808315ca0164004801300161afc504857b0e622ca2004c009002600144cf401380320024009800501062622009c0590032002c004800506c616bc4b0801313390066005801b003a16bc070801f003200c200fc19f06fd006e00586bf001e2f1c2bd85af00720d8c03b4019807e006a005c003003200240058003000a268435f82f51415002e001805900be002a00cc0051665002600c80590032001400a800900062ccc534801f008a1004010893e803f16bc595401980be001400a800315cd00560ee838f00320d8400481cd0b7e144420a858900aa02c409782b5002a173a00cc38f03ba01542df80090bca0a741c782ff065a120403740158bd60014141400980120e3c0ee82c90399002e0028ae68013002400180051671002624a82810dea0a0407e805d00920bec0018001000a020c5958ae700b2073c0e681f703a21b04599832f088a013c00d8373008608640c980b50c89000e001806700b2001400180010012100449d40098012009c002800300020054593800b161e006458e84c30702098403d8b1e8033143c59240158006000421c80090576009a001c0050005002604b8253016e00940aa80ea8007005400580010076000c04d8aa715be2bac00480310032007c045892c80130054000803b0006026c0058adf154e00d40068009125a0cc4144802e801300240144035800200ec001809b08522baa014cb7517ba262424a8a4e800701642008029128a000c02c8035127a0f0434884c10716245447886bf007a024401340358052251402c89430852009c009c0130bb500a6001833105fe0e1409f830107ca0f041e38027082211f418d842b0882103c230801f1662228c4528b2f0a86170414080be803f010c010400380160164001820d049a01640d98b19031215742b1819309f207dc29a852e8007002c58b805900022c4c58c8003033206c400f400380162c4c58b8b1b00b2000458c81890852159414983a1004e10ac1268003097a06440758401043a01741d180ad012a086414284ee8007000c49c401580be05b402c809b0016001456f8015006200a400680350082293a01acadf035626240eb838b00a6170a014c059018a189c0a38a4f071624b42538988802b002c0b68059000a2b7c04d8aeb002a0066214800c802b05b402c804300420914496400b8032005404d804700ca00a40188035001605b40028601001a2dd4318898905c200da032c00500ca006406e8015013e0034301803080cb00640238005002a24b4448888f01362e7c4c481d70e9a07340d3827700e900d60338019808e05b400c8034808f011c032840100b1011e0328059002e0ae40868b910172025c06a845b008d019600a809f00c9019e00280dc80cb00c4002806181122a9a00fc47f0db1000e00480030362007a02fc0050105015e4968b751311010604d828107da00be2c88988804b017422a8064803f05fc10981810156064400f808f019d008e229840e803f081c1048060800b007c012801317ba008c2008005004e17340664005804a008c00f8013000a06b40178183049213ac07f814f0b8e089c07580c3081a0492017cbdd035617b411682ad0452034c06c819701b6102c0924023804a00cc00f801317ba00342e6809a803f009401980bd000200bc00f80130046139402085db00ae0cbc5c084450c76006c1dc8381085600fc1bc846d08d2035c034815901ea086402f817f000a07440958a5e80bf066405a81a509e1015e02e84e5006600045288a7914f60e8c2f484010aca15c410c891706661e0a020c013097e10841f38425072e168c07a80de80470094009801f004612fc21083e7084a019c2d185f906ea1174219843b0469008e0128013017a008c0198a51057229d2011c025003e2e44021802f006602f40118a5713aa100409f891c80472e44021857b002600cc15c805f12e200340428912803f02f401c8025002600bc01980bd003e297c13e80790046295c0e681d1030605fc12081990082294419786d914b901060538a5c8047038c01981cd03a20dc448983c10149007e0128013057202f400f8a9b04fa112c0e681f703a2064c0c1824905a613aa00fc0bd004a00bc009801f080202f401785ad0666038c48b401f8c7616d42228b81065e10ac251800507020e0c1c383010802066420884f309e2103c00f85350046015c48f402f804a00cc05e800114a6004c15c8a81150e2a2421c8a85089607340fb81d103260dcc0c181990482029c07d86d8804b02f40008025005e010402c8a528083000421c8b6c805f007402c8025017a00bc04d8aa5049e028408b80f1047100be01280bd00b2) (q (ReplayFast.packedGroup 4 0x5c01883890b6200341008b751259005e004800500be004c0018ae7002a262401f8017004224b200bc4df1311003e003800f037a004c00480050066000c573816d04aa0b6c00b80191312005456f8061017600b200cc007037e00cc0b680050d7e003400c806100e600b200cc03300120014496813f15bd005e019800303a21b8435f807c801f004c007817f03a2060413282130066000c12a82df057e02cc0f8400f80120014019800315ce003c00b8989002a2b7a009c007052e0162004c00900ce001c005c20d00b100260338007000601640d9804b01a205f4132805b001203e429f400980d6016a003c0030012000400380051641001e004806700020024003800b000a2c7a005c0050a6e00045918059164e161c072862d0a15001e004800300020014005801300922c8458f80191566001c30f83b080331afc0808203000600045908b2705f22c92009c0050012000c0008b21161e266c58f81dd071e1cda005c00501ba0026001800900260064002800b0026001c2008001003602645c88425000217e4303837b06ea008c1b2401b802e000c300806c803300645018071142e28741028a1a8033080c1e5802a8027002c0098b9f0006000402c80171722176c5ee8401097e018c2128249089217f42fc840f08a20fca009c0090026) (ReplayFast.packedGroup 3 0x2f800f000e002400280030002125c573809b001a00741b881d1001500360048007000a017c0078001092e026c0018ae703b2002e0058adf002a26245ba800d0b6202ba005c08d012601e2000c05f001200140058001002600c41e080868017017c0078007000a002c496400180be002400280030002004400980e9018d004602f800f000e0014008800b15bd004605d8006801f001404180170012003c009800515be004400c8171006100660048005002600644c48079001e00740018ae703b20ac404d40198012005c0098005001e2b7c5cf8010802f002400980050006017c57380151312))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21673 : (runProg 6 (evenMask 217) (s21673,get4 s21673 0) p21673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h67 h74 h75 h85 h89 h105 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u57 := (R u121 Z2893 121)
  have u122 := (R u121 (R u113 (R u105 Z2927 105) 113) 121)
  have u123 := (R u121 (R u113 (R u105 Z2933 105) 113) 121)
  have u125 := (R u121 (R u113 (R u105 Z2936 105) 113) 121)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s21673 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u55 (R u21 Z1163 21) 55),(R Z7106 u125 125),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,(R u112 Z2074 112),Z3677⟩,⟨⟨Z310,Z6368,Z310,Z310⟩,⟨(R u21 Z1486 21),Z7455,(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u48 Z2361 48),Z5160⟩,⟨⟨Z621,Z6738,Z621,Z621⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z7606,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,Z2734,Z5441⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z6948 u89 89),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,Z1924,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5713⟩⟩,⟨⟨⟨Z161,Z6032,Z161,Z161⟩,⟨(R u32 Z1219 32),Z7139,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u105 Z2167 105),Z3829⟩,⟨⟨Z353,(R Z6448 u125 125),Z353,Z353⟩,⟨(R u96 Z1547 96),(R (R Z7486 u122 122) u123 123),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2405 48),Z5272⟩,⟨⟨(R Z665 u73 73),(R Z6791 u123 123),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7700 u89 89),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R (R Z2785 u114 114) u117 117),Z5507⟩,⟨⟨Z995,(R Z6987 u89 89),Z995,Z995⟩,Z1958,(R u48 (R u32 Z3284 32) 48),Z5751⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6116,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1307,Z7402,Z1307,Z1307⟩,(R u48 Z2243 48),Z4818⟩,⟨⟨(R u74 Z496 74),Z6572,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u96 Z1599 96),(R Z7528 u122 122),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2462 48),Z5335⟩,⟨⟨Z738,(R (R Z6836 u89 89) u122 122),Z738,Z738⟩,⟨Z1844,(R Z7740 u125 125),Z1844,Z1844⟩,(R Z2891 u119 119),Z5558⟩,⟨⟨Z1036,(R Z7015 u125 125),Z1036,Z1036⟩,(R u55 Z1989 55),Z3405,Z5792⟩⟩,⟨⟨⟨Z283,Z6310,Z283,Z283⟩,⟨(R u32 Z1431 32),(R Z7434 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2295,Z5001⟩,⟨⟨(R u75 Z557 75),(R Z6680 u122 122),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1646 96),(R Z7579 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2485 112),Z5394⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6890 u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1867,(R Z7809 u122 122),Z1867,Z1867⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5616⟩,⟨⟨Z1121,(R Z7084 u89 89),Z1121,Z1121⟩,(R Z2028 u119 119),Z3515,Z5849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z5942 u122 122),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1191,(R Z7122 u89 89),Z1191,Z1191⟩,(R u121 (R u105 Z2112 105) 121),Z3715⟩,⟨⟨Z328,(R Z6396 u123 123),Z328,Z328⟩,⟨(R (R Z1515 u89 89) u125 125),(R Z7460 u125 125),(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,(R u112 Z2375 112),Z5185⟩,⟨⟨Z628,Z6743,Z628,Z628⟩,⟨Z1753,(R Z7611 u125 125),Z1753,Z1753⟩,Z2754,Z5463⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z6960 u89 89),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,Z1930,Z3176,Z5720⟩⟩,⟨⟨⟨Z183,(R Z6057 u89 89),Z183,Z183⟩,⟨(R u96 Z1235 96),Z7146,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u74 Z2180 74),Z3860⟩,⟨⟨Z359,(R Z6512 u89 89),Z359,Z359⟩,⟨(R u96 Z1557 96),Z7491,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2410 48),Z5293⟩,⟨⟨(R Z670 u73 73),Z6798,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1818,(R Z7706 u89 89),Z1818,Z1818⟩,(R u55 Z2797 55),Z5529⟩,⟨⟨Z1005,Z6992,Z1005,Z1005⟩,Z1968,(R u112 (R u96 Z3310 96) 112),Z5759⟩⟩,⟨⟨⟨Z247,Z6136,Z247,Z247⟩,⟨(R u74 Z1350 74),(R Z7408 u122 122),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u48 Z2255 48),Z4857⟩,⟨⟨(R u74 Z500 74),(R Z6597 u125 125),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u96 Z1604 96),Z7534,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2473 112),Z5339⟩,⟨⟨(R Z747 u11 11),Z6848,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1848,(R Z7761 u123 123),Z1848,Z1848⟩,Z2965,Z5565⟩,⟨⟨(R u21 Z1044 21),Z7068,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1995,Z3436,Z5812⟩⟩,⟨⟨⟨Z289,Z6320,Z289,Z289⟩,⟨(R u96 Z1445 96),(R Z7439 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u105 Z2326 105),Z5035⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R (R Z6708 u122 122) u125 125),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1650 96),(R (R Z7585 u89 89) u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2646,Z5413⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6896,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1871,Z3067,Z5651⟩,⟨⟨Z1140,Z7089,Z1140,Z1140⟩,(R u48 Z2038 48),Z3566,Z5859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5992,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1199 u119 119),Z7128,(R Z1199 u119 119),(R Z1199 u119 119)⟩,Z2136,Z3759⟩,⟨⟨Z341,(R Z6407 u89 89),Z341,Z341⟩,⟨(R u32 Z1522 32),(R Z7466 u123 123),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2385 112),Z5192⟩,⟨⟨(R u9 Z637 9),Z6779,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z7689 u89 89),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z5477⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6965,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,Z1946,(R Z3208 u125 125),Z5743⟩⟩,⟨⟨⟨(R Z188 u67 67),Z6068,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1242 96),Z7158,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R (R Z2211 u11 11) u41 41),Z3875⟩,⟨⟨Z379,(R (R Z6532 u89 89) u125 125),Z379,Z379⟩,⟨(R u96 Z1561 96),(R Z7512 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2433 112),Z5305⟩,⟨⟨Z695,Z6810,Z695,Z695⟩,⟨Z1822,(R (R Z7711 u89 89) u125 125),Z1822,Z1822⟩,(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),Z5538⟩,⟨⟨Z1018,(R Z7000 u125 125),Z1018,Z1018⟩,Z1973,Z3337,Z5767⟩⟩,⟨⟨⟨Z267,(R Z6157 u122 122),Z267,Z267⟩,⟨(R u75 Z1394 75),Z7413,(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u112 Z2269 112),Z4882⟩,⟨⟨(R u74 Z505 74),Z6612,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1628 32),Z7540,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2477 112),Z5372⟩,⟨⟨(R u75 Z763 75),Z6858,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1854,Z7771,Z1854,Z1854⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5581⟩,⟨⟨Z1095,Z7073,Z1095,Z1095⟩,Z2010,Z3452,Z5816⟩⟩,⟨⟨⟨Z295,(R Z6340 u122 122),Z295,Z295⟩,⟨(R u96 Z1456 96),Z7444,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u105 Z2339 105),Z5058⟩,⟨⟨(R Z590 u11 11),(R Z6720 u89 89),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1654 96),Z7591,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z5417⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z6933,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,Z1899,(R (R Z3100 u122 122) u123 123),Z5679⟩,⟨⟨(R Z1145 u85 85),(R Z7096 u89 89),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u48 Z2050 48),Z3617,Z5865⟩⟩⟩,⟨⟨⟨⟨Z141,Z6012,Z141,Z141⟩,⟨(R u32 Z1212 32),(R Z7134 u122 122),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R (R Z2159 u10 10) u41 41),Z3764⟩,⟨⟨(R Z348 u67 67),Z6428,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1533 32),(R Z7477 u123 123),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2389 112),Z5257⟩,⟨⟨Z653,Z6784,Z653,Z653⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R Z7695 u89 89) u123 123),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,Z2780,Z5484⟩,⟨⟨Z989,(R Z6982 u89 89),Z989,Z989⟩,Z1953,(R (R Z3260 u123 123) u125 125),Z5747⟩⟩,⟨⟨⟨Z193,(R Z6096 u123 123),Z193,Z193⟩,⟨(R u9 Z1257 9),(R (R Z7171 u122 122) u125 125),(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R u105 Z2226 105),Z3881⟩,⟨⟨Z404,Z6552,Z404,Z404⟩,⟨(R u32 Z1576 32),(R Z7517 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2437 112),Z5312⟩,⟨⟨(R u74 Z704 74),(R Z6829 u89 89),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1832,(R (R Z7726 u89 89) u125 125),Z1832,Z1832⟩,(R u55 Z2847 55),Z5547⟩,⟨⟨Z1025,(R Z7008 u125 125),Z1025,Z1025⟩,Z1977,Z3394,Z5785⟩⟩,⟨⟨⟨Z276,(R Z6168 u125 125),Z276,Z276⟩,⟨(R u32 Z1419 32),Z7418,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2279 112),Z4903⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z6656,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1642 32),(R Z7556 u125 125),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2481 112),Z5381⟩,⟨⟨Z774,(R (R Z6882 u122 122) u125 125),Z774,Z774⟩,⟨Z1859,(R Z7789 u123 123),Z1859,Z1859⟩,Z3018,Z5586⟩,⟨⟨(R u21 Z1102 21),(R Z7079 u122 122),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R Z2024 u119 119),Z3458,Z5836⟩⟩,⟨⟨⟨Z299,(R Z6347 u125 125),Z299,Z299⟩,⟨(R u21 Z1480 21),(R Z7450 u122 122),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u48 Z2351 48),Z5101⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z6733,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1658 96),(R Z7596 u125 125),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z2676 u114 114) u115 115),Z5429⟩,⟨⟨Z921,Z6941,Z921,Z921⟩,(R (R Z1918 u97 97) u117 117),Z3115,Z5706⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),Z7101,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,(R u112 Z2065 112),Z3656,Z5869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z5882,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨(R u55 (R u21 Z1164 21) 55),(R Z7118 u89 89),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,(R u112 Z2076 112),Z3708⟩,⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z6372,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1489,Z7456,Z1489,Z1489⟩,(R u48 Z2362 48),Z5164⟩,⟨⟨Z622,Z6739,Z622,Z622⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z7607,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,Z2748,Z5453⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z6950,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,Z1925,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5714⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z6042,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R u32 Z1221 32),(R Z7142 u122 122),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u105 (R u74 Z2169 74) 105),Z3830⟩,⟨⟨Z354,(R Z6501 u89 89),Z354,Z354⟩,⟨(R u96 Z1548 96),(R (R Z7487 u122 122) u125 125),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2406 48),Z5280⟩,⟨⟨(R Z666 u73 73),(R Z6792 u125 125),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7702 u89 89) u122 122),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R Z2786 u114 114),Z5508⟩,⟨⟨Z997,(R (R Z6989 u89 89) u122 122),Z997,Z997⟩,Z1960,(R u112 (R u96 Z3300 96) 112),Z5752⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6120,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1316,Z7403,Z1316,Z1316⟩,(R u48 Z2248 48),Z4848⟩,⟨⟨(R u74 Z497 74),Z6580,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1600 96),(R Z7529 u123 123),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2465 48),Z5336⟩,⟨⟨Z739,(R (R Z6837 u89 89) u123 123),Z739,Z739⟩,⟨Z1845,(R Z7747 u125 125),Z1845,Z1845⟩,Z2958,Z5562⟩,⟨⟨Z1037,Z7022,Z1037,Z1037⟩,Z1990,Z3432,Z5794⟩⟩,⟨⟨⟨Z284,Z6312,Z284,Z284⟩,⟨(R u32 Z1432 32),(R Z7435 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2303,Z5007⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R Z6684 u123 123),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1647 96),(R Z7580 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2487 112),Z5396⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6891,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1868,(R Z7811 u125 125),Z1868,Z1868⟩,Z3052,Z5624⟩,⟨⟨Z1134,Z7085,Z1134,Z1134⟩,(R Z2029 u119 119),Z3528,Z5850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5956,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1195 u85 85),(R Z7123 u89 89),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u121 (R u105 Z2115 105) 121),Z3716⟩,⟨⟨Z329,(R Z6398 u125 125),Z329,Z329⟩,⟨(R (R Z1516 u85 85) u125 125),Z7462,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,(R u112 Z2376 112),Z5186⟩,⟨⟨(R u9 Z630 9),(R Z6745 u122 122),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z7626 u125 125),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z5464⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z6961,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,Z1931,Z3182,Z5723⟩⟩,⟨⟨⟨Z185,(R Z6059 u89 89),Z185,Z185⟩,⟨(R u96 Z1236 96),(R Z7149 u122 122),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2189,Z3861⟩,⟨⟨Z360,(R Z6516 u89 89),Z360,Z360⟩,⟨(R u96 Z1558 96),Z7492,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2428 112),Z5298⟩,⟨⟨Z671,(R Z6805 u125 125),Z671,Z671⟩,⟨Z1819,(R Z7707 u89 89),Z1819,Z1819⟩,(R u55 Z2807 55),Z5532⟩,⟨⟨Z1015,Z6993,Z1015,Z1015⟩,Z1969,Z3331,Z5760⟩⟩,⟨⟨⟨Z261,Z6140,Z261,Z261⟩,⟨(R (R Z1355 u89 89) u122 122),(R Z7409 u123 123),(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,(R u48 Z2259 48),Z4858⟩,⟨⟨(R u74 Z501 74),(R Z6599 u125 125),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1606 96),(R Z7536 u122 122),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2474 112),Z5362⟩,⟨⟨(R Z749 u11 11),Z6851,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1850,(R Z7762 u125 125),Z1850,Z1850⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5574⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z7069,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,(R u55 Z1996 55),Z3437,Z5813⟩⟩,⟨⟨⟨Z292,Z6328,Z292,Z292⟩,⟨(R u96 Z1446 96),(R (R Z7441 u89 89) u122 122),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u105 Z2328 105),Z5053⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R (R Z6712 u123 123) u125 125),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1651 96),(R (R Z7586 u89 89) u123 123),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2647,Z5414⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6898 u122 122),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z3075,Z5652⟩,⟨⟨(R Z1142 u85 85),Z7090,(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u48 Z2044 48),Z3589,Z5861⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5996,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u32 Z1203 32),Z7129,(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2150,Z3760⟩,⟨⟨Z342,Z6412,Z342,Z342⟩,⟨(R u32 Z1523 32),(R Z7467 u125 125),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2386 112),Z5211⟩,⟨⟨Z646,Z6780,Z646,Z646⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z7691 u89 89),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,Z2774,Z5478⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6966,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z1948,(R u55 Z3222 55),Z5744⟩⟩,⟨⟨⟨(R Z189 u67 67),Z6080,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1244 96),(R Z7164 u122 122),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u105 Z2217 105),Z3876⟩,⟨⟨Z380,Z6536,Z380,Z380⟩,⟨(R u32 Z1573 32),(R Z7513 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2434 112),Z5306⟩,⟨⟨(R Z697 u10 10),Z6813,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1828,(R Z7718 u89 89),Z1828,Z1828⟩,(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),Z5540⟩,⟨⟨Z1019,Z7001,Z1019,Z1019⟩,Z1974,Z3339,Z5773⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),(R Z6159 u122 122),(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u75 Z1403 75),Z7414,(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R u112 Z2273 112),Z4888⟩,⟨⟨(R u74 (R Z506 u73 73) 74),(R Z6620 u122 122),(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1629 32),(R Z7543 u122 122),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2478 112),Z5373⟩,⟨⟨Z764,(R Z6860 u122 122),Z764,Z764⟩,⟨Z1856,(R Z7773 u122 122),Z1856,Z1856⟩,Z3005,Z5582⟩,⟨⟨(R u21 Z1096 21),Z7074,(R u21 Z1096 21),(R u21 Z1096 21)⟩,Z2014,Z3454,Z5832⟩⟩,⟨⟨⟨Z296,(R Z6342 u123 123),Z296,Z296⟩,⟨(R u96 Z1458 96),Z7445,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R Z2345 u125 125),Z5062⟩,⟨⟨(R Z591 u10 10),Z6723,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1655 96),Z7592,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z5422⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z6935 u89 89),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,Z1901,(R (R Z3101 u122 122) u123 123),Z5686⟩,⟨⟨(R Z1146 u85 85),Z7097,(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u112 Z2058 112),Z3618,Z5866⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6020 u122 122),Z158,Z158⟩,⟨(R u32 Z1215 32),(R Z7135 u123 123),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R Z2162 u10 10),Z3826⟩,⟨⟨(R Z349 u67 67),Z6432,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1534 32),(R Z7478 u125 125),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2390 112),Z5263⟩,⟨⟨Z654,Z6785,Z654,Z654⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R Z7696 u89 89) u125 125),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,(R (R Z2781 u114 114) u117 117),Z5486⟩,⟨⟨Z990,(R Z6983 u89 89),Z990,Z990⟩,Z1955,Z3264,Z5748⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6100 u125 125),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u9 Z1260 9),Z7398,(R u9 Z1260 9),(R u9 Z1260 9)⟩,(R u105 (R u75 Z2228 75) 105),Z4767⟩,⟨⟨Z405,(R Z6560 u122 122),Z405,Z405⟩,⟨(R u32 Z1577 32),(R (R Z7520 u89 89) u123 123),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2456 48),Z5323⟩,⟨⟨Z705,(R Z6830 u89 89),Z705,Z705⟩,⟨Z1833,(R (R (R Z7731 u89 89) u122 122) u125 125),Z1833,Z1833⟩,Z2866,Z5548⟩,⟨⟨Z1029,Z7010,Z1029,Z1029⟩,Z1978,Z3395,Z5786⟩⟩,⟨⟨⟨Z277,Z6294,Z277,Z277⟩,⟨(R u32 Z1420 32),(R Z7420 u122 122),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2285 112),Z4916⟩,⟨⟨(R u75 Z544 75),(R Z6664 u122 122),(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1643 96),(R Z7560 u125 125),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2482 112),Z5386⟩,⟨⟨Z777,Z6886,Z777,Z777⟩,⟨Z1860,(R Z7790 u125 125),Z1860,Z1860⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5597⟩,⟨⟨(R u21 Z1103 21),(R Z7080 u123 123),(R u21 Z1103 21),(R u21 Z1103 21)⟩,Z2025,Z3460,Z5837⟩⟩,⟨⟨⟨Z300,(R Z6348 u125 125),Z300,Z300⟩,⟨(R u21 Z1483 21),(R Z7451 u123 123),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u48 Z2352 48),Z5137⟩,⟨⟨(R u75 Z599 75),Z6734,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨Z1712,Z7597,Z1712,Z1712⟩,(R (R Z2677 u114 114) u115 115),Z5430⟩,⟨⟨Z923,(R Z6943 u122 122),Z923,Z923⟩,(R (R Z1920 u97 97) u117 117),Z3121,Z5707⟩,⟨⟨(R u21 Z1159 21),Z7102,(R u21 Z1159 21),(R u21 Z1159 21)⟩,(R u112 Z2067 112),Z3658,Z5870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z5930,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u55 Z1167 55),(R Z7119 u89 89),(R u55 Z1167 55),(R u55 Z1167 55)⟩,Z2079,Z3710⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z6380,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7458 u122 122),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u48 Z2363 48),Z5183⟩,⟨⟨(R u9 Z624 9),Z6740,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1749,(R Z7609 u122 122),Z1749,Z1749⟩,Z2749,Z5455⟩,⟨⟨Z936,Z6951,Z936,Z936⟩,Z1927,Z3158,Z5715⟩⟩,⟨⟨⟨Z178,Z6048,Z178,Z178⟩,⟨(R u96 Z1229 96),(R Z7143 u123 123),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u105 (R u74 Z2171 74) 105),Z3831⟩,⟨⟨Z356,(R Z6503 u89 89),Z356,Z356⟩,⟨(R u96 Z1549 96),(R (R Z7488 u123 123) u125 125),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2407 48),Z5284⟩,⟨⟨(R Z667 u73 73),(R Z6795 u89 89),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7703 u89 89) u123 123),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R u55 Z2795 55),Z5520⟩,⟨⟨Z999,(R (R Z6990 u89 89) u123 123),Z999,Z999⟩,Z1962,(R u112 (R u96 Z3306 96) 112),Z5757⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6130,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1333 u10 10),Z7405,(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u48 Z2253 48),Z4849⟩,⟨⟨(R u74 Z498 74),Z6584,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1601 96),(R Z7530 u125 125),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2471 48),Z5337⟩,⟨⟨Z740,(R (R Z6838 u89 89) u125 125),Z740,Z740⟩,⟨Z1846,(R Z7757 u123 123),Z1846,Z1846⟩,Z2959,Z5563⟩,⟨⟨Z1040,(R Z7030 u125 125),Z1040,Z1040⟩,(R u55 Z1993 55),Z3433,Z5801⟩⟩,⟨⟨⟨Z287,Z6316,Z287,Z287⟩,⟨(R u96 Z1440 96),(R Z7436 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2315,Z5020⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z6688 u125 125),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1648 96),(R Z7582 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2628,Z5410⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6892,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1869,(R (R Z7816 u122 122) u125 125),Z1869,Z1869⟩,Z3054,Z5637⟩,⟨⟨Z1138,Z7086,Z1138,Z1138⟩,(R u48 Z2032 48),Z3533,Z5851⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5960,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1196 u85 85) u119 119),(R (R Z7125 u89 89) u122 122),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,(R u121 (R u105 Z2121 105) 121),Z3733⟩,⟨⟨Z330,(R Z6400 u125 125),Z330,Z330⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z7463,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,(R u112 Z2377 112),Z5189⟩,⟨⟨(R u9 Z631 9),(R Z6746 u123 123),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R Z1760 u97 97),(R (R Z7631 u122 122) u125 125),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R (R (R Z2756 u50 50) u53 53) u182 182),Z5473⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z6962,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,Z1934,Z3184,Z5728⟩⟩,⟨⟨⟨Z186,Z6062,Z186,Z186⟩,⟨(R u96 Z1238 96),(R Z7150 u123 123),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2197,Z3862⟩,⟨⟨Z377,(R (R Z6524 u89 89) u122 122),Z377,Z377⟩,⟨(R u96 Z1559 96),Z7493,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2429 112),Z5303⟩,⟨⟨Z680,(R Z6807 u89 89),Z680,Z680⟩,⟨Z1820,(R (R Z7709 u89 89) u122 122),Z1820,Z1820⟩,(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),Z5534⟩,⟨⟨Z1016,Z6996,Z1016,Z1016⟩,Z1971,Z3333,Z5764⟩⟩,⟨⟨⟨Z262,Z6148,Z262,Z262⟩,⟨Z1360,(R Z7410 u125 125),Z1360,Z1360⟩,(R u48 Z2260 48),Z4867⟩,⟨⟨(R u74 Z503 74),(R Z6600 u125 125),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1608 96),(R Z7537 u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2475 112),Z5368⟩,⟨⟨(R u75 Z761 75),(R Z6855 u125 125),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1852,(R (R Z7767 u122 122) u125 125),Z1852,Z1852⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z5576⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R Z7071 u89 89),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,(R u55 Z1997 55),Z3439,Z5814⟩⟩,⟨⟨⟨Z293,Z6330,Z293,Z293⟩,⟨(R u96 Z1450 96),(R (R Z7442 u89 89) u123 123),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u105 Z2332 105),Z5055⟩,⟨⟨Z565,Z6713,Z565,Z565⟩,⟨(R u96 Z1652 96),(R (R Z7587 u89 89) u125 125),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2648,Z5415⟩,⟨⟨Z883,(R Z6900 u125 125),Z883,Z883⟩,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z3077,Z5662⟩,⟨⟨(R Z1143 u85 85),(R Z7093 u123 123),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u48 Z2045 48),Z3615,Z5862⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z6000,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u32 Z1206 32),Z7131,(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2153,Z3761⟩,⟨⟨Z346,Z6416,Z346,Z346⟩,⟨(R u32 Z1531 32),Z7474,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2387 112),Z5217⟩,⟨⟨Z648,(R Z6782 u89 89),Z648,Z648⟩,⟨Z1765,(R Z7692 u89 89),Z1765,Z1765⟩,Z2775,Z5479⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6968 u122 122),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z1950,(R (R (R Z3258 u119 119) u123 123) u125 125),Z5745⟩⟩,⟨⟨⟨(R Z190 u67 67),Z6084,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1245 96),(R Z7166 u125 125),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u105 (R u75 Z2219 75) 105),Z3878⟩,⟨⟨Z400,Z6540,Z400,Z400⟩,⟨(R u32 Z1574 32),(R Z7514 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2435 112),Z5309⟩,⟨⟨(R u74 Z702 74),(R Z6815 u122 122),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1830,(R (R Z7722 u89 89) u125 125),Z1830,Z1830⟩,Z2840,Z5541⟩,⟨⟨Z1022,Z7004,Z1022,Z1022⟩,Z1975,Z3392,Z5780⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),(R Z6160 u122 122),(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1408 u89 89) u123 123),Z7415,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,(R u112 Z2274 112),Z4900⟩,⟨⟨(R u74 (R Z507 u73 73) 74),(R Z6624 u123 123),(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1634 32),(R Z7544 u123 123),(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R u112 Z2479 112),Z5374⟩,⟨⟨(R u75 Z767 75),(R Z6861 u123 123),(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1857,(R Z7775 u125 125),Z1857,Z1857⟩,Z3006,Z5583⟩,⟨⟨(R u21 Z1100 21),Z7076,(R u21 Z1100 21),(R u21 Z1100 21)⟩,Z2016,Z3455,Z5833⟩⟩,⟨⟨⟨Z297,(R Z6345 u125 125),Z297,Z297⟩,⟨Z1466,Z7447,Z1466,Z1466⟩,(R u48 Z2349 48),Z5068⟩,⟨⟨(R u75 (R u74 Z593 74) 75),(R Z6728 u122 122),(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1656 96),(R Z7594 u122 122),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2673,Z5423⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z6937,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,Z1906,Z3108,Z5692⟩,⟨⟨Z1147,Z7098,Z1147,Z1147⟩,(R u112 Z2061 112),Z3619,Z5867⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z6024 u123 123),Z159,Z159⟩,⟨(R u32 Z1216 32),(R Z7136 u125 125),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u105 Z2164 105),Z3827⟩,⟨⟨(R Z351 u67 67),(R Z6440 u122 122),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1535 32),(R Z7480 u122 122),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2402 48),Z5266⟩,⟨⟨Z658,Z6787,Z658,Z658⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z7697 u89 89),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,(R (R Z2782 u114 114) u117 117),Z5487⟩,⟨⟨Z992,(R Z6984 u89 89),Z992,Z992⟩,Z1956,(R u48 (R u32 Z3280 32) 48),Z5749⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6110,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u9 Z1266 9),(R Z7400 u89 89),(R u9 Z1266 9),(R u9 Z1266 9)⟩,(R u105 (R u75 Z2230 75) 105),Z4779⟩,⟨⟨(R u9 (R u1 Z423 1) 9),(R Z6564 u123 123),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1578 32),(R (R Z7521 u89 89) u125 125),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2457 48),Z5330⟩,⟨⟨Z721,(R Z6831 u89 89),Z721,Z721⟩,⟨Z1834,(R (R (R Z7732 u89 89) u123 123) u125 125),Z1834,Z1834⟩,(R Z2888 u119 119),Z5550⟩,⟨⟨Z1030,Z7011,Z1030,Z1030⟩,Z1984,Z3397,Z5787⟩⟩,⟨⟨⟨Z281,(R Z6306 u89 89),Z281,Z281⟩,⟨(R u32 Z1425 32),(R Z7421 u123 123),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2286 112),Z4932⟩,⟨⟨(R u75 Z545 75),(R Z6668 u123 123),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1644 96),(R (R Z7566 u123 123) u125 125),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2483 112),Z5389⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6887,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1865,(R (R Z7795 u122 122) u125 125),Z1865,Z1865⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5607⟩,⟨⟨(R u21 Z1105 21),(R Z7081 u125 125),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R Z2026 u119 119),Z3462,Z5842⟩⟩,⟨⟨⟨Z308,Z6365,Z308,Z308⟩,⟨(R u21 Z1484 21),(R Z7452 u125 125),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u48 Z2359 48),Z5143⟩,⟨⟨Z618,Z6735,Z618,Z618⟩,⟨Z1723,(R Z7602 u122 122),Z1723,Z1723⟩,(R (R Z2678 u114 114) u115 115),Z5434⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z6945 u125 125),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R (R Z1922 u97 97) u117 117),(R (R (R Z3126 u53 53) u57 57) u189 189),Z5708⟩,⟨⟨(R u21 Z1160 21),(R Z7104 u122 122),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u112 Z2071 112),Z3660,Z5871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5934,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1180,(R Z7120 u89 89),Z1180,Z1180⟩,(R u105 Z2110 105),Z3712⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z6384,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),(R Z7459 u123 123),(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,(R u48 Z2364 48),Z5184⟩,⟨⟨(R u9 Z625 9),Z6742,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1751,(R Z7610 u123 123),Z1751,Z1751⟩,Z2750,Z5462⟩,⟨⟨Z941,(R Z6958 u125 125),Z941,Z941⟩,Z1929,Z3163,Z5716⟩⟩,⟨⟨⟨Z182,Z6052,Z182,Z182⟩,⟨(R u96 Z1232 96),(R Z7144 u125 125),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u74 Z2177 74),Z3859⟩,⟨⟨Z357,(R Z6504 u89 89),Z357,Z357⟩,⟨(R u96 Z1556 96),(R Z7490 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2408 48),Z5287⟩,⟨⟨(R Z669 u73 73),Z6797,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7704 u89 89) u125 125),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R u55 Z2796 55),Z5526⟩,⟨⟨Z1003,(R (R Z6991 u89 89) u125 125),Z1003,Z1003⟩,Z1967,(R u112 (R u96 Z3309 96) 112),Z5758⟩⟩,⟨⟨⟨(R Z244 u85 85),Z6132,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u74 Z1347 74),Z7406,(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u48 Z2254 48),Z4854⟩,⟨⟨(R u74 Z499 74),(R Z6592 u122 122),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u96 Z1603 96),Z7531,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2472 112),Z5338⟩,⟨⟨(R Z746 u11 11),(R Z6847 u125 125),(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1847,(R Z7758 u125 125),Z1847,Z1847⟩,Z2962,Z5564⟩,⟨⟨Z1041,(R (R Z7035 u122 122) u125 125),Z1041,Z1041⟩,(R u55 Z1994 55),Z3434,Z5811⟩⟩,⟨⟨⟨Z288,Z6318,Z288,Z288⟩,⟨(R u96 Z1444 96),(R Z7438 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R Z2318 u41 41),Z5028⟩,⟨⟨(R u75 (R Z561 u73 73) 75),(R (R Z6704 u122 122) u123 123),(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1649 96),(R Z7583 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2645,Z5411⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6893,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1870,(R (R Z7817 u123 123) u125 125),Z1870,Z1870⟩,Z3066,Z5649⟩,⟨⟨Z1139,Z7087,Z1139,Z1139⟩,(R u48 Z2035 48),Z3564,Z5852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5972,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1198 u85 85) u119 119),(R (R Z7127 u89 89) u125 125),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R u105 (R (R Z2131 u73 73) u97 97) 105),Z3758⟩,⟨⟨Z340,(R Z6405 u89 89),Z340,Z340⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),(R Z7465 u122 122),(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,(R u112 Z2378 112),Z5191⟩,⟨⟨Z634,(R Z6747 u125 125),Z634,Z634⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z7688 u89 89),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z5476⟩,⟨⟨Z967,Z6963,Z967,Z967⟩,Z1943,(R (R Z3207 u122 122) u125 125),Z5731⟩⟩,⟨⟨⟨Z187,Z6064,Z187,Z187⟩,⟨(R u96 Z1241 96),(R Z7151 u125 125),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2206,Z3874⟩,⟨⟨Z378,(R (R Z6528 u89 89) u123 123),Z378,Z378⟩,⟨(R u96 Z1560 96),(R Z7500 u125 125),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2432 112),Z5304⟩,⟨⟨(R Z694 u10 10),Z6808,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1821,(R (R Z7710 u89 89) u123 123),Z1821,Z1821⟩,(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),Z5537⟩,⟨⟨Z1017,(R Z6998 u122 122),Z1017,Z1017⟩,Z1972,Z3335,Z5765⟩⟩,⟨⟨⟨Z263,Z6152,Z263,Z263⟩,⟨Z1375,(R Z7412 u89 89),Z1375,Z1375⟩,(R u48 Z2261 48),Z4875⟩,⟨⟨(R u74 Z504 74),Z6608,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1624,(R Z7538 u125 125),Z1624,Z1624⟩,(R u112 Z2476 112),Z5371⟩,⟨⟨(R u75 Z762 75),Z6857,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1853,Z7770,Z1853,Z1853⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5580⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z7072,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,Z2004,Z3451,Z5815⟩⟩,⟨⟨⟨Z294,Z6332,Z294,Z294⟩,⟨(R u96 Z1451 96),(R (R Z7443 u89 89) u125 125),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u105 Z2334 105),Z5056⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z6718,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1653 96),Z7589,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z5416⟩,⟨⟨Z894,Z6932,Z894,Z894⟩,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z3078,Z5671⟩,⟨⟨(R Z1144 u85 85),(R Z7094 u125 125),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u48 Z2047 48),Z3616,Z5864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z6008,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1210 32),Z7132,(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R (R Z2158 u10 10) u41 41),Z3763⟩,⟨⟨(R Z347 u67 67),Z6420,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1532 32),(R Z7476 u122 122),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2388 112),Z5253⟩,⟨⟨Z652,Z6783,Z652,Z652⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R Z7694 u89 89) u122 122),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,Z2776,Z5480⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6970 u125 125),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z1951,(R (R (R Z3259 u119 119) u123 123) u125 125),Z5746⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z6092 u122 122),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1247 96),(R (R Z7170 u122 122) u123 123),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u75 Z2224 75),Z3879⟩,⟨⟨Z403,Z6548,Z403,Z403⟩,⟨(R u32 Z1575 32),(R Z7516 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2436 112),Z5311⟩,⟨⟨(R u74 Z703 74),(R Z6817 u125 125),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1831,(R (R Z7724 u89 89) u122 122),Z1831,Z1831⟩,(R u55 Z2841 55),Z5543⟩,⟨⟨Z1024,(R Z7007 u123 123),Z1024,Z1024⟩,Z1976,Z3393,Z5784⟩⟩,⟨⟨⟨Z275,(R Z6164 u123 123),Z275,Z275⟩,⟨(R u32 Z1418 32),Z7417,(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2275 112),Z4902⟩,⟨⟨(R u74 (R Z509 u73 73) 74),(R Z6628 u125 125),(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1636 32),(R Z7545 u125 125),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2480 112),Z5380⟩,⟨⟨(R u75 Z768 75),(R Z6873 u125 125),(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1858,(R Z7786 u125 125),Z1858,Z1858⟩,Z3009,Z5585⟩,⟨⟨(R u21 Z1101 21),Z7077,(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2021,Z3456,Z5834⟩⟩,⟨⟨⟨Z298,(R Z6346 u125 125),Z298,Z298⟩,⟨(R u21 Z1475 21),Z7448,(R u21 Z1475 21),(R u21 Z1475 21)⟩,(R u48 Z2350 48),Z5072⟩,⟨⟨(R u75 (R u74 Z594 74) 75),(R Z6730 u125 125),(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1657 96),(R Z7595 u123 123),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z2675 u114 114) u115 115),Z5427⟩,⟨⟨Z920,Z6940,Z920,Z920⟩,Z1912,Z3109,Z5704⟩,⟨⟨Z1148,Z7099,Z1148,Z1148⟩,(R u112 Z2064 112),Z3620,Z5868⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z6028 u125 125),Z160,Z160⟩,⟨(R u32 Z1218 32),Z7137,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u105 (R u74 Z2166 74) 105),Z3828⟩,⟨⟨(R Z352 u67 67),(R Z6444 u123 123),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1546 96),(R Z7482 u125 125),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2403 48),Z5267⟩,⟨⟨Z659,Z6788,Z659,Z659⟩,⟨Z1796,(R Z7699 u89 89),Z1796,Z1796⟩,(R (R Z2783 u114 114) u117 117),Z5505⟩,⟨⟨Z993,(R Z6986 u89 89),Z993,Z993⟩,Z1957,(R u48 (R u32 Z3283 32) 48),Z5750⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6112,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1276 u17 17) u57 57) u153 153),Z7401,(R (R (R Z1276 u17 17) u57 57) u153 153),(R (R (R Z1276 u17 17) u57 57) u153 153)⟩,(R u75 Z2233 75),Z4812⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41),(R Z6568 u125 125),(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41),(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41)⟩,⟨(R u32 Z1580 32),Z7522,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2458 48),Z5332⟩,⟨⟨Z724,(R Z6834 u89 89),Z724,Z724⟩,⟨Z1839,(R Z7738 u122 122),Z1839,Z1839⟩,(R Z2890 u119 119),Z5555⟩,⟨⟨Z1031,(R Z7013 u122 122),Z1031,Z1031⟩,Z1988,Z3403,Z5788⟩⟩,⟨⟨⟨Z282,(R Z6308 u89 89),Z282,Z282⟩,⟨(R u32 Z1426 32),(R Z7422 u125 125),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2287 112),Z4971⟩,⟨⟨(R u75 Z548 75),(R Z6672 u125 125),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1645 96),(R Z7578 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2484 112),Z5393⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6888,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1866,(R Z7807 u125 125),Z1866,Z1866⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5608⟩,⟨⟨Z1114,Z7082,Z1114,Z1114⟩,(R Z2027 u119 119),Z3512,Z5846⟩⟩,⟨⟨⟨Z309,Z6367,Z309,Z309⟩,⟨Z1485,Z7453,Z1485,Z1485⟩,(R u48 Z2360 48),Z5147⟩,⟨⟨(R u9 Z619 9),(R Z6737 u89 89),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z7604 u125 125),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,(R Z2680 u114 114),Z5439⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z6946,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R (R Z1923 u97 97) u117 117),(R (R (R Z3127 u53 53) u57 57) u189 189),Z5709⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),(R Z7105 u123 123),(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,(R u112 Z2073 112),Z3672,Z5872⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21673 ok21673)
