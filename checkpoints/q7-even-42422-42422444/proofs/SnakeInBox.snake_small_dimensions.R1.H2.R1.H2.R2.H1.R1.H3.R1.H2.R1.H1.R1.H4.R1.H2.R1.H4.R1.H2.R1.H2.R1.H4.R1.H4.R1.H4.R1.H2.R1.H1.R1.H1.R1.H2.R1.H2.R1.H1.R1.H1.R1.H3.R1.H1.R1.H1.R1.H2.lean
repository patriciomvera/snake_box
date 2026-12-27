import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s20696 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138546787237955) (lf 90117) (lf 90117)) (node (lf 12416639157) (lf 115459526115364) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 135247849373732) (lf 14564384969) (lf 14564384969)) (lf 3187075)) (node (node (lf 82209907429036952849072136) (lf 8855419025868775440412) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1515681) (lf 1157555961956515948) (lf 1515681) (lf 1515681)) (node (lf 1827025) (lf 8781560013969997512772) (lf 1827025) (lf 1827025)) (lf 3424565)) (node (node (lf 122606218043535) (lf 9372026955618059157562) (lf 122606218043535) (lf 122606218043535)) (node (lf 12175256454401242972170) (lf 882783596853706764) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 111225898279995991998988336) (lf 3244397)) (node (node (lf 91277957943850287122137102) (lf 2416189452) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605361361107) (lf 909805195020763150) (lf 133605361361107) (lf 133605361361107)) (lf 9445854497302812229816) (lf 900827138327379996))) (node (node (node (lf 40134926016521) (lf 1135039055815114819) (lf 40134926016521) (lf 40134926016521)) (node (lf 16845889723) (lf 141303082745894) (lf 16845889723) (lf 16845889723)) (node (lf 14832853203) (lf 1098987168514752548) (lf 14832853203) (lf 14832853203)) (lf 3178761)) (node (node (lf 116560313417880) (lf 9298239969427482083368) (lf 116560313417880) (lf 116560313417880)) (node (lf 46734412161093) (lf 945830694041518088) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 8560199086184591867974) (lf 1908841) (lf 1908841)) (lf 3211591)) (node (node (lf 161631296618535) (lf 9150666036628746534988) (lf 161631296618535) (lf 161631296618535)) (node (lf 100344827939109294114897932) (lf 115454224138252) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16577880275) (lf 3277173)) (node (node (lf 7583703081) (lf 141303216979980) (lf 7583703081) (lf 7583703081)) (node (lf 119311307530437) (lf 7748515294555805351950) (lf 119311307530437) (lf 119311307530437)) (lf 1135045111048782010) (lf 963877533915988008))) (node (node (node (lf 614411) (lf 6346391609265000529936) (lf 614411) (lf 614411)) (node (lf 4228341807) (lf 1157559257807093828) (lf 4228341807) (lf 4228341807)) (node (lf 6241820701) (lf 1071984262045827108) (lf 6241820701) (lf 6241820701)) (lf 3375385)) (node (node (lf 84628054252200188107210760) (lf 9150666019036560490540) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1468220762757849154) (lf 945830694041714696) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 68727060930637) (lf 8707809069770579001418) (lf 68727060930637) (lf 68727060930637)) (lf 3457359)) (node (node (lf 89464347826477860678565896) (lf 9150666044325327929434) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 52232104534087) (lf 891820483057057804) (lf 52232104534087) (lf 52232104534087)) (lf 1135043461982863572) (lf 3375485)) (node (node (lf 16241836212) (lf 945844441963970574) (lf 16241836212) (lf 16241836212)) (node (lf 48934106488855) (lf 9002956941965119864846) (lf 48934106488855) (lf 48934106488855)) (lf 9445872513900345000124) (lf 1144008871808360492))) (node (node (node (lf 43433863553039) (lf 7526974227183351070744) (lf 43433863553039) (lf 43433863553039)) (node (lf 17114325167) (lf 1157552661139882058) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 1062958370958917670) (lf 6376054815) (lf 6376054815)) (lf 3326245)) (node (node (lf 119859250970762) (lf 9372080995515052818484) (lf 119859250970762) (lf 119859250970762)) (node (lf 128107132035271) (lf 8781541966586139164680) (lf 128107132035271) (lf 128107132035271)) (lf 69826572574767) (lf 3473761)) (node (node (lf 59926403915789) (lf 88519813136392) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965261) (lf 1044946171204288524) (lf 7583965261) (lf 7583965261)) (lf 1144050661371822262) (lf 900827137522073616)) (node (node (lf 65425170161703) (lf 1157555956185153558) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798002144061571270) (lf 1125982378402283542) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204578824383) (lf 1080971125435793466)))) (node (node (node (node (lf 1597579) (lf 1080980471888609364) (lf 1597579) (lf 1597579)) (node (lf 12416622745) (lf 141303082745892) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 945863679390810148) (lf 14564368537) (lf 14564368537)) (lf 3252619)) (node (node (lf 936836693155233928) (lf 918821190637289502) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 2105505) (lf 1157559260625666158) (lf 2105505) (lf 2105505)) (node (lf 1810641) (lf 8560235113882099269700) (lf 1810641) (lf 1810641)) (lf 3350935)) (node (node (lf 270361) (lf 9298077857433082495048) (lf 270361) (lf 270361)) (node (lf 112163810721930) (lf 1044913185854963724) (lf 112163810721930) (lf 112163810721930)) (lf 132507192107185) (lf 3244399)) (node (node (lf 130854635831471) (lf 107756703195148) (lf 130854635831471) (lf 130854635831471)) (node (lf 1089990970819895490) (lf 1098956382188896270) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 69827377979483) (lf 981891931620196380))) (node (node (node (lf 110512261177481) (lf 1135043453861691459) (lf 110512261177481) (lf 110512261177481)) (node (lf 8389107765) (lf 141303619682342) (lf 8389107765) (lf 8389107765)) (node (lf 16846151899) (lf 1044946171204288548) (lf 16846151899) (lf 16846151899)) (lf 3211535)) (node (node (lf 1252047979033067543) (lf 783720898397323308) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 11953868501719538221060) (lf 7305550239107557474312) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66527500509225) (lf 9076707920249398837318) (lf 66527500509225) (lf 66527500509225)) (lf 3408201)) (node (node (lf 26940786663461) (lf 9372081008709192351820) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886871749) (lf 134148203511820) (lf 130305886871749) (lf 130305886871749)) (lf 1990867) (lf 3252619)) (node (node (lf 11879702673) (lf 725162012908371982) (lf 11879702673) (lf 11879702673)) (node (lf 134704470319301) (lf 7748524301755060109326) (lf 134704470319301) (lf 134704470319301)) (lf 68727732019293) (lf 1080971124227833896))) (node (node (node (lf 42332338626565) (lf 7527046280379342618640) (lf 42332338626565) (lf 42332338626565)) (node (lf 4228309023) (lf 1157536168196784198) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 1126029657402867748) (lf 14832853197) (lf 14832853197)) (lf 3490073)) (node (node (lf 10671595659) (lf 9371765740242601426990) (lf 10671595659) (lf 10671595659)) (node (lf 1646665) (lf 1125974681820889096) (lf 1646665) (lf 1646665)) (node (lf 1639378441600868428) (lf 9224317903835385970762) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3277139)) (node (node (lf 1044936280432255112) (lf 9372063002007264231514) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 61028197556239) (lf 1062957271447273484) (lf 61028197556239) (lf 61028197556239)) (lf 69827109511255) (lf 3506557)) (node (node (lf 64325255864357) (lf 1071945231530573838) (lf 64325255864357) (lf 64325255864357)) (node (lf 47834326425623) (lf 9076842997451894620174) (lf 47834326425623) (lf 47834326425623)) (lf 69827243729007) (lf 954870335063883822))) (node (node (node (lf 783713206245908618) (lf 9372026936926361485336) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 466993) (lf 1157560357721391178) (lf 466993) (lf 466993)) (node (lf 14967070935) (lf 1044950569250865190) (lf 14967070935) (lf 14967070935)) (lf 3260711)) (node (node (lf 10478164998020239958028) (lf 9371909859828724056118) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 128107668906181) (lf 8781559980984648679432) (lf 128107668906181) (lf 128107668906181)) (lf 1648379043718479918) (lf 3162467)) (node (node (lf 129754989985965) (lf 1157532865501102088) (lf 129754989985965) (lf 129754989985965)) (node (lf 14027432137) (lf 1044950569250865164) (lf 14027432137) (lf 14027432137)) (lf 2039929) (lf 963877532305375248)) (node (node (lf 16577405111) (lf 17247289380) (lf 16577405111) (lf 16577405111)) (node (lf 9076798002144061472918) (lf 7453376400973216923670) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445881521099733975230) (lf 963880284506996808)))) (node (node (node (node (lf 4630585349) (lf 1080981571400237142) (lf 4630585349) (lf 4630585349)) (node (lf 1531963) (lf 108856349081633) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1098986069003108388) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 12147990681) (lf 9372080983420424912926) (lf 12147990681) (lf 12147990681)) (node (lf 581699) (lf 1157562559563251828) (lf 581699) (lf 581699)) (node (lf 2105561) (lf 9224317900536851087428) (lf 2105561) (lf 2105561)) (lf 3506497)) (node (node (lf 1319065) (lf 9298239987019668127816) (lf 1319065) (lf 1319065)) (node (lf 59928820162635) (lf 1125977980355592204) (lf 59928820162635) (lf 59928820162635)) (lf 9445818464107209818288) (lf 3375473)) (node (node (lf 130854635823246) (lf 108862456250380) (lf 130854635823246) (lf 130854635823246)) (node (lf 64327403610195) (lf 891790796242862094) (lf 64327403610195) (lf 64327403610195)) (lf 1702429936701104218) (lf 1116979577060089886))) (node (node (node (lf 109962438246537) (lf 5756068777307456864272) (lf 109962438246537) (lf 109962438246537)) (node (lf 12685107381) (lf 909834881834975265) (lf 12685107381) (lf 12685107381)) (node (lf 16846119115) (lf 1107996566926999588) (lf 16846119115) (lf 16846119115)) (lf 3457297)) (node (node (lf 118209782161559) (lf 9371765739143089799212) (lf 118209782161559) (lf 118209782161559)) (node (lf 112163609419970) (lf 8781289765007005958152) (lf 112163609419970) (lf 112163609419970)) (node (lf 1621361843598065704) (lf 8781596043866528170054) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3162443)) (node (node (lf 26940786663433) (lf 1144052852273938510) (lf 26940786663433) (lf 26940786663433)) (node (lf 990906280989769924) (lf 108856349081612) (lf 990906280989769924) (lf 990906280989769924)) (lf 66528305913909) (lf 3408249)) (node (node (lf 16174686381) (lf 141296773939214) (lf 16174686381) (lf 16174686381)) (node (lf 14564368581) (lf 7748542316153569624078) (lf 14564368581) (lf 14564368581)) (lf 114852675792889672658288700) (lf 878297596391964716))) (node (node (node (lf 42333143932933) (lf 7527055287578597376016) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819325111) (lf 1157555959406379078) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 891820483057057830) (lf 16980353229) (lf 16980353229)) (lf 3473693)) (node (node (lf 14698373277) (lf 1135002771931119662) (lf 14698373277) (lf 14698373277)) (node (lf 57729259970569) (lf 1071931485487153160) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091597) (lf 9224434997425697816650) (lf 139104396091597) (lf 139104396091597)) (lf 3424597)) (node (node (lf 163831125229578) (lf 9372081032898448162936) (lf 163831125229578) (lf 163831125229578)) (node (lf 100949364644900102929465358) (lf 1126007667169984524) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1684415537923154006) (lf 3506559)) (node (node (lf 1515701) (lf 1125988427059118094) (lf 1515701) (lf 1515701)) (node (lf 119311441748167) (lf 82465922514966) (lf 119311441748167) (lf 119311441748167)) (lf 115457138711704186634747998) (lf 1116988373153112110))) (node (node (node (lf 95668115988618) (lf 711654508266242076) (lf 95668115988618) (lf 95668115988618)) (node (lf 1564849) (lf 1157555960211685458) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 1071984262045827110) (lf 17114587295) (lf 17114587295)) (lf 3522857)) (node (node (lf 34636696838159) (lf 9372062982216054931510) (lf 34636696838159) (lf 34636696838159)) (node (lf 8560262142083443769480) (lf 8707908112678497615880) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16108085422) (lf 3309923)) (node (node (lf 3288719399) (lf 1157552656710696968) (lf 3288719399) (lf 3288719399)) (node (lf 14027399313) (lf 1071984262045827084) (lf 14027399313) (lf 14027399313)) (lf 66528306077785) (lf 1135014318145765392)) (node (node (lf 135802505322647) (lf 108856349065249) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401673) (lf 107756703236132) (lf 5973401673) (lf 5973401673)) (lf 1056893) (lf 1135017065582231619)))) (node (node (node (node (lf 1122313) (lf 1117012562409111619) (lf 1122313) (lf 1122313)) (node (lf 1548475) (lf 115459526115366) (lf 1548475) (lf 1548475)) (node (lf 104576584825608357357961290) (lf 945864778902454308) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3449251)) (node (node (lf 12080873624) (lf 9371783751342576058408) (lf 12080873624) (lf 12080873624)) (node (lf 1630403) (lf 74769340923912) (lf 1630403) (lf 1630403)) (node (lf 9445732885817342951584) (lf 9076870048736472842308) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3227973)) (node (node (lf 1315075283132653572) (lf 1080976068271784012) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 51132458688525) (lf 2550431756) (lf 51132458688525) (lf 51132458688525)) (lf 16846332147) (lf 3482023)) (node (node (lf 3288703017) (lf 115459526115340) (lf 3288703017) (lf 3288703017)) (node (lf 102762974726248130400632900) (lf 1062927584633077774) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140204578660539) (lf 918826688061136936))) (node (node (node (lf 106507) (lf 5829873768000938803216) (lf 106507) (lf 106507)) (node (lf 16980091061) (lf 945863684692525124) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 1071972167417741348) (lf 6241869901) (lf 6241869901)) (lf 3227927)) (node (node (lf 117659959279767) (lf 9371864818334892130348) (lf 117659959279767) (lf 117659959279767)) (node (lf 47834058006599) (lf 74769341120520) (lf 47834058006599) (lf 47834058006599)) (node (lf 131957033337000) (lf 9224416980828165046342) (lf 131957033337000) (lf 131957033337000)) (lf 3342667)) (node (node (lf 57728185999397) (lf 8855419057754612645974) (lf 57728185999397) (lf 57728185999397)) (node (lf 1062970472298815684) (lf 129749620146188) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 1675405039931916340) (lf 3187075)) (node (node (lf 12550856885) (lf 891801246435426318) (lf 12550856885) (lf 12550856885)) (node (lf 9003002018649834406084) (lf 9002920913168100835342) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139105067245789) (lf 1080958476085649452))) (node (node (node (lf 81000834017453136196747268) (lf 7896125277042280857616) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12819292335) (lf 945866977925742625) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 1062957271447273510) (lf 6376087639) (lf 6376087639)) (lf 3522847)) (node (node (lf 102265185861770) (lf 9372080992216517935150) (lf 102265185861770) (lf 102265185861770)) (node (lf 114912455614661) (lf 8560172030501967134728) (lf 114912455614661) (lf 114912455614661)) (node (lf 138554371571884) (lf 9224416987425234813010) (lf 138554371571884) (lf 138554371571884)) (lf 3318163)) (node (node (lf 7315234853) (lf 141303082745889) (lf 7315234853) (lf 7315234853)) (node (lf 5436465225) (lf 1062958370958917644) (lf 5436465225) (lf 5436465225)) (lf 140204444672215) (lf 756683906732064784)) (node (node (lf 2007221) (lf 909815645481811990) (lf 2007221) (lf 2007221)) (node (lf 118211661586583) (lf 945838390623109142) (lf 118211661586583) (lf 118211661586583)) (lf 140204578889967) (lf 107214598160438))) (node (node (node (lf 26939175854089) (lf 9371765730346996776988) (lf 26939175854089) (lf 26939175854089)) (node (lf 1548465) (lf 1157554862176436328) (lf 1548465) (lf 1548465)) (node (lf 729169) (lf 8781541999571487998020) (lf 729169) (lf 729169)) (lf 3309867)) (node (node (lf 10551960982613844549646) (lf 8855401027962940342330) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 50032947060747) (lf 9224443968341068857352) (lf 50032947060747) (lf 50032947060747)) (lf 62129856946281) (lf 3260777)) (node (node (lf 7449468967) (lf 88520215609356) (lf 7449468967) (lf 7449468967)) (node (lf 1522263958689046594) (lf 8781325797102559870990) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 136905775554793) (lf 83568118751256)) (node (node (lf 3825639465) (lf 111055640756257) (lf 3825639465) (lf 3825639465)) (node (lf 5973385241) (lf 127550328455204) (lf 5973385241) (lf 5973385241)) (lf 2105597) (lf 1135019264605519939))))) (node (node (node (node (node (lf 548869) (lf 138551552344142) (lf 548869) (lf 548869)) (node (lf 12416639145) (lf 141301337702436) (lf 12416639145) (lf 12416639145)) (node (lf 16711885015) (lf 137447141064740) (lf 16711885015) (lf 16711885015)) (lf 3195139)) (node (node (lf 82209907429036952849055752) (lf 9372026939125384740892) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 2105529) (lf 1157559260491448428) (lf 2105529) (lf 2105529)) (node (lf 2105567) (lf 9002920942854914785348) (lf 2105567) (lf 2105567)) (lf 3359031)) (node (node (lf 8191210140627843072142) (lf 9298276008120105762874) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12175256455500754599946) (lf 891790796242665484) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 111225898279995991730552880) (lf 3309933)) (node (node (lf 131403519221903) (lf 10804822028) (lf 131403519221903) (lf 131403519221903)) (node (lf 133605361377491) (lf 945833992576598030) (lf 133605361377491) (lf 133605361377491)) (lf 9445854497302006923448) (lf 107212853329948))) (node (node (node (lf 40134926082057) (lf 1135039060579942512) (lf 40134926082057) (lf 40134926082057)) (node (lf 2056379) (lf 130849265991713) (lf 2056379) (lf 2056379)) (node (lf 16846135515) (lf 1107994367903711268) (lf 16846135515) (lf 16846135515)) (lf 3178765)) (node (node (lf 1237015) (lf 9372026945722454507560) (lf 1237015) (lf 1237015)) (node (lf 46734143692805) (lf 1062924286097981448) (lf 46734143692805) (lf 46734143692805)) (node (lf 66528037642313) (lf 8707773038774536716358) (lf 66528037642313) (lf 66528037642313)) (lf 3227975)) (node (node (lf 161631833489447) (lf 9298239989218691383372) (lf 161631833489447) (lf 161631833489447)) (node (lf 114912724082885) (lf 127550328438796) (lf 114912724082885) (lf 114912724082885)) (lf 2023667) (lf 3309941)) (node (node (lf 7583703057) (lf 141303619682316) (lf 7583703057) (lf 7583703057)) (node (lf 121510330785989) (lf 8781532962685419290638) (lf 121510330785989) (lf 121510330785989)) (lf 1144052310303523002) (lf 981877083783847976))) (node (node (node (lf 1171595) (lf 7526983229984559317008) (lf 1171595) (lf 1171595)) (node (lf 4228341791) (lf 1157560357318737988) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 1126027458379579428) (lf 8389369933) (lf 8389369933)) (lf 3408153)) (node (node (lf 10330573028833030774792) (lf 9372026947921477763116) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 117661167575234) (lf 1044909887320260616) (lf 117661167575234) (lf 117661167575234)) (node (lf 68727060930605) (lf 8781596046065551425610) (lf 68727060930605) (lf 68727060930605)) (lf 3162451)) (node (node (lf 128104984289417) (lf 9298239996915272777818) (lf 128104984289417) (lf 128104984289417)) (node (lf 61028197556295) (lf 909834881834975244) (lf 61028197556295) (lf 61028197556295)) (lf 1135043461982863540) (lf 3391869)) (node (node (lf 16241868980) (lf 1044913185855119374) (lf 16241868980) (lf 16241868980)) (node (lf 52232641470535) (lf 9224317870850037137422) (lf 52232641470535) (lf 52232641470535)) (lf 9445872513899808129212) (lf 819750794189783086))) (node (node (node (lf 43433863667727) (lf 7527046284777389129752) (lf 43433863667727) (lf 43433863667727)) (node (lf 17114325151) (lf 1157554860163170378) (lf 17114325151) (lf 17114325151)) (node (lf 8523604047) (lf 1071965570347876390) (lf 8523604047) (lf 8523604047)) (lf 3162407)) (node (node (lf 1286173) (lf 9371846809433940754486) (lf 1286173) (lf 1286173)) (node (lf 114912455614601) (lf 7748542312855034740744) (lf 114912455614601) (lf 114912455614601)) (lf 62129856700463) (lf 3490145)) (node (node (lf 12617908397) (lf 74769341095944) (lf 12617908397) (lf 12617908397)) (node (lf 7583965257) (lf 1062960569982205964) (lf 7583965257) (lf 7583965257)) (lf 1117028513516011702) (lf 918813493921603600)) (node (node (lf 65424633159703) (lf 1157559254720086038) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 1044917583901671446) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204578693311) (lf 109964249645128)))) (node (node (node (node (lf 1589386) (lf 1117009263874179139) (lf 1589386) (lf 1589386)) (node (lf 16711622837) (lf 130849265975329) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 1044942872669356068) (lf 16711885001) (lf 16711885001)) (lf 3260675)) (node (node (lf 936845490254913678) (lf 8855355976573503766558) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 9445588753034933305504) (lf 1157560360137310318) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105565) (lf 8707809066472044118084) (lf 2105565) (lf 2105565)) (lf 3375425)) (node (node (lf 270353) (lf 8043744296414825070664) (lf 270353) (lf 270353)) (node (lf 981896882577490058) (lf 1062927584632881164) (lf 981896882577490058) (lf 981896882577490058)) (lf 132507057856721) (lf 3260783)) (node (node (lf 130853696299150) (lf 107762944606220) (lf 130853696299150) (lf 130853696299150)) (node (lf 1089990970954113218) (lf 1107963581577854990) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 69827377979451) (lf 1135014318951071772))) (node (node (node (lf 110512261243017) (lf 1135043458626453624) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094009373) (lf 135250735710246) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855819) (lf 1062960569982205988) (lf 138003407855819) (lf 138003407855819)) (lf 3244303)) (node (node (lf 1252047979033116695) (lf 8855220876281263800364) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 11953868503918561476612) (lf 7453124191697502322696) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1621361844068098120) (lf 9224281872839343685702) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3424585)) (node (node (lf 31338833174565) (lf 1117024657037197390) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306155323589) (lf 135247849357324) (lf 130306155323589) (lf 130306155323589)) (lf 2007157) (lf 3277175)) (node (node (lf 16174686383) (lf 88520215789582) (lf 16174686383) (lf 16174686383)) (node (lf 14295916741) (lf 8560181040999756775438) (lf 14295916741) (lf 14295916741)) (lf 68727732019261) (lf 1116985074618228776))) (node (node (node (lf 24740957921293) (lf 774698305979777040) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228243487) (lf 945864784204152902) (lf 4228243487) (lf 4228243487)) (node (lf 16980353243) (lf 1108019656671526948) (lf 16980353243) (lf 16980353243)) (lf 3522841)) (node (node (lf 12550660253) (lf 8855355985369596788782) (lf 12550660253) (lf 12550660253)) (node (lf 57729259987013) (lf 882780298319020040) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639378441600868396) (lf 8707908148962381332554) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3293523)) (node (node (lf 3154485259) (lf 9298276037806919712880) (lf 3154485259) (lf 3154485259)) (node (lf 61028197523471) (lf 1071964470836232204) (lf 61028197523471) (lf 61028197523471)) (lf 69827109511223) (lf 3359103)) (node (node (lf 64325524299813) (lf 1157555955648282638) (lf 64325524299813) (lf 64325524299813)) (node (lf 65426781003799) (lf 9224416950041839468558) (lf 65426781003799) (lf 65426781003799)) (lf 69827243728991) (lf 963877534318641198))) (node (node (node (lf 86871083442314) (lf 9372080980121890029592) (lf 86871083442314) (lf 86871083442314)) (node (lf 96718788214909369626001440) (lf 1157562556744679498) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587355) (lf 1062964968028782630) (lf 17114587355) (lf 17114587355)) (lf 3309863)) (node (node (lf 1548445) (lf 9371927874227233570870) (lf 1548445) (lf 1548445)) (node (lf 119310502109321) (lf 8560235080896750436360) (lf 119310502109321) (lf 119310502109321)) (lf 1648386740299874350) (lf 3195235)) (node (node (lf 15839232173) (lf 945844441561317384) (lf 15839232173) (lf 15839232173)) (node (lf 16174948557) (lf 1062964968028782604) (lf 16174948557) (lf 16174948557)) (lf 66528440393833) (lf 1080971122617221136)) (node (node (lf 12819292311) (lf 107756703219745) (lf 12819292311) (lf 12819292311)) (node (lf 9076798001593970114710) (lf 8781541974282720559126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445881518900173848766) (lf 1080973869248479299)))) (node (node (node (node (lf 2483134469) (lf 1117010363385823299) (lf 2483134469) (lf 2483134469)) (node (lf 8254890043) (lf 141300532297766) (lf 8254890043) (lf 8254890043)) (node (lf 51133398278219) (lf 1107993268392067108) (lf 51133398278219) (lf 51133398278219)) (lf 3326211)) (node (node (lf 14295474329) (lf 9371765736944066543656) (lf 14295474329) (lf 14295474329)) (node (lf 614467) (lf 1157562559697469558) (lf 614467) (lf 614467)) (node (lf 1777825) (lf 8781695121958818873412) (lf 1777825) (lf 1777825)) (lf 3522881)) (node (node (lf 1319057) (lf 9372026963314640552008) (lf 1319057) (lf 1319057)) (node (lf 59928551710789) (lf 82465922400268) (lf 59928551710789) (lf 59928551710789)) (lf 9445818464106941382832) (lf 3408241)) (node (node (lf 1450033) (lf 141300532297740) (lf 1450033) (lf 1450033)) (node (lf 51132995625029) (lf 909805195020779534) (lf 51132995625029) (lf 51132995625029)) (lf 1702428837122097210) (lf 774711499381112872))) (node (node (node (lf 109962438312073) (lf 6346364587667236257808) (lf 109962438312073) (lf 109962438312073)) (node (lf 12685107373) (lf 909834887673495620) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675210) (lf 1126010965704917028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490065)) (node (node (lf 100066162573463) (lf 918828887218683948) (lf 100066162573463) (lf 100066162573463)) (node (lf 116561655931074) (lf 9002650693891923230728) (lf 116561655931074) (lf 116561655931074)) (node (lf 132506789159081) (lf 9224317901636362715206) (lf 132506789159081) (lf 132506789159081)) (lf 3195211)) (node (node (lf 31338833174537) (lf 9298239993616737894484) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062963875027697860) (lf 111055640772620) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 68727329169461) (lf 3424633)) (node (node (lf 11879653521) (lf 882783596853862414) (lf 11879653521) (lf 11879653521)) (node (lf 134705007206597) (lf 8560199055398266290190) (lf 134705007206597) (lf 134705007206597)) (lf 114852675792889672121417788) (lf 837764093187670060))) (node (node (node (lf 42334217674757) (lf 783705505234534416) (lf 42334217674757) (lf 42334217674757)) (node (lf 12819325103) (lf 1157559257941311558) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 909834881834975270) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 12550660235) (lf 9150666020136072118318) (lf 12550660235) (lf 12550660235)) (node (lf 99135754527527676485877828) (lf 1125974681820905480) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 138554573168844) (lf 8707908153360427843666) (lf 138554573168844) (lf 138554573168844)) (lf 3359067)) (node (node (lf 1417261) (lf 141300398063649) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929432590) (lf 909835981346619404) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1684415537923153974) (lf 3539327)) (node (node (lf 16443187381) (lf 88520752660502) (lf 16443187381) (lf 16443187381)) (node (lf 135804250415303) (lf 882787994900398102) (lf 135804250415303) (lf 135804250415303)) (lf 115457138711704186634616894) (lf 1135014320159031342))) (node (node (node (lf 9346855575561) (lf 774704903049543708) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564833) (lf 1108000967859552338) (lf 1564833) (lf 1564833)) (node (lf 778329) (lf 1099009158747635750) (lf 778329) (lf 778329)) (lf 3162411)) (node (node (lf 52228882882575) (lf 9372080996614564446262) (lf 52228882882575) (lf 52228882882575)) (node (lf 8560262142083443753096) (lf 8781695088973470040072) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139654084812974) (lf 3342691)) (node (node (lf 7449485359) (lf 1157554855733985288) (lf 7449485359) (lf 7449485359)) (node (lf 16174948497) (lf 675618011847245838) (lf 16174948497) (lf 16174948497)) (lf 113643749955258445950812216) (lf 1143993478645571600)) (node (node (lf 1107989974287310998) (lf 108862456250404) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8120901719) (lf 108856349081636) (lf 8120901719) (lf 8120901719)) (lf 1056889) (lf 1135017070347386952)))) (node (node (node (node (lf 40133315338245) (lf 1135026961187029059) (lf 40133315338245) (lf 40133315338245)) (node (lf 16845873339) (lf 127550328455201) (lf 16845873339) (lf 16845873339)) (node (lf 12765570287955625001034) (lf 1044943972181000228) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3482023)) (node (node (lf 14228357272) (lf 9371846801737359360040) (lf 14228357272) (lf 14228357272)) (node (lf 1663171) (lf 882780298318807048) (lf 1663171) (lf 1663171)) (node (lf 2900034) (lf 9224444001326417690692) (lf 2900034) (lf 2900034)) (lf 3293509)) (node (node (lf 1315079681179164676) (lf 1135019264605536332) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 59928551710733) (lf 107756703219724) (lf 59928551710733) (lf 59928551710733)) (lf 16443662547) (lf 3506545)) (node (node (lf 3288702993) (lf 141301337702412) (lf 3288702993) (lf 3288702993)) (node (lf 12544200349672429731908) (lf 1107963581577871374) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 1144052860663513306) (lf 92364211773480))) (node (node (node (lf 5033271307) (lf 6420169578360718196752) (lf 5033271307) (lf 5033271307)) (node (lf 12684992669) (lf 1157554859760517188) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 1098993765584617508) (lf 8389369947) (lf 8389369947)) (lf 3277079)) (node (node (lf 1253401) (lf 1080958476085739564) (lf 1253401) (lf 1253401)) (node (lf 12027664488512367419458) (lf 882780298319003656) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 136355079848104) (lf 9224434995226674561094) (lf 136355079848104) (lf 136355079848104)) (lf 3457357)) (node (node (lf 57727112224777) (lf 9298239994716249522262) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523139655) (lf 134148203528204) (lf 44535523139655) (lf 44535523139655)) (lf 1675407238955171892) (lf 3219847)) (node (node (lf 16308986037) (lf 1157533965415399438) (lf 16308986037) (lf 16308986037)) (node (lf 1761367) (lf 8560235084195285319694) (lf 1761367) (lf 1761367)) (lf 139104664527069) (lf 1116987273641484332))) (node (node (node (lf 1171471) (lf 9372026932528314974224) (lf 1171471) (lf 1171471)) (node (lf 12819292319) (lf 945866983227408458) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 1071964470836232230) (lf 6376087631) (lf 6376087631)) (lf 3178789)) (node (node (lf 119857371906186) (lf 9371765743541136310324) (lf 119857371906186) (lf 119857371906186)) (node (lf 119310502125765) (lf 7453376393276635529224) (lf 119310502125765) (lf 119310502125765)) (node (lf 1135039063399170220) (lf 9224435013918372233320) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3375457)) (node (node (lf 4094009357) (lf 141303216980001) (lf 4094009357) (lf 4094009357)) (node (lf 7583965263) (lf 1071965570347876364) (lf 7583965263) (lf 7583965263)) (lf 140204444672183) (lf 878294295977984016)) (node (node (lf 1499191) (lf 1157536164975558678) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 1044917583901655062) (lf 135804653068487) (lf 135804653068487)) (lf 140204578889951) (lf 1080971125167358006))) (node (node (node (lf 44531361898505) (lf 918820091125661724) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548449) (lf 1157555961688080488) (lf 1548449) (lf 1548449)) (node (lf 106390194915959185433296928) (lf 7748542345840383574084) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3326251)) (node (node (lf 86441664369572614550765582) (lf 8855419042361449857082) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12175256455500821782594) (lf 675618010907656204) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 62129856946257) (lf 3309929)) (node (node (lf 7449600047) (lf 141296773742604) (lf 7449600047) (lf 7449600047)) (node (lf 1522266157712302146) (lf 78067876003854) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 136905775554777) (lf 878288799225069596)) (node (node (lf 8120639541) (lf 111061479538724) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 129749620146212) (lf 8120901705) (lf 8120901705)) (lf 2105593) (lf 116561319460942))))) (node (node (node (node (node (lf 548875) (lf 139646433083459) (lf 548875) (lf 548875)) (node (lf 16711622839) (lf 127550328438817) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 891820483057057828) (lf 14564384921) (lf 14564384921)) (lf 3219847)) (node (node (lf 97316511015049) (lf 9372080982320913285148) (lf 97316511015049) (lf 97316511015049)) (node (lf 1450145) (lf 1157560360003092588) (lf 1450145) (lf 1450145)) (node (lf 1826977) (lf 9076707919149887209540) (lf 1826977) (lf 1826977)) (lf 3359035)) (node (node (lf 270367) (lf 9372062984415078187066) (lf 270367) (lf 270367)) (node (lf 120410282221707) (lf 909805195020582924) (lf 120410282221707) (lf 120410282221707)) (lf 111225898279994892218925104) (lf 3342701)) (node (node (lf 131404458745999) (lf 17247272972) (lf 131404458745999) (lf 131404458745999)) (node (lf 981902380739748034) (lf 1044913185855143950) (lf 981902380739748034) (lf 981902380739748034)) (lf 9445854496202495295672) (lf 954870333855924252))) (node (node (node (lf 9740205152083120300036) (lf 1144046255204073539) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 4094124085) (lf 130850541649958) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356819) (lf 1126008766681628708) (lf 138003676356819) (lf 138003676356819)) (lf 3244301)) (node (node (lf 30238650343447) (lf 9372080988917983051816) (lf 30238650343447) (lf 30238650343447)) (node (lf 11953868503918762827842) (lf 1125974681820692488) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 66528037642281) (lf 8781560015069509140550) (lf 66528037642281) (lf 66528037642281)) (lf 3293511)) (node (node (lf 161631833538599) (lf 9372026965513663807564) (lf 161631833538599) (lf 161631833538599)) (node (lf 130306155323595) (lf 129749620129804) (lf 130306155323595) (lf 130306155323595)) (lf 16846315731) (lf 3162487)) (node (node (lf 11879702701) (lf 141303753916428) (lf 11879702701) (lf 11879702701)) (node (lf 134705007206611) (lf 9224254820455253835790) (lf 134705007206611) (lf 134705007206611)) (lf 2072701) (lf 981891932425502760))) (node (node (node (lf 13624270987) (lf 6420241635954756255760) (lf 13624270987) (lf 13624270987)) (node (lf 8523341883) (lf 1157562556342026308) (lf 8523341883) (lf 8523341883)) (node (lf 8389369885) (lf 1099008059235991588) (lf 8389369885) (lf 8389369885)) (lf 3424537)) (node (node (lf 10268893321) (lf 9372062976718496792620) (lf 10268893321) (lf 10268893321)) (node (lf 13423403202) (lf 1071931485487136776) (lf 13423403202) (lf 13423403202)) (node (lf 62129722466349) (lf 9002956974950468698186) (lf 62129722466349) (lf 62129722466349)) (lf 3195219)) (node (node (lf 101166882300040) (lf 9372026973210245202010) (lf 101166882300040) (lf 101166882300040)) (node (lf 43435743043599) (lf 945863679390810124) (lf 43435743043599) (lf 43435743043599)) (lf 1135041812513849524) (lf 3416479)) (node (node (lf 16241868982) (lf 1157552657113350158) (lf 16241868982) (lf 16241868982)) (node (lf 65427317907539) (lf 8707908115977032499214) (lf 65427317907539) (lf 65427317907539)) (lf 9445872510601273245884) (lf 900827139535339566))) (node (node (node (lf 9961593105863934074890) (lf 9371765728147973521432) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 516153) (lf 1157555959674814538) (lf 516153) (lf 516153)) (node (lf 6375989279) (lf 1107994367903711270) (lf 6375989279) (lf 6375989279)) (lf 3211559)) (node (node (lf 1279072875734892573) (lf 9371864823832450269238) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 128106595147913) (lf 8560199052099731406856) (lf 128106595147913) (lf 128106595147913)) (lf 69826438094895) (lf 3514795)) (node (node (lf 129754989985965) (lf 88519813152776) (lf 129754989985965) (lf 129754989985965)) (node (lf 5436416017) (lf 1098989367538040844) (lf 5436416017) (lf 5436416017)) (lf 1144050661371592886) (lf 79170072240144)) (node (node (lf 93696104730989123407757334) (lf 2550431777) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571222) (lf 7305793441184017317910) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204310388959) (lf 954873077803057219)))) (node (node (node (node (lf 872488965) (lf 1135023662652096579) (lf 872488965) (lf 872488965)) (node (lf 16711622825) (lf 141303753916452) (lf 16711622825) (lf 16711622825)) (node (lf 14564270233) (lf 1062957271447273508) (lf 14564270233) (lf 14564270233)) (lf 3285391)) (node (node (lf 7674638256168252850312) (lf 8855419026968287068190) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1597507) (lf 1157562559160598638) (lf 1597507) (lf 1597507)) (node (lf 1810593) (lf 8781596042767016542276) (lf 1810593) (lf 1810593)) (lf 3408193)) (node (node (lf 1319071) (lf 9298122893429356281928) (lf 1319071) (lf 1319071)) (node (lf 119860392116362) (lf 1071934784021839884) (lf 119860392116362) (lf 119860392116362)) (lf 132507057856689) (lf 3285391)) (node (node (lf 1071961176731410574) (lf 107760797122572) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1744981) (lf 1125977980355772430) (lf 1744981) (lf 1744981)) (lf 68727731871803) (lf 1144021518205829148))) (node (node (node (lf 92369178460297) (lf 1144050653250650179) (lf 92369178460297) (lf 92369178460297)) (node (lf 8389107757) (lf 141304022384678) (lf 8389107757) (lf 8389107757)) (node (lf 14698569931) (lf 1071967769371164708) (lf 14698569931) (lf 14698569931)) (lf 3293455)) (node (node (lf 100615985504407) (lf 9297942734051098345516) (lf 100615985504407) (lf 100615985504407)) (node (lf 117111747322053) (lf 8559928836122088685576) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621361844068098088) (lf 8560235114981610897478) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3457353)) (node (node (lf 22542605918217) (lf 1135039055815114830) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960629957) (lf 137447141048332) (lf 130306960629957) (lf 130306960629957)) (lf 68727597867093) (lf 3309943)) (node (node (lf 11879686313) (lf 141296773922830) (lf 11879686313) (lf 11879686313)) (node (lf 16443416787) (lf 8707754993589701623822) (lf 16443416787) (lf 16443416787)) (lf 68727329366109) (lf 1134999473396146216))) (node (node (node (lf 42333143965709) (lf 7895981161854204739600) (lf 42333143965709) (lf 42333143965709)) (node (lf 8523341871) (lf 1157552660871446598) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 1126034055449444388) (lf 14832804045) (lf 14832804045)) (lf 3391773)) (node (node (lf 12550643851) (lf 1080959575597367342) (lf 12550643851) (lf 12550643851)) (node (lf 40136939708425) (lf 945830694041731080) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639371844329504812) (lf 9003074068540780544074) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3342675)) (node (node (lf 163830319906826) (lf 9372063014101892137072) (lf 163830319906826) (lf 163830319906826)) (node (lf 100949364644900102929465414) (lf 1098986069003108364) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 66528440148023) (lf 3383707)) (node (node (lf 1387172460931514421) (lf 1157559254183215118) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 65427317907479) (lf 9076861011850404134926) (lf 65427317907479) (lf 65427317907479)) (lf 69827243728959) (lf 981891932828155950))) (node (node (node (lf 95667176464522) (lf 6346391615862070296604) (lf 95667176464522) (lf 95667176464522)) (node (lf 1564861) (lf 1062964971585765458) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 1071972167417741350) (lf 17114587351) (lf 17114587351)) (lf 3326247)) (node (node (lf 1810589) (lf 9298239977124063477814) (lf 1810589) (lf 1810589)) (node (lf 128106595131529) (lf 8707809033486695284744) (lf 128106595131529) (lf 128106595131529)) (lf 17047617775) (lf 3228003)) (node (node (lf 129754989985965) (lf 1157540562082611208) (lf 129754989985965) (lf 129754989985965)) (node (lf 14027432081) (lf 1071972167417741324) (lf 14027432081) (lf 14027432081)) (lf 66528440295513) (lf 1116971880478695440)) (node (node (lf 16577454263) (lf 107762944606244) (lf 16577454263) (lf 16577454263)) (node (lf 1777753) (lf 7748542320551616135190) (lf 1777753) (lf 1777753)) (lf 2105473) (lf 1080973874818842696)))) (node (node (node (node (lf 4630618117) (lf 1135024766928781398) (lf 4630618117) (lf 4630618117)) (node (lf 8254906427) (lf 111061479538726) (lf 8254906427) (lf 8254906427)) (node (lf 52232909905995) (lf 1126007667169984548) (lf 52232909905995) (lf 52232909905995)) (lf 3350935)) (node (node (lf 14295670937) (lf 8043618178033072422952) (lf 14295670937) (lf 14295670937)) (node (lf 680003) (lf 639585914816921608) (lf 680003) (lf 680003)) (node (lf 2105553) (lf 9076843027138708570180) (lf 2105553) (lf 2105553)) (lf 3547567)) (node (node (lf 24741763391493) (lf 9372081006510169096264) (lf 24741763391493) (lf 24741763391493)) (node (lf 42336231399437) (lf 882787994900283404) (lf 42336231399437) (lf 42336231399437)) (lf 9445818463007429755056) (lf 3441009)) (node (node (lf 3288719401) (lf 111061479538700) (lf 3288719401) (lf 3288719401)) (node (lf 64327672045651) (lf 945833992576614414) (lf 64327672045651) (lf 64327672045651)) (lf 1702429936633724986) (lf 878297596123529256))) (node (node (node (lf 1138699) (lf 7526956208386795044880) (lf 1138699) (lf 1138699)) (node (lf 16980091067) (lf 909834885526011972) (lf 16980091067) (lf 16980091067)) (node (lf 1810525) (lf 1044950569250865188) (lf 1810525) (lf 1810525)) (lf 3162391)) (node (node (lf 117658348617879) (lf 9150503889449974857772) (lf 117658348617879) (lf 117658348617879)) (node (lf 116561924366530) (lf 9224011622776840503304) (lf 116561924366530) (lf 116561924366530)) (node (lf 136355549880520) (lf 8707908146763358076998) (lf 136355549880520) (lf 136355549880520)) (lf 3244363)) (node (node (lf 57727112241161) (lf 9372026969911710318676) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472298815690) (lf 115454224154636) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1675407239156768852) (lf 3449251)) (node (node (lf 16174686377) (lf 882794047180668942) (lf 16174686377) (lf 16174686377)) (node (lf 14832804037) (lf 8707773007988211138574) (lf 14832804037) (lf 14832804037)) (lf 114852675792886373586534460) (lf 963877534184423468))) (node (node (node (lf 42334217805837) (lf 9371765723749927010320) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819325087) (lf 1126008769299300422) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 945863679390810150) (lf 16980353181) (lf 16980353181)) (lf 3359007)) (node (node (lf 14698143883) (lf 9298239972726016966702) (lf 14698143883) (lf 14698143883)) (node (lf 99135164195684672269221896) (lf 7453367386077380771848) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 138554573168812) (lf 8781695129655400267858) (lf 138554573168812) (lf 138554573168812)) (lf 3391835)) (node (node (lf 7315267629) (lf 141300800765985) (lf 7315267629) (lf 7315267629)) (node (lf 1712209) (lf 945864778902454284) (lf 1712209) (lf 1712209)) (lf 1684412239320891446) (lf 684626312694005776)) (node (node (lf 1548469) (lf 882794047717539862) (lf 1548469) (lf 1548469)) (node (lf 122609976631495) (lf 891795194289356822) (lf 122609976631495) (lf 122609976631495)) (lf 115457138711704186097745982) (lf 1135006070465912884))) (node (node (node (lf 26939175854093) (lf 7527055294175667142684) (lf 26939175854093) (lf 26939175854093)) (node (lf 2105535) (lf 1157560358258262098) (lf 2105535) (lf 2105535)) (node (lf 778273) (lf 7453376426261984362564) (lf 778273) (lf 778273)) (lf 3195179)) (node (node (lf 10551960966121102950414) (lf 8855355991966666555450) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 1663051) (lf 9003056017858387312648) (lf 1663051) (lf 1663051)) (lf 17047609518) (lf 3178857)) (node (node (lf 4228243495) (lf 1157559253780561928) (lf 4228243495) (lf 4228243495)) (node (lf 50033618231379) (lf 7453160223793056235534) (lf 50033618231379) (lf 50033618231379)) (lf 113643749955258445145505848) (lf 711652308504789016)) (node (node (lf 3825655849) (lf 108860308766756) (lf 3825655849) (lf 3825655849)) (node (lf 5973385289) (lf 111055640772644) (lf 5973385289) (lf 5973385289)) (lf 1056881) (lf 1080976068271767619)))) (node (node (node (node (lf 22541666230281) (lf 1144034160575987779) (lf 22541666230281) (lf 22541666230281)) (node (lf 16845873339) (lf 127554154201126) (lf 16845873339) (lf 16845873339)) (node (lf 12765696389844770185290) (lf 1062958370958917668) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3514795)) (node (node (lf 14228553880) (lf 9298140890235679752232) (lf 14228553880) (lf 14228553880)) (node (lf 1728707) (lf 891787497707765768) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 9224480030123436720196) (lf 1990851) (lf 1990851)) (lf 3342661)) (node (node (lf 1315079681447600132) (lf 8855401037858544992332) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 59928551661581) (lf 108856349065228) (lf 59928551661581) (lf 59928551661581)) (lf 2007283) (lf 3539313)) (node (node (lf 7583703085) (lf 141302814277644) (lf 7583703085) (lf 7583703085)) (node (lf 12544308438262711230546) (lf 7305793436785970806798) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1144052860663513274) (lf 107213658636328))) (node (node (node (lf 122891) (lf 702640711941718032) (lf 122891) (lf 122891)) (node (lf 16980091053) (lf 1071964470836232225) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 1108000964973576228) (lf 6241820749) (lf 6241820749)) (lf 3293463)) (node (node (lf 48929945346057) (lf 1144008871808450604) (lf 48929945346057) (lf 48929945346057)) (node (lf 1468216364308684866) (lf 891787497707962376) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1117024664621220008) (lf 9224444002425929318470) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3359055)) (node (node (lf 57728185999369) (lf 9372026971011221946454) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028331806795) (lf 135247849373708) (lf 61028331806795) (lf 61028331806795)) (lf 134706483601589) (lf 3244411)) (node (node (lf 12483739828) (lf 909815644944941070) (lf 12483739828) (lf 12483739828)) (node (lf 48934106587207) (lf 8707809036785230168078) (lf 48934106587207) (lf 48934106587207)) (lf 9445872513900345131228) (lf 1135001672419401772))) (node (node (node (lf 25840603766799) (lf 9372080975723843518480) (lf 25840603766799) (lf 25840603766799)) (node (lf 17114325175) (lf 945866981079924810) (lf 17114325175) (lf 17114325175)) (node (lf 6376054863) (lf 945864778902454310) (lf 6376054863) (lf 6376054863)) (lf 3227941)) (node (node (lf 119859250970780) (lf 8855419039062914973748) (lf 119859250970780) (lf 119859250970780)) (node (lf 128106595147973) (lf 7748524298456525225992) (lf 128106595147973) (lf 128106595147973)) (lf 1957999) (lf 3408225)) (node (node (lf 7315365933) (lf 141296371073032) (lf 7315365933) (lf 7315365933)) (node (lf 5436465169) (lf 1126008766681628684) (lf 5436465169) (lf 5436465169)) (lf 140204310192311) (lf 878297594512916496)) (node (node (lf 65424767508519) (lf 945844442500841494) (lf 65424767508519) (lf 65424767508519)) (node (lf 122609976533143) (lf 1071939182068531222) (lf 122609976533143) (lf 122609976533143)) (lf 140204578889919) (lf 1144014369366499382))) (node (node (node (lf 44531361882121) (lf 8855355975473992138780) (lf 44531361882121) (lf 44531361882121)) (node (lf 2105533) (lf 1157559260223012968) (lf 2105533) (lf 2105533)) (node (lf 1827037) (lf 8560199085085080240196) (lf 1827037) (lf 1827037)) (lf 3359023)) (node (node (lf 10671546511) (lf 9150566947541339553850) (lf 10671546511) (lf 10671546511)) (node (lf 99739700883462732043010058) (lf 78067741605900) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129722695761) (lf 3342697)) (node (node (lf 7449468943) (lf 88520752545804) (lf 7449468943) (lf 7449468943)) (node (lf 1522266157846519874) (lf 882783596853886990) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 136905641238745) (lf 878296495806578716)) (node (node (lf 8120639529) (lf 111059332055076) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 130849265991716) (lf 8120901657) (lf 8120901657)) (lf 2105585) (lf 131954482479182))))) (node (node (node (node (node (lf 141841429250052) (lf 1080980466318344259) (lf 141841429250052) (lf 141841429250052)) (node (lf 12416622761) (lf 141302814277668) (lf 12416622761) (lf 12416622761)) (node (lf 16711885013) (lf 909834881834975268) (lf 16711885013) (lf 16711885013)) (lf 3227907)) (node (node (lf 792721505079378056) (lf 7527046288075924013086) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 2105521) (lf 1157562559026380908) (lf 2105521) (lf 2105521)) (node (lf 1810649) (lf 9224281871739832057924) (lf 1810649) (lf 1810649)) (lf 3391803)) (node (node (lf 270365) (lf 8855355999663247949896) (lf 270365) (lf 270365)) (node (lf 119860459299010) (lf 945833992576417804) (lf 119860459299010) (lf 119860459299010)) (lf 132507192107241) (lf 3211631)) (node (node (lf 104465417232526) (lf 10804838412) (lf 104465417232526) (lf 104465417232526)) (node (lf 1089988771796639938) (lf 1071934784022020110) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 2056315) (lf 963877533110681628))) (node (node (node (lf 92919001391241) (lf 1144046259834699888) (lf 92919001391241) (lf 92919001391241)) (node (lf 8389107771) (lf 141303216980006) (lf 8389107771) (lf 8389107771)) (node (lf 14967070931) (lf 945866977925742628) (lf 14967070931) (lf 14967070931)) (lf 3293453)) (node (node (lf 47830836387863) (lf 7527055302971760164908) (lf 47830836387863) (lf 47830836387863)) (node (lf 11953832472922519257092) (lf 639585916427550728) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129453998121) (lf 9002920943954426413126) (lf 62129453998121) (lf 62129453998121)) (lf 3342663)) (node (node (lf 1384489) (lf 9298276018015710412876) (lf 1384489) (lf 1384489)) (node (lf 121509793849541) (lf 130849265975308) (lf 121509793849541) (lf 121509793849541)) (lf 2056435) (lf 3211639)) (node (node (lf 11879702697) (lf 137449758998540) (lf 11879702697) (lf 11879702697)) (node (lf 14832804051) (lf 7453376396575170412558) (lf 14832804051) (lf 14832804051)) (lf 68727732084845) (lf 1080956277062393896))) (node (node (node (lf 1663115) (lf 6715389541134645952528) (lf 1663115) (lf 1663115)) (node (lf 4228309039) (lf 909835987185123398) (lf 4228309039) (lf 4228309039)) (node (lf 14832853205) (lf 1108015258624950308) (lf 14832853205) (lf 14832853205)) (lf 3473689)) (node (node (lf 7969822190145161576584) (lf 9372080991117006307372) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 14362927298) (lf 1107960283042971656) (lf 14362927298) (lf 14362927298)) (node (lf 68726792233005) (lf 9076743951245441122378) (lf 68726792233005) (lf 68726792233005)) (lf 3227987)) (node (node (lf 127555698294953) (lf 9298276025712291807322) (lf 127555698294953) (lf 127555698294953)) (node (lf 61029271330891) (lf 1044942872669356044) (lf 61029271330891) (lf 61029271330891)) (lf 2023543) (lf 3441021)) (node (node (lf 1482805) (lf 1157554856136638478) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 9003056021156922195982) (lf 65426781003847) (lf 65426781003847)) (lf 2089087) (lf 107214061289518))) (node (node (node (lf 9961593105864873598986) (lf 8855419023669752184856) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 516145) (lf 1157559258209747018) (lf 516145) (lf 516145)) (node (lf 8523603999) (lf 945866977925742630) (lf 8523603999) (lf 8523603999)) (lf 3227943)) (node (node (lf 10478164998020239958028) (lf 9371900852629469298742) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 128107132035269) (lf 8707773004689676255240) (lf 128107132035269) (lf 128107132035269)) (lf 1648386740367253550) (lf 3539297)) (node (node (lf 15839133869) (lf 141296371286024) (lf 15839133869) (lf 15839133869)) (node (lf 7583965201) (lf 1107996566926999564) (lf 7583965201) (lf 7583965201)) (lf 1144050111280234678) (lf 107212048023568)) (node (node (lf 12416639127) (lf 8657354788) (lf 12416639127) (lf 12416639127)) (node (lf 9076770979996205891734) (lf 7453367393773962166294) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445881521099734106334) (lf 954873085252239432)))) (node (node (node (node (lf 2483101701) (lf 1144030862041055299) (lf 2483101701) (lf 2483101701)) (node (lf 16711622809) (lf 141300398063654) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 1071964470836232228) (lf 16711884953) (lf 16711884953)) (lf 3293443)) (node (node (lf 936845490254913672) (lf 9372026940224896368670) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 565315) (lf 1157560360539963508) (lf 565315) (lf 565315)) (node (lf 1777873) (lf 9076743947946906239044) (lf 1777873) (lf 1777873)) (lf 3473729)) (node (node (lf 1319069) (lf 9371909869724328706120) (lf 1319069) (lf 1319069)) (node (lf 1679437) (lf 1107963581577674764) (lf 1679437) (lf 1679437)) (lf 9445818464107210014928) (lf 3342703)) (node (node (lf 1071961176731410574) (lf 141300398063628) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 48933972369477) (lf 882783596853903374) (lf 48933972369477) (lf 48933972369477)) (lf 69827243499579) (lf 819741998096760862))) (node (node (node (lf 109961364504713) (lf 1144052856904466556) (lf 109961364504713) (lf 109961364504713)) (node (lf 8389107741) (lf 891820483057057825) (lf 8389107741) (lf 8389107741)) (node (lf 16846119123) (lf 1098989367538040868) (lf 16846119123) (lf 16846119123)) (lf 3440913)) (node (node (lf 118208171548823) (lf 9371729710346070769708) (lf 118208171548823) (lf 118208171548823)) (node (lf 954875284611965122) (lf 8707502788712033533960) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1621357445551554600) (lf 8707809067571555745862) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3490121)) (node (node (lf 57727112241189) (lf 1144050653250650190) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898132676) (lf 107756703236108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68727597867061) (lf 3342711)) (node (node (lf 11879686289) (lf 88520215805966) (lf 11879686289) (lf 11879686289)) (node (lf 134704738771141) (lf 8781541969884674048014) (lf 134704738771141) (lf 134704738771141)) (lf 114852675792889672658419804) (lf 1135014319756378152))) (node (node (node (lf 42334217707533) (lf 8043555114444149587984) (lf 42334217707533) (lf 42334217707533)) (node (lf 8523341855) (lf 1157554859894734918) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 1126035154961088548) (lf 16980353237) (lf 16980353237)) (lf 3440925)) (node (node (lf 14698127499) (lf 1116988373153202222) (lf 14698127499) (lf 14698127499)) (node (lf 57729259986953) (lf 1044909887320277000) (lf 57729259986953) (lf 57729259986953)) (node (lf 1639378441399271468) (lf 9076861044835752968266) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3391829)) (node (node (lf 163831125213194) (lf 9372081028500401651824) (lf 163831125213194) (lf 163831125213194)) (node (lf 100948774286038799349235726) (lf 1107993268392067084) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 69826975031351) (lf 3408255)) (node (node (lf 11363716799950966136868) (lf 1107974028549603342) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 65426780905495) (lf 9224434964440348983310) (lf 65426780905495) (lf 65426780905495)) (lf 69826975227967) (lf 1080971124630487086))) (node (node (node (lf 95668115996815) (lf 7526983236581629083676) (lf 95668115996815) (lf 95668115996815)) (node (lf 1564857) (lf 1157554860700041298) (lf 1564857) (lf 1564857)) (node (lf 14967038111) (lf 1108000964973576230) (lf 14967038111) (lf 14967038111)) (lf 3424553)) (node (node (lf 1302559) (lf 9372026953419035902006) (lf 1302559) (lf 1302559)) (node (lf 8560262142083443769540) (lf 8781596009781667708936) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139654084812974) (lf 3260771)) (node (node (lf 1433647) (lf 1044909887320236040) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 1062977062656868364) (lf 16174948553) (lf 16174948553)) (lf 66528440295481) (lf 1134986279256612880)) (node (node (lf 16577388695) (lf 107760797122596) (lf 16577388695) (lf 16577388695)) (node (lf 5973401685) (lf 8781559988681230073878) (lf 5973401685) (lf 5973401685)) (lf 1056895) (lf 1117002666804314179)))) (node (node (node (node (lf 4630814725) (lf 1080983770423492698) (lf 4630814725) (lf 4630814725)) (node (lf 1414197357364871227) (lf 141300800765990) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 67626072694859) (lf 909835981346619428) (lf 67626072694859) (lf 67626072694859)) (lf 3416479)) (node (node (lf 14295670941) (lf 9297996775047603634216) (lf 14295670941) (lf 14295670941)) (node (lf 1614019) (lf 74769206706184) (lf 1614019) (lf 1614019)) (node (lf 1712289) (lf 9076861041537218084932) (lf 1712289) (lf 1712289)) (lf 3178821)) (node (node (lf 1315079681447624741) (lf 963882476215320652) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 59929625469003) (lf 909809593067159564) (lf 59929625469003) (lf 59929625469003)) (lf 16577896691) (lf 3457393)) (node (node (lf 7583703087) (lf 141300800765964) (lf 7583703087) (lf 7583703087)) (node (lf 64327135158341) (lf 1044913185855160334) (lf 64327135158341) (lf 64327135158341)) (lf 139105067032763) (lf 900812289283219496))) (node (node (node (lf 1006739467) (lf 8043465042451602014224) (lf 1006739467) (lf 1006739467)) (node (lf 12685058221) (lf 1157536168062566468) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 1062964968028782628) (lf 6241869909) (lf 6241869909)) (lf 3211543)) (node (node (lf 117659959230615) (lf 9298077842039919706156) (lf 117659959230615) (lf 117659959230615)) (node (lf 1630279) (lf 675614713312362504) (lf 1630279) (lf 1630279)) (node (lf 136355549880488) (lf 9003056051943247773766) (lf 136355549880488) (lf 136355549880488)) (lf 3293515)) (node (node (lf 57727649128485) (lf 9372081013107238862932) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062970472097464516) (lf 127550328455180) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1675407239156768820) (lf 3506553)) (node (node (lf 16174686353) (lf 882783600947789838) (lf 16174686353) (lf 16174686353)) (node (lf 16443416773) (lf 8781559984283183562766) (lf 16443416773) (lf 16443416773)) (lf 139105067245805) (lf 981879282807103532))) (node (node (node (lf 81000834017446539126980612) (lf 918813494055895056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 17114325179) (lf 1157562556476244038) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 1044942872669356070) (lf 1826911) (lf 1826911)) (lf 3408159)) (node (node (lf 14698373279) (lf 9372062977818008420398) (lf 14698373279) (lf 14698373279)) (node (lf 99135754527527676485877768) (lf 7748515291257270468616) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 131957301805228) (lf 9003056058540317540434) (lf 131957301805228) (lf 131957301805228)) (lf 3473755)) (node (node (lf 3020201997) (lf 141302814277665) (lf 3020201997) (lf 3020201997)) (node (lf 5436465229) (lf 1044943972181000204) (lf 5436465229) (lf 5436465229)) (lf 1684415537855774774) (lf 711647910458277904)) (node (node (lf 16443220149) (lf 891801246972297238) (lf 16443220149) (lf 16443220149)) (node (lf 135804116164807) (lf 909809593067274262) (lf 135804116164807) (lf 135804116164807)) (lf 115457138711701987074490430) (lf 100060793167926))) (node (node (node (lf 44531361898509) (lf 783712102304301084) (lf 44531361898509) (lf 44531361898509)) (node (lf 1548473) (lf 1157562557281550418) (lf 1548473) (lf 1548473)) (node (lf 761945) (lf 7748524331441874059332) (lf 761945) (lf 761945)) (lf 3244331)) (node (node (lf 10551960982613844549654) (lf 8855392020763685584954) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 50033081294923) (lf 9224416946743304585224) (lf 50033081294923) (lf 50033081294923)) (lf 1974385) (lf 3211625)) (node (node (lf 3154436111) (lf 1157560353292206088) (lf 3154436111) (lf 3154436111)) (node (lf 12470404365078758056002) (lf 8707538820807587446798) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 113643749955257345633878072) (lf 783709902542848024)) (node (node (lf 8120639543) (lf 141300532297764) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 115454224154660) (lf 8120901717) (lf 8120901717)) (lf 2105599) (lf 1117004865827602499)))) (node (node (node (node (lf 40133852274697) (lf 1117024657037197379) (lf 40133852274697) (lf 40133852274697)) (node (lf 16845889723) (lf 141302814277670) (lf 16845889723) (lf 16845889723)) (node (lf 138003542139091) (lf 1071965570347876388) (lf 138003542139091) (lf 138003542139091)) (lf 3547567)) (node (node (lf 14228553884) (lf 9371927866530652176424) (lf 14228553884) (lf 14228553884)) (node (lf 1613893) (lf 909801896485683208) (lf 1613893) (lf 1613893)) (node (lf 1982658) (lf 7748542346939895201862) (lf 1982658) (lf 1982658)) (lf 3162439)) (node (node (lf 30239724216359) (lf 8855419052257054507084) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625468941) (lf 111055640756236) (lf 59929625468941) (lf 59929625468941)) (lf 16846348531) (lf 3178869)) (node (node (lf 3288670225) (lf 141303082745868) (lf 3288670225) (lf 3288670225)) (node (lf 12544308438262711230532) (lf 7453367389375915655182) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1144052860663316666) (lf 954870334661230632))) (node (node (node (lf 5033287691) (lf 7895909104260166680592) (lf 5033287691) (lf 5033287691)) (node (lf 16980091037) (lf 1157555959272161348) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 1126015363751493668) (lf 8389369941) (lf 8389369941)) (lf 3326231)) (node (node (lf 10330573028833030774806) (lf 9150566939844758159404) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1468220762355195970) (lf 909801896485879816) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1941613) (lf 8560235117180634153034) (lf 1941613) (lf 1941613)) (lf 3408207)) (node (node (lf 89464347826477860678582280) (lf 9372081014206750490710) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535523139599) (lf 137447141064716) (lf 44535523139599) (lf 44535523139599)) (lf 136905641074869) (lf 3277179)) (node (node (lf 133053390700724) (lf 1157536164438687758) (lf 133053390700724) (lf 133053390700724)) (node (lf 65426915254355) (lf 8781596013080202592270) (lf 65426915254355) (lf 65426915254355)) (lf 9445872513900345131196) (lf 1135014320024813612))) (node (node (node (lf 43432789811215) (lf 6346382606463792283672) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819226783) (lf 1157540566511796298) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 1044943972181000230) (lf 8523604055) (lf 8523604055)) (lf 3309861)) (node (node (lf 119859250954378) (lf 9372026952319524274228) (lf 119859250954378) (lf 119859250954378)) (node (lf 110514274869385) (lf 8707754990291166740488) (lf 110514274869385) (lf 110514274869385)) (lf 69826572574799) (lf 3440993)) (node (node (lf 7315234829) (lf 639585916092006408) (lf 7315234829) (lf 7315234829)) (node (lf 5436448841) (lf 945866977925742604) (lf 5436448841) (lf 5436448841)) (lf 1144050661371822294) (lf 819734301515366416)) (node (node (lf 65424767508503) (lf 1157552657650221078) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 1107967979624366102) (lf 135804116066455) (lf 135804116066455)) (lf 140204578824415) (lf 1144021519950659638))) (node (node (node (lf 82209907429036952849072140) (lf 8855401011470265925660) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1515697) (lf 1157562558757945448) (lf 1515697) (lf 1515697)) (node (lf 1827033) (lf 8707773037675025088580) (lf 1827033) (lf 1827033)) (lf 3391797)) (node (node (lf 14966579343) (lf 9298239979323086733370) (lf 14966579343) (lf 14966579343)) (node (lf 12175202411205714526218) (lf 78067875823628) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 62129722695729) (lf 3178861)) (node (node (lf 61026049777679) (lf 141297310679052) (lf 61026049777679) (lf 61026049777679)) (node (lf 120410953392339) (lf 891790796242845710) (lf 120410953392339) (lf 120410953392339)) (lf 9445854497302812360920) (lf 878297595318222876)) (node (node (lf 8120639513) (lf 141300800765988) (lf 8120639513) (lf 8120639513)) (node (lf 14564384981) (lf 134148203528228) (lf 14564384981) (lf 14564384981)) (lf 3162371) (lf 136347495546947))))))
set_option maxRecDepth 524288 in
private def p20696 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x219415683b90a56024c04a88790a8608bc28b85b507ca1d0c06286171a421c4c42a81a30a0909a633f85fd0bf2134c0e685f70bf623c44798491091609a4295852d0a5e239c46d83b9012a025c14f82ad10ca21e44718109088a08bc16986a98c2e193407242d38bee17f447783630bf623c40ff81090bda124424186430d521cc405f82d30aea028c1e7854707ca23a2134c1cd097e17dc2fd88f10bfa23bc2fc88f30bda125414482871b7e21e4222822f1b7a16d413481fd03fe1d0c44988650c2e1c4c282836306ce238c42a802b011d36fe2fe81cd097e17dc2fd88f111de17b46df85770e621ccc39b86170c3218743a187150c92370443281090186006469088551b87068c1b385049b8317e42fb88f30bda024c04888e711b610fc11485b49b7f07fc0fd88650122236a6dec22f088a15dc2da87311b271d143a14d5f812a2192690c49505120a1c04748eb8bf617f425b48c98a363482367cd5f02451a6e32f86978db21a6a33fc5f70fbe14f6294849e873f146c24f41cd839a17dc2fe88ef0bf623c425288930a5207042fe85f90d0213520e6c5f70bfa23bc2fd88f10946238c2528893094217e41438283039a1354269839f055a05242fb85fb11e217f447784a311c61294449802b0d0202721cfc5f70bf623c42fc88f30922122c1dc88c8839b17dc2fe87df0bf2134c18788eb093e17dc2fd88f10bfa23bc25188e3094a224c24a84a109220bcc015886507fa07fc01488550216006429585f911e60e7c29e88db0452030c32186170cfe07321cfc5f70bf623c41fe81ff0bfa23bc1b381a3021614ac25185f911e61f742f688e7087e030c32186450c92185c30c861d0d9e18bc36f8737073e0e74041847b0ae6005415383c50aae1a5c39c872491d717f42fc84d30bee23bc2fd88f10946238c2528893094217b4248848b09060a1c141829f06520ab42a088e70a2e1464219814911d600a416f885507c2042c1b38d9311d136ee1db854094530a9c504c49b0d2e1ce437448c991ce14b446449cd933e055c50448c98bee1f7c0058a290bee0a1c13a8043139a061c0bb88c88ddb14943764db98a4e088c0e24db7852600fc17f4db5950205e45104a8d94ae0d0c54640e1808603826d9c5fd0bf2134a6d8c37d0d93001c364870d0c15355e11180d88c431ce43104d099a620492376c5f90bee10bc2cd466d8cda355c15f467787b20b1a304c6770c121bb46844daf8086002a163c299058d36566ca80e8819b03340054d919b2211ea6c6c47b1b220e7a2e9c47b1b1a174a6d6c47b0bae36366c686da84b309640d381869b57146424f45158bfa0dbc28a498f9316263c1454da9855a11341984da78bfa145215ac44708920ad2677c49b19de05326d2c4f909d1368e14b82b29b430a5c15a4d9f8532002a6cec5230385366e24e800a9b33187c3734d978c321cca6cac47b0c9a1d1436e4d93886e11641f7837508f60e6c6c8c6dd1b1f1d1436746e38c3a1b8c23d4d8d8e9a1d2a31bc73b0c6d362e4c2898305151a060d6823702c5193e0888d7d09220a2a0e7c0e9039e193c39a86809b13147c24f4d87846e06b414544098132102404f4d71852e35c26c2c29b001510262048d7c9a2f0bfc68b814e9b0700040a74d81852e002a6bfc111081a031a6bec111018d3516293849e8ccb35143324d7b8d6a1b1a6bcc0670d4618ae394862a9aef17642b346858e9a1a12161c2990585175e2f785d69aeb1d14326468f8bea140c13587170e321a3a6b9c5f10bea132a6b8c3ab07111cf6394873c9adf0a5c16e82c29adb148c24f46bd8e9a1af237fc7390dfd35ae302814c9ad334c409046eb8dd6126a31dc70d0c75359e24a8289050e022a6b2cd4f05791a9636c86a48c0f181c0034d639a2e054230ac66d06fa18543664d61807a05dc0a84d5f9a4e198a33dc6150cf5357633c8611800e183e308860e9ab718543364d598cda0b046abc6150d4d355614a8d488c531cec3144d5385220d146854d51852217f42fd84b5096e0b2409382bd0242353e35286d90cd5353628c85409a9717f42fb84ec9a930b041be8d478d42351639d86c48d6b1ca435a4d438556350634b86010bff17fc0034d3f802e047269ec013023934ee14a83971a5d198630a866086f70a541bd4d399a4e19ca361cd0f0d8534060038d0102391b2e36c86ca9a6f1c343644d3585ba12d2699c179029934c624d86650e761baa697c37b0c1b1b2430686ee9a5b0c140054d2b82fe0492694c12f02451bbe377849a9a4f1ce432d46238e72188a692c2931a25348e67686b49a4317ec2fc83ad0a81347e00386b50e52181a68ec29d07560ad268dc293061e33d468cc29300820c02685ccf5060522b62fe85f91a1622b268bc6790d6f1b6435b4d1585260c4c689ccf50601181633a86050cca048267accf50d69344667e86b29a1f1ce434b4d0d8bf617dc1eb855e9a1717f42fc84c5098e2352456c8ad098222aa684c2930935341e0ec85429a0b046c681c0071a03196c39c85fe99ef010467b4cff8dd633f639d86a099f7126c677815099f31ca433b4cf799d6054267ac60919e71bb424d4cf18abe07bc1f14cef8cee33b639486ec99d70494674c67519cf1cec3324ce582f22782671c29105262922670c17914f50dde14a837699bf0d8c0d084a70a0533761438283028d) (ReplayFast.packedGroup 6 0xff407a40e5820e073203dc0bf0bf217dc2fe894f045e111408385ed092a122c143827d11d20394329861d0e9216d425f807a833f1d1c058c619016103d608381ff039902fe2fb85fd008e23ba058c6d10739024e25f849509160a1c13e804700f705a419a86e902d901d603a86170c9a17dc2fe85f9129e08bc222810701c901de08380e880eb17dc2fe81070bf62534321807510d20ff40ff80be80eb17dc2fe807511be01dc47481d913c501de2fb85fd092a0a24143807710b6031404740778bee17ec2fe894d016224f41f986dd0cae17e44a78445020e17b407a826503ee024c05680c5111e118423d80fb00f601dc4ae40f58e6217dc2fe85fb129a02c449e83f30dba195c2fc894f088a041c2f688e9018a15cc2a68093015a223c230847b0fba03d403d895c816317dc2fe807511be1cc434685f9129e08bc08385fb129a17b424a8289050e02bc058888f012607dc124826b11d2031404a808f126a216c1fb819f0aee01e645184a110a901d634686570c8617e42fb85fd129e08bc08385fb129a17b424a8289050e14bc0fd895910d2073c23983f307f624f44898973015e02c44478093049209ac07d805b0116216c03c85fd0bee12441418267033e01d445180fb0056223c0578d7c80f317dc2fe85fb129a073c1fd891307e624f4239864312b221a40fd868d0cae17e44a7822f020e17b44bf80af0162223c049824904d603ec0cf8079114600ac4ae47dd8dba195c2fc85f70bfa253c22281070bf625342f6849505120a1c2a68093015a223c230847b01ea016c03b808b10b5073e2fb85fb0bfa25340fd85f9129e14bc2f687310aee190c4ac8869039e17e42fb85fd129e17ec4a6852f0fba25ce34f89e28fbb12842fb85fb0bfa25340e380e3092a0a241438283018a023c42d804d02da1f7424a849105e60ab404f41cf894217dc2fd85fd129a07ec2fc894f0a5e08bc2228287050625fc0e780c512ba052409d88a292b307ec08383fd017d24fe2918560924b17ec2fc83a911e3146c2a048ef904e002a23bc10908ed025e49a809711bd23a62fc85f70bfa253c2fd894d0a5a14bc49a809511bd239e0be8a268d071d3434148e599c2287a471ca1302f229423eec1490fb91cce253873290cb2934530834314f51f762fe85f70fba128c43247dd8bfa17dc3ee891291870e3404d4631918636ca30dc61b0c61236e2da87490c3a194c07248c3892a122c0058047066122e638886558e9a1952458c5fd0bf20a1c13e816309a91806300865a8e4f1cec39348798bfa17e4269887902d9226e4498015133d224e50482a88c0318041f4460b8c16001a05bc0c5016d1c565278a6f078e2a12374c5fd0bf217dc3748715129d1a7e2fd85f90d3d21e62fc85f710f213042628141118d21e62fe85f90bee253c0a086e890cb12a44514855850e0a0c0a447df94860c4c53447dd894a226a399c02112e11c5e2fd85f90bee25442a6893e8e2b131446346e98bfa17dc26084c711851aa617682b08d3f1474683416d850e17dc6d985f9125217f4492827d02da22e426189cc8d3704b450f467199fe126a0e7c107039d19be1fe80c28aeb282415543e98dd2126a19cc49b1a460bfa159c69b0231039e0838445045e16d43a4861d0ca6039a134c61b0e2d0676143827d02c5030638c86ac812717f42fd85f90bee17b447988ef11e20304471836307f6128c0498865021207fc13488b1033a130c28287150c32191415980c285a7187c33842b38bee024c43280c111c6006400f8d2110a9024e049828704fa05b416982b30bee17f447785fb11e2024c2fc88f31162130c541852f07d10b4e2fe85fb018212d42fb85fd11de17ec47880c111c6128c04985f911e612542458a7909822394169833887d3025446d42d3876e0ace2fb80c10fbe0acc2fb88e70916125404985f70bf223cc2fe88ef0182238c16983e888f317f42fd84b485a713041508a3a818317dc16988e50182006424a8289050e023c2ba885485a70b4c049866f1506125424584790bf617e433fc51d0a8119be04985f70bf623c42fc88f3092a122c29688e708f30ab419c40c18bee17ec47885fd11de0a1c14180c10942129444981490bee17f447785fb11e2030425288930052215423c88e50aeb17dc2fe88ef0bf223cc2608093050e09f44cf804f02d222c223cc5f701261f7c24a848b066a011c0054477810618bc30c864501850b4e2fb85fd11de17e416988f2818317dc2fc88f30bfa23bc06082d3898622c4134c09302830a1c13e816c8183024c2fb85fb11e217f447785f911e617b44b98a7905da0b4c23b87150c321ccc13480c111ce14b41fb8576818317dc2fd88f1012625cc1348a7905ca0bb42fe88ef05a611dc38a86190cde28ec52782c90fba0e3406083f307fa219401588930282005c15f82a91a1e1a7a134c1fd03fe224c01588648183024c4b98a7905da17dc2fe88ef05a611dc38a86190e6619144ac85fb11e217e447985ed0aee15d4297826911b603046af4477812617dc2fe88ef0bda1254245850506c20fa619c88e485a706840d1889300522152134c0a30a8e024c2fb8491090629e41728a4f07d20f3c47441cd81861aa43214093839a12fc2fb85fb11e217f447785f911e617b4248848b0906134c33f826908ee11e41f983f707f60ff447488e711c6)) (q (ReplayFast.packedGroup 6 0xa446b281248c9f193c35146578e521c22329c7390cb60462307c0070c1e19aa327c7290e1213aa326c49b000e183c378464b95160f3c4f04649925e233c270892a8c8f05bc27945b58bfa17ec2fc85b48c8b03f405c464385220b04320c0070d421cec30146338c1a0df2318c5c909d518be07e80708c3f35740a8461d8e761c1a30ccd590249185e5478a75124a290a2dac94b114212a448845b38b1e1634013456595020d0c527452f80820ce2296c609029d140e0208d1689b722ac26f88a8897b17dc45e849505ea122c19a85fd116622ec45484e108ed11e64d0815f150111de4d0831b150111ce27284e3003d11861498cf48883214442b80631085107624d8cff05790b5e0b685fd0bf2246426f88b30986246a144c5ef0c82192c3a686950e961b4c37385d5083a0cf423d41a18bea0684253850484cf11b41f0426583d6071412a80b2849308fc2e1422b86d2112424c41f78bea140a079c22f0b6503c623e8481066903a6083822b009603a2063c51b053a0eb41c440af82f22992013c0270086099204ac1750d1d024e3368122804f17e42fb85fb12a2007c1438283004e024c04a8461138a128c2528915114a0b7c0a440958bf217dc049882f03ee18c44e34093804e17e42fb85fb0512125424882870506025404982e5011a217407880c701e602bc05688f30aca1c5c4bb8073134903ce013809501260b9414485f70bf21254143808d10ba09d4239889081e317dc2fc8495050e0a24013809501260b94046885d05ba0a0c43580f104ce00740a288a481e3009c33b85f70bf212541438289004e025404982e5011a2174241827502060922049c5f90bee17ec4a8801f0126129466e88a4812717e42fb82870506281c049897102921a6c4524093812a009c2fc85fd092a122c143827d05be367c023809302c60cc426d8a78812b009c15b85f90bee17ec4a8801f122a0d8c25183fb08ee0b5c35687190c8e11e44ab809510d607fc06140958bee17e407888e1003e17ec4a88915094611dc23c895712e20d8c1fd8027056e0b5c35587350dbe17b4144848304ea031404a80910206277c49b8885112203cc220847a81e311dc00f85f90bee17ec4a88915094611e44b889570d3e29f4503836307f6009c15b82d70d5a1c6432386af0dca1a442f68289092a120c143827503f6072c061886b018a040c4ef889101e2022c13581a310b911de2fc85f7122a17ec2fe8289092a0a1c1418019011a217401088a5096a0522230c2dd08f10ff6698812287e71bcc24d439d8a420fca133c9690d3e25d42fc85f70922122c4b683b9072e24da0fbc5f90bee20bc1ce418f8a423432013c5f70bf212541438289004e023442e81f70bfa17ec1418145096d009e2fc85f70bf6254400f8019004e128c2528915114a099c015802910d621740ff83fd06ce063c23b439d8126002a0c7c01f0bee17e42fd8951004e128c48a84a5114a00a442e8367005621ac1fe81ff0212125424884a105de099c00c882f0186191439a862f0102063c005809b019209261248930831f17e42fb828704fa0ab4494804f02c6231a013c5f90bee17ec4a88027073a009c23085f70bf2359c42e810b0032063c37286490bf6254425e88a5005619bc43544bd824e23aa0c7c5f70bf2359c42e8027097a099c00f85ed0e36140c26e818e897b17e42fb801f05121254143836701162172133c01f0bf217dc0d081a3114a00a442e40278bf217dc01384bd04cd063e1438275031d12f605d84bc804f009c25ecd67005d009e2fc85f7090609d414481031122041400f891506c600642fe85fb0bda118425e802710ba068c29680810c661b9438d852f097e370a297c9ad0bf217dc0a088c702b2271a296c5f90bee0a1c13a847380ba061c46c44618bf217dc41789c5149a002c0238472831f063c230447394c20d1449844618bf217dc498801f11b2138c2fc85f7126217f446c84f300c2272a1fbc71b0dca18ca1f9c5fb0bee157a1e6c5170abd0e760fe81ff114a00ac4354267818a21aa132c5f90bee20bc005424980be22420fbc01f0bf217dc24a8491050e0a0c0a482f1114a1ccc48a41cf82b2281a0e6c29905be0ac207ac445045e236a072c28f1451033e28b849e817f0b7c01940978c3e196203dc2df006101e600f85fb0bee2414252889880eb0b7c017401f8d3e17dc2fe801f110601d42fc894f104e002c06680cf120225142c6859f152101d62fb85fd003e220c2fc894f0bf62534296852f012d007e2fc85f70bfa253c2fd894d092a0a24143828304fa09d403a80a300f6023c327885b10d2007c0b6804d12ba0074451869f134614bc46f868109b61ba44cf401f8bee17ec2fe894d050e09d413e828300ea028c03d864f10d207fc1fe84950512023c42d80bf0bf2253c117844500f214b449a8da91226007c072407981ea125405f848b066a12fc2fb85fb0bfa2534143827504fa0a0c03a80a300f6193c43481ff07fa0a24047885b0bf2253c2f689751b7a007403c40f5892a02fc2458331066a12fc2fb85fb0bfa2534143827504fa0a0c03a80a300f6193c43481ff07fa0a24047885b0bf2253c1178445020e17b424884830a5624942da87430c2e1b7439885730a8e0f9449e83cb079a266c4b6807d08f501ee2fc85f70bfa253c11784450bf6253400c807b10d2) (ReplayFast.packedGroup 6 0x236418782f712ae0aba503c15900820a4c164897f0dd6126c6798cfd0d9633e437a8a07149b2364504c2f706f9281e15d833918a124364d28891140e2434162433985260c4c19c490d85260b2417282dd15722fc4504890c940f010414981590dd633cc3938cf9029a05bc27a85c71106155a4f1c4030b01277e208837c92271adc36582ff061e244c15749d790b616c44e3cd930e2526b610880d8934b010414983c70e522fcc24d86970d6e23a4628897f8a4e25de14b849e9123137425f88910d1125d61648969871a368a448c52700820a4c4b486eb093633cc1f48ce70e4e1adc3658cf90dea349c34981bf11220f1c58e88858a4e22124b9c21112db076c0e241bf825e05646948117029e076c0e38211037d25a64b4896d05261bac24d87270d9622424b8c9131b4525b62938293078e126c67986b719f21bd43498b568e3f1c7c45449698526126c36586eb0e4e1ca444846938082057c18d869308220c024aec17702992566062803292af0e341bb494f859e0afa349c14f099e0844349494d861e25261c68da0928b0c6c1898b4a848b089c122493d861e244c6d049378626263a49ac111021a02d44eb4931914a126a497c34505fe3444160492b85623684164838d12530afc48dcd4706f1245607e806892270e341bc421d843a0884145490f876a3682486c31300220a9a485c15911dd241616482be9203057c593474f859a0afa343c1d9115117462ab84758b8e13d2122c5570aaa17bc122856f042e1a14343868b0e9e11d42e848fb872e2c6a479c15f163923be09d88eb801e0462474c313002e0aac1ba830091cf004c5b848e19af634622ffc6070bfe33e4693814f023a1c66108871891bf189c33c48db8026005c5a345b98a3216e42d048d9829a133442ac16f10a9233e0098118851315ac37587270aa9030e14480c2918f0e5c1bc44ff89fe055426647518dc61d42455c2c9058922462938890904f18bc395816f0422054236cc15f0636133a344c29509361b2c37587270d12149c1118db903b6209c36c48a98a4e088c0e148a58d960de2451c2ff11430b2444fc30f056122663018cfd057d223e18d82fe8d130a5434485270dd6126c39386cb111e22461118db903b61b62447c527078e3184442c299093d1a26344888383b636e2435c5c70aa11d160ed87398a4e0712344c15900820a54375849b19e60fa439386cb19f21bd4693814d029e05bc10886890e7215542b5874b18e6149c39dc1d903851ce60ac8041052a33cc67c814f04220f1c39485270386071c348801316611ca61dd82c68e43149c0e14689852a31c429386890e951c7e0e3811c8d130f1c1e58c5f17c61a2438cc1c703851c3635b83028e030d1416046e58a0209a613486de8db3155c1be85c70822168a344c117023a049c00b800f18ae2b3c06280be8c2b0a5430a428988c60a2207ac10701e917ce02386e48a070a4c28140f38be203ca2eac2071b0d0a9614782a485570a3c15545778be615da2e8c5ef0ba915ce2f785d085530a3c15442a7851e0a9a282c5f30ae50aee14882ba857f0a4415f40838216020a03fc10b00fd04262fa85048187042406145b18be216c22d7c5f10b5d0bfe14982fe86030a4c18042fd85260bf217dc29305f50c0e14983028a0317d428040078d12001a31fc6890c7d18f636c863c8c4f1b6431346c18e321b0235dc7190d751b563a286d48d0f1d1434346f78e1a1c8237ac7290e01189639486248de31cec37b46e78e721c7a370c7390de9126e378849a88f71b9c23d46df8dc211ea36ec6df08f51b6e36e847a8c271b6c23d40078c26001a301c603000d0de614a837886fb0a541be40f7820a03da07cc10501f10206085808085830a4416040fb820a03ea0d0c363034109262fc824890d317d46e142b5852e0ad242ec3691b51023e089808e8113044c04440878226021a046c11301190ac614b82b08117044c045430985360c22081c10d0205144e2fe85128a2317f4288450f8bfa143a1c3c29d070d0e1614e838490b717d466f42af852e0aba162c29905890e2614e838887170a741c5430785360c1a186c29b06190c2e14d830a8b8b17e42e245858bf616122f5c5f70bd5160e2fd85828b0317ec2c0457f8bf615fa2f4c5f70bd1179e2fb85e68b8717e42e145c18bf217022dfc5f90b7d16f62fc85bc8d530a5c35446938b4a1682135c26b08f63664349485589ee13c2428c15f163120be18d8b18904f0eec1e382c717e51f7632986628e9b1b3c08c474b8aae0df42e384110e691d1e062874381fa02ca345c68b04d51a5613586950d251cfe07e806a8e6b167c2d284cb09ee13ba399cbd50e5703f4070462f808618ba384c291078e1caa0c8c49b19da1c220c5c18b04e20642398c03f1aa519f6388874d0cf91cae20b8d488ac317ec2fb84910906158238dc2910ce11c5e28f859a8c5b1b643164707802e1a422b0c52319e21582379ca5109f2293a374c56b0aa91b96216830c8da71c3439546a18e1a1cfa34fc6a10d3e2942368c5fd0bf2233426188d08d5f05dc47346ad85220b04355ccfd0ce91a861a4834b14911a7e1a28a648d371cec35082bd85220af2348c60102391a362fd85f7003e2524252889e8cdf17f42fc801f1286162c47d466d8cae1a8a30cc2910c31196e2fc85f7121e242c2c4890c8cb3))) (q (q (ReplayFast.packedGroup 6 0x2aa0c0c3130d6e0c0434b83bb06ea0b0c16482a482f704cc06082b500820a4c2c381590dd6126c67983e90e4e1adc67c86f51a4e05340a78d7302f205d40b8821102f60c0426784110b4a089c2cf85c70302155c0ee811f042e04643428017147a1a2a0c0c1330526126c35b804119e6056467c814d02f21a5c06082b507760f1c47482c718f105ee0ac804102660a4c6798cf9029a05e406082b5128904ce06082b500820a4c2c3813317fa27944f38bf106260ce4375849b19e60d1c19e87270d6e1b2c67c86f505aa0c045e8841307960de41c783970dba1b8c6cb874902f613e426f85570aa2077c2bb417b899a13240ae85b08267030415a804105260564099849b19e61adc67c86f5029a24f4189831b165d04ce0ac84bf00820a4c51286891446316c2508313030205ec0a6813307d105ee00b83130cf219cc34b86b71a4e1bfc15582a702f60bfa0c0c01706260564020814f0a0619e433986970d6e349c37f82ab054e05ee1808119099a0e3c1c9835910b6105413441338482005c6938d0f0dfe047408c82a7099a08940fc819506c61a3a060c2b5018205ec0c081fd0266091427f454f8352062227fc17900820a4c375849b19ce1adc17f83430e8a13fa099c1fd02f20f1c1e5813309ff0104149849b19e61adc67c82ff060205441a4841104221ccc5bf44fb80820a4c27c86eb093633cc30e86b719f21bd4273830102a213242e38411042216942cf4133878e27d44f883c5077e05e414f830f027a306c3548abd0263010414986eb19e635a46738cf9026205340ae8132827b0a4c3758cf30de2187467c86f5027912b633d814c88870b7c6d1435385b20b120fec1fd02f2010414986eb093633cc30e87270d6e33e437a81510422091417f8301069210441fc84f909be155c0f1893506a50fe626484e70b4a171c2cf435397b61cac5c2424582f201041498cf319f2053424d86cb0dd618742628a0909d107f61dd817900820a4c375849b19e6339c30e86b719f205340aa815d1ade0f141df81fd0bea13e427d84c5140a0d4c18041fd89ce153c092418182f6161c0c08c1f078e0a4c24d86cb06fa030e1e382930dd633f41608345170e126c36582bf19e633e43938ce70c6e282c02084110826209c5ee81e3015204942ab855502460de41fc802302ea07f406141818e5205ec49a829319e61bd467c86eb0e4e01042c38c411b72076c593815f06361b640a784ff048905ee02082930b0e0564375849b19e60fa467e86cb19f21bd4693814d029e05e40ba817103020c44221817b094212b415f82c105920d6444f84cd099e07dc11387110d0a085a256cae105da25c2221c159052606040208cf319f205340bc817702de0f1c1e58baf0c5e2faa188c12d11d5060649a817b82b201041498cf319f205340bc83e91a4e1bac6738527037e239c38f417382fa0532060c2b5008206045fe80c117e60d0c149849b0d6e20bc17f40c1856a06045fe8311056e0a7c060893517f1030602082b517fa0a4c24d86b7095a1b2c67986f519f21bac30e86f113ce279427c817b088605cc09e815502ba0bfc180833d08260302256c415068e0c0a221c56d09560fd41bc4311856e279c4f2829f05260eec1df83cb078a2f446b78bf90dd6126c67986f10c3a1adc67c86f505aa04f627c817302f605540ae813c85ab010417f8301069210444138b7a827b0c5c09e417b82f6173c273417389f201040a7814d0996133412081730886089c09ec311018309ac36f856f018212ac256813d05a90aee14b8dae83031d2c0ac804105262934375849b19e633f435b86cb19f21bd40a7814d048228bc250890518c60df415d82ff099a24bc19d819703ee19f40c042bb913e0bdc16482ba94fb0d0c1604a7586860aea526c74b126a28be0ac8041052633cc67c814d0dea126c35b84bf0d122416482893d85fe138c26649058526126c365893c9123003c308474b878e056414b804105261ca46318cf319f205340be8daf17210d4e209835302491d160f18124856b2244482897f056a01041498cf319f2054410882930dd6339c2e8c74502490ad615a874b02be28bc0b782930dd6220c2e84a2f87760f1c1638b1c8e97010451781e30d7a078c1e5816f00820a4c375849b19e61c9c365861119f21bd43a582111b0528be15a8041052633bc0bb816f052633cc67c86f511b20c4c5e9862f16f9269668883028ba31c9c2e8493585ba0b12489c17702491af6675814c82670c5c1888353024a048c0ba813304d50d4e0f081dd04d50ad6020829302b21bac24d8cf307d21c9c34b86b719f21bd4693814d056a05bc27a85c70aae047c08b81c711510ad60ac88d906220c5c020814d02ee053c1088d7309ba0eec1e383bf07960f1447482b50e522e745178be50c261af41a9830308221caa15ac15911b20c3c15a82b091b3010446c42b582b201040a6816f029e084417482e71a9613d427885df09ee132c2d285270569243636086de856b35bc2d082b5126a1262482c04105262694486891317e624145f88a078dd6126c67e82a38d960de430882a3057d241648689a512262fcc50389051b460e341498930940f0a4c33849578ce20afa489c0410526056448986eb093633cc67e86cb19f21bd4526833905823142489ca0702b20104149849b19e61b2c67c86f51226) (ReplayFast.packedGroup 6 0x19224ebc1791a1126ee0bc812491ab105c1be46338526105c31944df89be23522a9c5530da61bba297c2930a5d26c602082fe88eb11d4363499b852a2606306837692e3005c08c496d8dd61bc4258469b85fe1a6c359496786920d0c4dd496582fa05e44d844db8bfa17dc26d494582f233ba49ec15713fd241620882110b3d235e2c48cf30d6a234e0208302919711cc2fe85fb0bee234c26f88d6917b298452482cb146d22ee52b8a45059629fa457c4df1195136e27084db115d138623985fd0bee22ec27088bc920300e40a648eb82ae0fcc33088ce91d301146c24205840a160a473c1a90115238616d8da291b3190415e48a3859212e21a3c041052633cc67c86b50cae0d1a44fc07100d6216e0d4808e90a31b2c1be482f86860bfa413c0bb00650d1e1a3814c8e9735740a7452d8082057c296474983c6048a39ac29d1b5d19ce14e86728e3f08dc0d2828a83bf0a4c0ef46258b46167422586248d27266c4cc828a8cfb0e5c29d45378ad614da2e8c36b1b4d13fe2b484ba895b1b4c33443f9824e076c09143ed818a00ba1e2c3c7057d08a635a830080af057c02b417187760b0a09ec4ad0d7103060b8829319e6195c35a8cf9018208a4020871f029a057c09e834785fe1314274413d86862c72060c0c1045205c4020829319e61bac67c86b50dea195c393813d05fe3464208834702a208441fc84df0a4a09141dd84fe868f0a4c67986b500821bd40bc8692827b04f40b882930dd6339c060822906262fc40bc86770e8a2f4a09ec17105261bac6738cf319f208a4020871f02a2084409e84fb126a17445fc413d82e20a4c6798cf900821c7c0a6815f0cae131427484e7068e17bc49a8229164608a406089851302260c14f8171056e04f41f68353078a0e8c33e471f82e20a4c67986f50d6a08a40208179105e1a4e428893c8c1319ec38740c1845203045fb8229018205c40bc80410c1205340af8b20845305c41148041052633cc35a81590dea33e40a6893d06260c6c0bc8b2e84531a4c0b88229052633cc35a86f509361a940ac804119f21c7c0a6473387560e1a38fc04102b224f418d817916620d0c1818411048a0eec53e42298d2605c4020829319e61ad40ac86f519f2053449e830f02f20fa469389350452242c1d5852507120e1c1b182af083e0f444b3896505b219f2114ca1f143a08a2349c04102e20a4c67986b502b21bd467c814d127a0c6c0bc80c116691a2e1768da28d1305bc0a841df9156077a1e2c52507120e1c1e883c48cfb0f1424c83d5048919ce292849e8b8b168c2cd82350b89189611c85c48b0308142c045cf852633cc67c86f50c490ace15982a6845f0d14117447599f2053a117c8a3057905c60b88041052633cc24d86b50d2e173c1898301082219cc292822f07120e341558015164d08be020822f0b9e19cc1498cf30d6a0c4c180841111061bac3938ce7048a0eec23a45cf82e225fc607829319e633e437a85cf163519ce1498cf30dea33e40b880c11872189659085cf82be0c6c46c455182de18ba299c3bb057d11d6092855708c305bc23a42d5826a048a117c171045d0ad61d38388845f03045fb8525052633cc35a8cf90dea1a4c58c42298a4a0eac1c38389055e0f4416c83c482e301042c3815902e2005c189829319e6126c1f486b50dea1a5c6938301099e133415382ab023a046421b82290a66275a0dfc3ab1b4505c61498601018206fc16a815900820a4c2a3846119e6189467c86b50dea053c0a6824102e208bc2a882b5169515de1dd8411048915be2178525071115460ac80410a4a34741878301099a104427b8389055a0e841d484b9096a140e106858088c3030416a852502b20104149846118b633cc3758cf90dea1c9c0a7814d042205bc21782450e6a0eec2e384ff92da155a230c52505260eac67986b507121044212cd19082b0c3c6d042d582b201041498cf307d2189467c86b50dea349c0a7814d048225fc62a8171045e2d120dfc293037e149467986eb07d233e46738d27056a0b54209c42f082508be0ac80410636004c02c80570db2233c17f84cd020e08bc1ae812f02561a3a209c5251ae10f1620f842509310ad6292829319e61bd467c81590082053c0a6816f042213c427b84cb0b4a10bc2d041bf80820a4c0608cf319f20fa469386eb19ce1bd435a82b5078a149c0df869316d10f16149815919e633e437a88d906362cd21c9c2e505890e3e16e82b086c70b7c16242b5852633cc37583e90a4e33e46738d2705690cf637f83e885ab010462d81bf19250ad6060804118da06fc66a42458a4a0e2a0fec059029e038c10880dc83f323841be41e1802a004454b41df9a820a9a0eec6a50581065602082930c99060623082fe82f7189c02c415d8d4a0afa0aac00f153504ce31686788263160425b40c3871a0dea060c131018204cc0bd8587056a030c0bc818100820a4c375849b19e6187439386b719f21bd418082ff029a0544208815502be057410883f90bea137c2ab81e103ba085c34289810d1506061dd82c709fd04c60998587056a03040bd80c3048a0c4c4f589ef02f20eec1e383bf078a301409e8c0b05860b940988aba818701041498c0f06261bac24d8cf30c6e1adc67c83010822030c60f8181032a24040a6419582de05dc5c38043104e01c45ee80ef03c6)) (q (ReplayFast.packedGroup 6 0x24fa1c1c6af13950e060b78041052617e42fb83f3093619ec35b8151120a0c0a17dc5f90bee0fcc377867b1a6e0544482837c812322ac048418f939a05640af8984812301dc2fb85f90122104438b818e81870cd406141ff8686060203bc4a100ee0b244588495091622ec0cec3350561063e67184a3003e01dc16484a1031e22ec5498da30ad615241c686ef152234dc492837914ed063e29385f9012210442fb859a81870b2415888bc812322c40488a6305920b144588a4f1a3622fa048c4a300ee0b242fe85f9050e0a0c13e82750122208437783e91a6e1bfc26484cb061e0ac40ce815f126e1284164830f056217f42fc8943117a28dc150893305860eec1bf80c314bd0246164818f061e131c15881ff012228da0ffc293062601041f9849b0cf61adc0a683030c0211cc51f419d94d60c4c522418f83f601dc53582c911621254245818f065e368c1c6819d14ce225449286ef13ca297a0cec38d0bf617dc2b58a690a3e157c1dd83ab1336297a0c7c07714d6128c16484a10bfa17ec2fc87f5123e1bbc1588d37117a28dc16183bb0186297c292818f06fe15043468a68818717ec2fc837713de0e346a68a6680ef0b2445885fd0bf617e42f684950916120c2c380c3003e152c2da858b0b1216a42d585a700ee06741fd81ff065e1fd448f88f50866126c06880d70d6e21f4445846707020bec4788a6685f7041c69282fb00760d646ca43818bfa125424588b1065e1fd41f48d0f0906247c219801f0bf617dc1c68381113a157c48e8549148629a415580011a4907fe44a8da303fe126c35b83831a32299a1c1c89509361adc3778d37071a0a7c492838307760ddc68c8a5e8707007c2fe85fb0bee24e42a483cd06f6185a0ffc5870916120c219892514ce07ee0208d24833b22c42fe85fb092a122c2418941124210cc0df832e80ef152c2da80c30bfa17ec2638077033a230203bc2c901860c3c2da82b1003e01dc23181fb003e28dc14988d683f7152c1898091863a265a03bc54b05920c3c2da82b103f60fec1af85a90bda1b6c0488d7500ed07ee4a9831312a901de245858709060b24061854b003e16d42c485a90b5607ec21985a7094217ec2fc8077062622f4533851b0a82227416140778916120c219801f0bfa17ec2fc85f7146e290418d851b0a8201dc44e855f10fe15243ef41fb861e17f444082b100ee0c7418d8a368123152c2da85a907f617b41af86130caa1b8c18785a70186007c2c48587059217f4248848b090602440fd84330cde0ac406587df111a17342a480f71272028c1f241fb853a0334187854b0b6a169c061801f0b12162c2c382c90bfa17ec2fc866f05621f7c2a488f9070622742a088f705422902048c7370b0e122c24185470a0a07fc0fd809108660a7451440918bfa219c04888dc8b6b030c16488fd0b69152e06188b10bfa17e45318689104620ac4a184170b6629bc47f854b14522a122a5c5f90bf617f44a5801f116215ac2a58a8311da146c0dc8542905717e42fd85fd01861a244a5801f0b0e22c42458483086620ac542856b0a922a0c49d851b113a1502415c48b090610cc16488b10bf617dc0c78521149e157c165889d1b4628ea344c8b114c6030c29a801e8c8f0eec1be4535808216242c58293116217f42fb83f319e619ec4f381510c8e2a02061c0c3059214d4458882b0d120c3c45f82c5149d22fe16488b105962542344c29309361adc1f9867b008222c40c08689058a1592415c4a309f2130c2d384c1118a16244158587116217ec24a848b09060a1c13e8165117e22d419789250865231645885fb0bee0a1c13e8165118920ae50e8a888a6b030c14984a30b0e0b2445885fb0bf2125424584831056288c27c84c5124e0cbc6d185350866251c20b83f319e629c433d86b50d1114d61c68495091622c42fc85fb124e0cbc149892507e60fa467986e70cf61ad429a8a890d1317f42fb80411a3216cc34484f29447128c06182c9116217ec2fc849509160cd44cf8927062a25461588a3a905717ec2fc882b0bee25444588a23144a28a454285c9143a2a02514c521093d28962c388b10bf617e4245848314de10cc20b894694470a4c27c8a23067b0cf42674a23861e0c4c1588a3f143b0a4c49ec3f30cf618062fe85f70082191c0a641418dce0fa2061c4a3094e22c42fd85f9092a122c53180c3146e0cbc1478141124e131430041419162298c2fd84c30982050445a40c39162298c1648495091624f426080c3066a05b249ec8b114c6128c16485fb0bf220a41f486ff05620c3c49e84ce818722c453185890b4e2254533892514be1bbc69b80c31b4524f649e899692e304bc09042b3802e0aca300c9ff0c0225c24f2cd3706f5240e02089e491fb128466e489d8916120c1bf8432827b010409e48979ab61bf217fc1db038e070209ec13d05fd225614a829314be2494533468d8ad6299a03cc89500f216cc34648958bfa17ec2fc88950b66162447f8903094a225a44ac5f90cde23f4252889d0b16225247ec5fb0bf2251c2c588fc9417246c1604a0994f60b2c5284a058bfa17dc143827509da062220ec2cb083927d635282bc93e30b2c51449ef872e0dda1dcc3b9014127ae0bc812093cf010467c86b502a211cc18149e58e1a0542465cd930db51c3638686788c93232c2fe85fb0bee) (q (ReplayFast.packedGroup 6 0x1b0c1bd4483821e044404d44778a520e1a11cc4d509ae08e4239c4510b81118e35286fa882b0dbc28743a78526342a1cecce719fa0afc2a681228707149c0e042fb8806160a172c46d04ba15742f442b386520c22145c1b7011d0a1e09a84b1112e048a141c15f00ae237c480427d881e161213ac507049e0984276424f8a0e13c2115c449089a0e2210ec3a7013e026c1048d7c83f7141c26b401f803e1c7a0e7c01f0439064600f822a831f007c2ea418d803e12620c4c01f051505a6218830c82cb0c3c184413d832213aa061c2ab0d2e1c8a00fc19d003d024636587228053057c480402788ce093c2e9401f805204f40218d6702ca352c143827d116205a400f8275031a009c4bd89cb02be120a013c8b1092a122c19a801f004e02440614165850e09f44588169092a122c19a801f004e09d418d897b1a960634061847708e622b42fe8473115d00a66cf8028827b22c424a848b003e0cd443c40938c36194200fc8b1003e2a1c04986ed14dd024e6a5801f11622a1c049802711622a045108293008205e417d40938e5200a200fc5fb0bfa007c25b8287096a00a41728283028901e609a8120803f009c00f85b300820a4c6798cf9029e22c40c7401f804e024c231801f0b0e00a404982c7113a105200fc02700820a4c00f8d1280ef0a4c24d86cb0c8e0b1a00fc02708c6024c1878d1d004e00a414988b1061e01dc00f8a6f1b42126c1c686cb027901de014830f039a01dc4a4816480ef01dc013828705060624108814900f106261498cf30a6a1cf42c94165804e0a1c141827d04ea0c6c349802700520a4c306813d8e520dda03bc027116229e41ce8077012707ec0134077916229e401385b30a5a2672014cd4b027a010c03b828704ea0624317806d0052073c04940298bfa17ec1438283096e12d40148144827b05940138d4b056612ac1438275030e22c42fe85f90706354446688d1149e130c09e44ab804e259c34f89ca85670a1c13a818700ee009c4588a7910ca239436882b2873b0c6c4ce416580ee059450f42b394f622c453c828704ea27140c6817d0739059601388b1144217f42fd84b5059212dc0938287050627a40a2815905da0acc507409382ca009c03b84ab00820a4c2fe85fb0bf217dc1ce88e511c612dc25a81270592024c15e86a319f21ad40a78303042210442d9859f1459024e672817901250e762fe85f9027a23420b2c077004e01042fe85fb0bee13cc43284b7096a049c16481651426238c6b5416585260d0c51389e1012705941ce8092895722c42fe85f714f2293c25584f30ac912ae2fe88b1144217dc6a884ef1b6904f609e84c111990e0e4b2838287f719ec0a7439d83b6078c1fd8a8a82cb0eec1ce864a804f281401340af80861cfa013c027142e0594057439d8bf617dc291855e804f285c01385fd0bf612ac524807714c212dc25a81270592048433586a5057e0e7431789da873b0eec1e483cf14be0e7453444ab804e124614c8dae82cb17f42fb84f2804f12445358a17137e05dc1438275030e22c453185fd0bee09f42778a65004e169c533851d13fe059424f81590f6112462fc85f70446149c2ce4463850e0a0c13e827508c60c6c4c7831308c722c42318a3a85670c4c1594483850e09d40c684da88f3005c15342a9872e0aa2231c315133d0f36149849a839f22c40e78a78865f00f40324027804e17f42fc84df11a1007e00f84c1004d0b5e6988d2a826704cc03341f9875a0e1a0cec0471b0905b6022800a818722c4143827d02d212f4368815f02fa2682048c28704fa22c40b4834908f2212403088a680ef352c0ce80770122338c458849509160cd406181f90636264a061c28704fa22c40b4816d0686030c16b416d850e09f445881690bf617e42f689a108ee256c297815f02da0cec1a088b7116a169c2d6856b0ae21d442b940c38bfa17e427c8343125a131c6798657018636920fcc8b10bfa17e43798a51124624642d3847309f62a320cec091033a07e4048819d00ee0c6c4d141f994a601042fe85f703020d0c2768a8880ef338c03b81f9065e0e0614e853c865f22c42b0871483f322c44ab8a4e833b0244458819d149e0cbc492838103f222c42fd85f707760f3438a41f99162249453785fb0bf224ac18782ad03f2150420b8519150d0e060ce832f124a338c6d1838d116229bc2b0849b0e2a2292197c19d00ee128424a849105de23244588a3b19c617ec2fc832f0a820e3444d432f9162124424584830a2e14641f08715150e10cc32d419d80ee128445885fd0bf21254248848b033a0e04492832f05de118c26284c71221118e2fe85f9120e130c48443818ac2067428e85fb0bf215041c6815919c627dc5068a03078e24c20cec51d0122338c49e85fb0bf215041c680910082338c03b819d09361a5c1c08a3f06260a921c0c5fb0bf236ea0ceccf319f20534061c8b1050e09f40b484e08123338c524809114d21bac67e86f10186352c53240c39162298c03b84f9003e12ac2a482be8123292403b80910a4617ec2fb85330abd0246671867080ef17f42fb84ed1156024424a819d116201dc67184a10916030c324816f116217f42fd85f90702159427c894b008233cc27d8cf9098e05321c0c3810c91067624a88ab05921284458848b1412067451f4077915601da1fdc5fb0bee) (ReplayFast.packedGroup 6 0x256e021806a92af010c06d4955869205f4318495383de02ca4a8c601129733a448949478422043408780d890ef043408780da90e30434087887700ba21c21f2c493090a14a41f282c68e1b1c340a64943868a0af24a0c0b506fe026a49fc28504f6058a1dcc2950526296a0ddc493021e1234088851d037614a41dc493d82ee048249dc4111a4924e60208d1f136124de18889339a721802498c3b1076a0632497c5230381096e294825504b5160620585808df31bdc37c492d8366023a10dc21b0e410dce1b98030923f0a6c14b84d509b2114c1b58330847708ec0b141af835e058a1b9c373123d1076148841c81f3092c07c41e983d207440e0492b8a3a070a328c2e709710e2629483888c271a34309865092531acc493c61d0c61249620082c484b7096c0e249238a460712490c0c50169247e0db808a923b146c1c4491b881615fa2e0c50709ae134c11e844f0b81246628d83a9070d111e22383ff08d20632488c681097124164828da2921b00ec18a83009213105c2c84907880611b42ac82c507c124166d084c1071123fe0bb817d18d91f760ac87dc91fb0a546d84269821609a2282c5f50a09236614888d8804f17bc01348f985363622073c5f101cd22b602388ac82d3011c0b448f78c06339c48948f5836a136a2cdc5b70b350be616482f88e9b04bc3a648f19a060c4229ac5170a69232646488a291db16dc26c48e58a0e12d2372c3c70dc9228e67e8ce7057a228c09048e3872e24a227fc555059213fa288c1b50a21237e1e3837891bb145c2bc854091af0f2420b83431aa923461a187088bcf11b42f348cf8a0e12e2451c1271145233613185ea919313dc274460f8c1e34aa45bc5b7116e1752462c5b70a89230636588d4917f00e458248bd82fa054245dc12d07f9214620b8d3a8ea719ac20888508e2b1d141e5871489971bfc26545d78c7602aa07dc5d701f6025c3a9455f8af2157a45bc59b04ae17aa17dc5450a82082c17d48b5802a2c8223cc15902990be6187847885570a3c39d849b00021a5c36582f9055508a611482aa916300fc32648af87b60b1a456c43106151c6e01e86110e3522ae00b873a869b24341a642a5882e2f82151c04106260a4424d8d2505460dd41524641852219043ef48a5852227c244ec017002a2c7a44dc01710cd225e0af814e912b004c01c81571a01224e01c864c911b04bc08c47dd825e1f744b8488b872e131a440c0150aeb00e4433431d863a15d243fc3c9072e246c3ef42d38522126a09fc13f05a61c7243ecd79057921e637084b090cf0a4432646cf8d9e046a38dc6790c011a6638d869890cb00041e48291140d20ae1e4882b0fbd21261658ac29057351c1be4707851e1c1a3fac12f02762b3234cc3c9058108a611486988fbf0f2415f407f80fe12ba3d8c12f025a2ab23a8c28f11251cfe2d385928e7b07bc6dc473b851e193212fc25f02051cde088810f013102360d4808c8b0b08342c2472385c60b1238fc30d09860c2238bc9df061910ae215830c8e2b19941bc470b88221aba17cc2f906f51bee00b828f00821932379c3c90bf50a96147831309361a5c15582a500020ce415c82a28ddb105c2d54091812214e2202cd7d1afe101416146e5872e192a371c7ab12d908be01f822e8c970a5449842698bea09a2282c10b0c950a0e01f8504826700f4099410580720a0a013c105004d17de1ac85f680af00e402b46d1807e24ba03fc1a300fd0466009811881eb17c407a46c3876e368a357c52907150e8617483a08d3f0114035451f8a3e35da079c44501e5152e022854a8ba7098c2e944e18522138213ec20f04f90a2e1b9828a8d1b14a40e246518a52070a124c45504910e761ce84b0896f141c25b407f86ce01fc1fb8650846708cc344c27102c5034e06280d3016519be1e782be8cb7148c0f781c0834b06940c341f7832e07da21dc43b0b5d09a61b3826910d1195e26884ec8cab141c277465183461402325c1a306ce1b92324c5c90aad191e28e873a8127043408780dc8107024c041461b9aba240230bc0450226043403444bd897a0c02034c16f00d1184e10081f28b7311242dc460d8432070a08cc1570231180601e895c8bfb11a41f145fb85220b2c4ab45f98bf225bc09789628bf304b409d8a1a8bef0fc422e847a876706bc04743af875e0ecc0c645f3829e34e408e45ed847a06940b14133826605422eac5190b6e16822e9c4710bd1173614d85f287430e846d145b587ae0b1a0f6c21f03da07122d9c4511b4116b622885bc8b570a5469745a985ba12e22cfc161119d162e01c8990805f044c088802e8ae700d42a585148acb147424f4561877602d228ac0390a29122e000848a89770b2409384ba8abb353c15e454b822604340354549808200f44de45358af2150a299c04100722652297c5a7067914b628e81c08a2b00f44bc416b838e02820b3c16704f205aa282c3450c850fae0d1836703ed0f9e1f5847f07cd13ee20083e085471a9415144e1851e0a4c63a44df808a0c2226dc51505891326201857e898f0f241bc444b8896170a245c397091506ae27684f50356369a261c2c5058e130623484c0891313e42664337882e0dea199c33709120cca231c56b08c612c2260c401032112f66bd837c89571b4c385449988920cc2245c48b0555125601e80068917))))) (q (q (q (ReplayFast.packedGroup 6 0x172052c573112e29b203ac055082221da02ec573005e0df443b4051855a0b12026c573005e123402e804d10ce26e2026c05d005e00dc0268991037626641e4805105062652028c05d132200dc1e48573005e0df430a404d80ba01a41828493090a24fc3a5804d00be014401b874b04e6029c089810f088101762b9802f021a043c15b8055082203741088075014a0a5402e82950ae600bc3088679021a043c15b8055082203741088d61130d029603480a512ca2662052c07500d2259405242738226044442186170a65029615b805508221854086810f01ba084401783b9114e05dc50c4075856e01542088615091a01d40dd89c080eb0434087841101ba26f420b822313a101360878857107a013c026887280ab15cc01780550e52125c00380550e521b34034810f022225944618a4a80ab152402a87370b16213202ac549008e10b40348113022201d42a585150ea609cc140805500e600dc089810d021e09ec14281111aae21d44268a010132055c0dc8163108e02944204281805e20fa139c42d005e0a0413d828504e623f43494055885a152c28a875300e6044c2a58515022200bc41b843111fa10b443a8211021e044408988310eaa01a42a58515005e14f4419815f00aa29b419488348a93044c086895b03760ee42a4810f0222026404d81c7071a1b244cc8a0102ae1582426c02f11f920fe47e896a8d9300bc3644753805e23f44e0449780d20a544b28a4a87c70d146db41bb92ca01a2028c96507c500be0178013009309cc140827b050a01a44b2869302220a5c087819d013626541c686ed1a8a269a017c069006e0c1424984850502044c13d828504e604446c5800d12c2259403a8a0107c61d4c1e4804900d200bc088811300ea12340dd40498226043c0288049107d123615d8068837701a44b28a01006e0f24249848502220c141f1810f1356067404d89fb055a0d1448b406980d204340878047085a355c43a829b0376127a034c069092e123419848398a520eb40ec85448c0b05dc302860081270a54326406980d222b4049461780aa20ca299c113021e0444421885f009e20c2049c0690a6628cc438810d021e355c1118035008624fc049898b136a213424a86110d7219e44b6816f0c2e0532299c533002e00544c1453380d222b414785330c991d2e41c874a9087043c088886102260444431804b106920e6089810d021e20e4437804b108520e6089810d021e0154027883887cb0f2447e406980d20f944c5469f879623f21f2c3e510e201a442688890d3d1d2e089810d021e221c436804d10811a7e01c874b0c2f055c4f643e580d20f9414a842d14710f9603488890a9626d4426803900bb187c0b7805c80d322241f2806912ba185c34f8daf13791a7e00a8039051e1d2c01c8113021a223c34f806f082205bc6b1890c90af044c08788571166012c43d4617927e0f9444488590c2d229e01c861e80d322241f2861702de01a41f28015051e222402e80390c2219e40a7888f82ae26aa02ec0390a7a017239bc42d149501a61f288890226043402280690c2f00e400a828f0c3d0f9614788890e6e0f944bc888f0c2e15cc30f488f82260434299804300d2187a1f2c28f092a0c241f2453d82a61d2a184c04706110f9635c803d12ba269c4ca853d06060d144c8849f060a148c1f2453d932a105c29e8998911308441c0887581261214086810f091a254c219485982de0172426c01313d91cde00b89828be7055c0a64483871a282a01bc30512fa0c1439b81c7006e26a424189d913a600ec089810d0026055c08e865d19f205340b7806e89070c1401b89a9008a0c142b98737038e17cc4e9403790b2120c01b830510ea27541478d43061e0c54426804713b121d639b81c7060a25944ee8295112a274a42cc3050026274a241c38d090521361828315061227622f9c013021a043c06c821102ae17ca2b0c0131a0110b6086810f085a1582425c03b111d20ee09781168ea7264400989f28d8f04946a782be8d3f04340878956860b0c14049810d022202cc0dc87368c2b04340878561808e036a182c113021a1b1c34f86c7085a04340888561021a04444b1884b050a09ec0b1830486fb104447e4305850a09cc0c386c7060a26bc1be8986888320fc426805510b10df614d8d2d00b90c163a9828504e6061c363829b0822002c182844113820df43628ce70e4e155c2e3812502f213d44e4444180ba18544cc405d82260434087883b08820174453804b10e9017602e806111111d4e5398a2b139e1d4c48946c788221214086810f091a044449f894108660ee46ab8db90086076c05a83bb12ce120c1c689510d8d25b6208896c92a30e342088951133225e41bb8665122525462088981138225440ab8a008d8f0a141398187143226bc4c383770d8e1ad44b6c83b1a31259e52d8a15137a185630a89128d1b076c108868c9297252c6b046c98d920dda44cc29111312506086810f022225024b2c10f02220eac04d48c391860dea34dc3430d35258e0ed80b292a7011c06c4871851e0a4c519484b821a04444a9484582ee35a241dc113021a212c438883b00aa210403188449077044c086810f1076018c41c4871821a043c027805f009a21b2425c83d009a21c241ec113021e212c02a883c92bb1214086810f091a002414e843301b5) (ReplayFast.packedGroup 6 0x20243b58811102e02c621f810b0161067e271850107721c4c3d28d93087504363f487e70fc61f143b087ed08ba0fbc08640cb81961e843d4879f0f2a1d6c1f8845d021b10fc271850481970a5c14c82d1077217e406587cb0f921d743e783f108ba10fc25382688197138c3f087db10122044113824103ea10fc34a85f681071fcc41188030fa61ebc27183b880d7082c2ee85de809716dc28c81b1021a01d42d0859d0bc2178c2ee84230096123c28585828097095428940218b6e23b426a836b1b560a6c14b80210b720cc2010c06b11da36ac14e80d704c611c42db84d50a3215041b58299031e0a5c2d8820b097e14ac2c382310b3201d42868509036a06dc17788cd0af602940658435009600843c487850efa1e2c3c0837507ea08b40cf402181ea1fcc40187bf0f5e1dc41ae80210105012e3da88150ed2012c3c340d78b6e14642ce80d7075101ae28c85b70a8223b426a836b1b560a6414e818f0b6206a403581b90b421674235825d0ab617ac28481d283530dac05c80b5081e06a433683a8835309742ad82050cba141c2f5418f8806039c1d4855904cd039e2248469014901ae2d885190b6e150410588ed09aa36ac035818f01cd01ae035836b05360a5c24c406b80120ea42ea823104ae01c403581a900e9063e14e829907ce100c2fe85590751039e47685b709aa0dac28c854101ce063c46e85070afa22dc22480a4831f16dc28c85410b62082c21485190b6e150447684d506d636ac14c829705de0dcc0c744298b6e0e1c26a42ef88160bba0c7c5b70a3215041078dab0b6e247c04d40e791da16dc26a836b0a3215042d8820b031e143421480e6831f11fc22f85670b05039e1d485d50bc6063a025c04b01cd117e23f845e8cdb112421480a48cbb10a40dc85d4875b09ac56c812f159505760ae82d28433109c05241d78686269453e40eb81d6086406c41d383a6075c03a409d83b20eb404e463f8a7a05f430dc9270ce90e2e290838a8c2f005458945ef890206aa2efc9110b050b0616086308bb700f423c44c3882e1cc222fc5db0bbe160c13f851287730a5c14c83b905a1092e2f78dac81f7092c07d4387836a051a168c26b070e0b441668c1a84d72aec605813517e109362f7824d08be09aa1afc35f087a130a30acbf117f20b2c5f943b98c2a0ee45684615825a04bc57945f596c6056458f45f18802100c472403b807634922f6c32d065602922f2c323014916c628c88c48b3704bc36743a98a32166a1d1c3a91239086e0ea821a83370f541d180a48107066c04145978a360c121d7c51b0b2e0eba2cac49b069607722c5c529060902ce06280b28aff076432d457383b214b20e0c1d91256070410881db1295158637480ab0a9718fc39741e1802e0782160c66d0581152635286b7045d09e607783bb017109b614a8602830f09b413c81868a7b00f445e40cd852e24ac066809e8a7305e448040878366021a29bc56b0a6e1be425843cd858a0b1c16d83dd01490416039831b0209022e0d9808a8207036c08180de854f0d0c4fa83cc82cb1a5c0b282a68843108415a4141828214e2277c3151a49013e02788ee81d30a4c18d852e810703a4025808288cf176427741e583ea047c0f2413f83420084253813e81f7119c03184e501f514ce031805f0f86239c3af451584c217a226bc4d30bda135a106cd350b5208344f18d6e896b057c01d811d0cbe197435b8cf90dea123418043f7846a01d21f5c5f50be2208a040c3eb07ee0202222c0150076350a0fcc4b9096a069c1068074820f146c0fc40f3820e111446580f289870fd41508d8c87670ba46d142558afa0292107c20f081e35f2081c25502050d9e1b683b281030d9c04044c1898223cc60e44c182b2055c5ac419f833e16c225ec8ff1729125e20b8d248927141c276448d82be1b64245c58d029d12161a181791205118614886710789116602086bc888f078c1e780a888831654230815088631794276442d8afe22bc17843b998e204ec5fe43af86fe15121c3cabd10922aea1bec46f07c10de61ea80a486a3055c009861a85ef116c1ab82f706a102c622c837507de02c436e41a389a608dc0d881628103068c0404305875600ba142c0fd01690a060ab811c84f7010401c8b3284e70d24494830284530b9c15841cf9b3607120ddc3ff07c1064620b83a6826705dc099402f805e0e1a0c7c23100e900be0178904831b00bc4984189805e111a0b8c02f0e3d044e01783ae822300bc261410f805e130200fc02f003d043601781ce81ff00bc0c840dd805e063a052c02f031901d6017818880d3122c1cb822880bb0ca46d04055882e12f2028c9690c9501360f789228093010c07f889e806f0f1c368402f8ae600bc0348037021e0444024804712ca026c1dc838d000e1b3402884c700a201740178049008615cc023806912ca0ee400386b9009a0c3c1f189c080a3014402e806912ca043c086805508220374525841704462952028c069009a044408780510135017601780490ae6011c03489650772001c3668111021e026c02682ad071a00dc52d84c706f205c45234049928e013402e802f00ea15cc14880070d7201241878877082234642b9802f0522184433c814f02ae27ea02ec10d021e26b4034804d065210b403a8573005e0a4430886790092029403a80370792)) (q (ReplayFast.packedGroup 6 0xc2419280e70619013e292841f056900761ce82c5009e0a3c149839d04c60f5c64283d917ce0f541ba83bb0516007402e828f04c6146c1c180a90ad201f405283a50b76150203ec63b0cd20a4c14782e105c631f456a82d518a50176147804f003a098c05d809c803b0e74027828f0526098c1ec8be707ae321414582c90776320c00e8ad507260b8c63e891b0ad6158437487ff07061c9405d86e10962049c016805d00b6018c47387d080bb0a4c14782630e6a2e7a00ec28f0526013c1ce826307b22f9c1eb8c8505160eec02e828f0526320c1648c8505c20dc463e891b0ad61ba41c1876d0e4a007443c405d851e013c1498b4300320e7413183d917ce0f5c642828b06ea0eec179867300fa0174143428b851e0a4c0f18c52850f013c149828f04c619cc143807312b62e7a143c04f05260a3c643839d04c60f5c642875f05ca124c098c7730b92320203ec08f125a0a2c13f813080bb0a4c1478c87190a03bc2e980ab092618f4640872d0c91013e1ce837505260a54148805d009e0cb419580e7014a115c1ed846d08de0dcc1ea8b5f050e331416282dd05be217465f891b15c615ac3ff8819105a1e441f7880b07d610dc3e8841910b61b5c3b686c100fa017c1a742878d860a4c14a839d06ea013c195832d014a0f5402e83dd17da0f6c148837305ba0b7c42e8ae3050e0d6c33f439982e6309a1adc39d06ea013c195832d014a0f54149829500ba0b7465f83db05220dcc073846d075233241ee8bed05be2b8c14383ef0ada21742958a5d14b2115c14784d10162330c2e48805103a203c412843706b636441cc43ef85260a5440c882d0b121724414865719850a1e1498295197e0b242b48c6703c60a1a027cda1076e0e7415882d905ba0b240e6805d06ea0a4c14a8291031a0f6c1b983d5085a2d7c6138ae3197e331409d856b09621fdc37186fd125a1984027876c87d70a4c14a816f09ea139466143e785260a545af8ae300e62ec202ec05d06520d4c0c48306873b0a4c147829505220e7463b8c9f0773011c159439d8b9a0e721d6c29105260a3c1d58c74873b0a3c148829318ea0dd41ce83ab0bda36821cec28f05220a4c63a846907560e221c1c0a90a9615521bac40107fe368c492828f05220a5463b85cd09c10dce66383d519510d7659d835d167e162c59a8373078e221459843738526220c14443678c9625d4230435d8526126c36586b70b162cd420b837b082e0e342124359905e344453e41cf8086073a1a8c293007e23da182c52106090bf66ad82d18cf6091a135c2df0d85027e1d6826b05fa04ec62b409b813e0b4404d414b9ad20fa40a5865286630e5c0684323896623d2177c017116909c603c885505dd06ae0d585150bd213c413885d0863b078c3a484ad0aad05560aa8013001a2aea0aac15516350bf6096826a85df04d425742d184121012139c8fb16510816007820484d31f7c4ba84c684cf0f1c3804263852a0a4c63d411782b2045a048c3970122231a130c12f108903262a88124813300fc1a288d8806703141f680330366051c10380c90131095e0bb8078819b07640664255859a238a129c3bb0c89091e6b08973122509060ea860c846f0d2c356853c845b0d143844221808e10aa0b8c04702e1083e07780b284170dd417e420582ae23c20f2c25307ed01c6021807083a32f3c65d834519a1012e101804a81130db404441b989f2128418783230912143c38187b90c2106d61a4817d120506c62b58552835b086c03a81d103ce0e0a0d4c61d09d1069e0098b00815b069c0568b8e834f05dc0be8c5a83430a646d5419f8a861514203820483270b3c09a86f10739063e5838157170505ce09d800f0235052600984b4828b016c299413f80720d42068c01501a10436148859482170a4c49c4109807e09ca024c4810091040e0208478819b0edc06640fb8536033a010c207004103d628b855e81e700f40b940dd808a0aca06dc0410299035e14d8d6c81a30a3c18e402399fa008c15f40cb86e20222011cce70c6e02a40118122816311b427640ad82f22e8a051c1791721020e020870c80db0f4c052406b82b22c82025c1a70289007e28c801f093d00c61ad8108804306b40a4401f852e0a6c2d88021046e14642db85410416012c269806b0162007c34080310d122374198847d049e17aa00fc261003d00c628c85b70a8216c41058021046e012c269806b01620a6414b82ef053a063c004829b0a560cc4243842308a6036c0d78031013601b42c1820f015a147a036c299052e0bbc0d7803107d6020c14c829705de002425f858706ce01b408680a30ff61e743fe843f0342271c2d740a386b20a5c14d84bf0b0e1a2405183310f96114c1f8845d01e61dfa051c359052e002414d84bf0b0e01d41988193086a11f421184530b5e17ac0cf81030e82151c2ad87db0f52028c341824703c902c614b829b09320ea2035c5b70a3215042d8820b004208dc02584d3097e14ac247836d06d201ac2ce83a901ae13b411080d10d02007c04d84b90062083c2c1808301ea028c2a3878d0ef61dfc07d878280d7134c1b4836d091e0d541f5829d046e082c25f890700d6037400f8075097200c427881930b06156c041810d01621f643e3879d0ece1ff40fa811f027d02c62c380cb0b32042c0cf87cb0f921f34058875c8217) (q (ReplayFast.packedGroup 6 0x17602e816900be018c04640a78586018e0cd8369055a0b6c10c838480bf01740c48168800705a400182dd022101760b480bd05260a4402e83a3194e017c00e804f0042328c65585a70a520e2411582ad0b7a04443f887ad06d6208425386511941017e0b480b500bb05a402f805d0a421cca02fc169021e0dfc6d1405d817a0a4c1488ca900ba0354050405d852602f414881691232329c213816b174e017404680ff0742102c175840d1942017c2b5806280bb0a4c05e829117d205a421381bf00ba03fa046c1bf02d1018e053881280bf05ac3bc877500be018c3aa808d0eed029e053879082d70a3c05e873504c60a4c14a8291193e24d40dc80bd05260a541478263052205ac64f41b9817a1cd40d5c29505260a441638c9e833711242268384831324d40b5c353000505a605e8169003a0cca0b4c293051e02f41488161858e31d202fc77500be1de2046c36d011905165e185a7178102f602380a0816b0eac1c240a1851a002a02ec40d016900be0b784f4805705c401540038222043c200830f003a001414a8291000600bc050805d08de02f45aa809b028a1c0c38286270cf607f20a2c291052a00746578cad08da12242f78cb0817b1734050c111080200bc1788293052a0a4464f830505220a4c156810f052a327c027801d03760e8c2d680a0805f04441568401088602f41ea83d9005e0292098c13b184d02f60b88021003a02f2088cda307560b146d1844d003a0cd408883ff014a0a4414a801d195e2d540af8cad08da001400185ef02ce06e46584111926a0442089c3ad193d04466d1844d07fe02942368189009e007414a8291075632cc6578b5502be059c3db87c10b12163c3de87b3046a170a05ec293052a309c6608cbf18ce2d7c097816102ce1e4a05dc35307aa0f4402e819b1b4100860ce8020815305e425e409b80d62dac0ab8c3680d7057c035408b86a60c2c043c1891b4100ae148828f052a173463b402180421cd40108127003a0a4c14783bb0056138463f8b4307b20f5c5f38c85010e02ec14580a9017a18d2043c0870116026a05ecd270b3e301a04dc08700560a3c149802109c20f5c6428b43173e013c643801d18fe026c2f38c810a22044c2e4882500e613e456a839318f9026e015808701360eec00e802b004213841ea83d7051e0a4c1ec8be7017a171c6428b9f06460a2c279825f04b21e3c0a287d6817b0a3c1498c85024e0c74629408780560a3c149802109c20f5c64283d917ce2d0c00e8333173e013c6438c7f146228d41aa811115aa021c03987550ec602f418f811309ba1d9409885cb08ca1dcc2e9875682630a4c148834c82270a3c1498c85009e321c2f3813082231384171809b858a1382015c0210756008401583d507b20f442218da305b202946d0802f88a6026a015c1130042049c027801d05260a44654816903561a2c65081bb005e329c08882c90056028429b824902d500be28d802e83770a4c148801d1946013c65585a50b4e329c28d82fa835705a4149829116a62e9c00e8ca3009e32ac0108adb010e01cc0d5876f0b4e165c65341ab8042013c00e85970b6616f2050c2930522329c65482ed123602820b4c3ab0041044e182802081430284650411185220a4c6508ca9003a328c1478c75009e32ac2648111194d02862b5882880db0a3c131829305220a5449a8c9e80430a4c14a828f04c60a4464f8935051e098c08983b705260a5465f8021003a0a4464f80a1064601b4147826305b210040278169016202920b4c28f04c611f40d58da080db0a541498cc7003a3304027806d1991044e1498295051e098c0108cc7197e0074660804f1992331426485a70ad620a42de844f0b65028614a82930042331c65f828f04c60074660804f1992028466284c90223169c2b588290b7a113c0dd40a1851e1b0c131406d9986179c27c85c910490086147826305260a4414a8c9f004209ac1498295004232fc1478263024e2b8c361828f04c60a4c14a8291193e0f6c16482d9022601b46d0851708a215042a28569038e12c437e86610731008600e804f05260a4414a8c9f07b60f4c2c28169070e0a4c1488295193e0a3c131835300da0f4c2c2801d1982013c6648cc50b4e008440f882908a216fc3fb823d098a1eea010c29305220a5464f828f04c60d4c036801d009e0f6c1e9858502d233046648cc50b4e32fc52e8a590ae2028410382df031a10d42d9828f052a208440688010faa13f401087bd073613146c787f90db6044422d881a840f0a4c1488295058a327a0ddc451055d02861498291052a327c036801d1982013c66485a7038e14c405081bb09462084227880683771fc422787e481430a4c1488295193e01b41ef83db051e098c16f8d7f031a028422a880c82d30a4c14a8cc1199233142d3828f04c60a4464f8277040e16fc3ea88290a6220341a9818c809f221402740e780061f7204ec295052605e4633407d80fa207c3f784a70f5501f603e879709461e9a03ec4a9094a1faa036c3db00d9013e03e804f01cd01f60738525013a01f400e85c5085e039e1488295052605a464f409d88da027407381bb09f60a4414a828f1b4631da073c29105260884147841318e9027647c8293051e0a541488c9f18ea0eac1488293052a15bc64f407d851a36aa02ec3270bc900761ba801d008e) (ReplayFast.packedGroup 6 0x49c0a38ca287072214652408d9b72076c01e808c820f031c083864703b20eba1afc6650e910afe69283a7037e16ac1ab834119fa10f41af82bf077a363208ac11500bd034e14b804d01a6002a1bfc52703b90c7618e8336806700cc005437d8a9207321bac0410125070e31281c2804304b40104373968a04fc646437196aa04fc658436f954204fc5774369825a003c00181b283bb0d2c0ee833686cf050c4ac435d82ae24da17dc03905f509e60238d80841f04d402f4133869608dc13c813282ff0d2c0bf865910fa076c107435b96fa005457e434f9826005459542d385a61b2c1e38716869b00540d9434782be0c7a19ec52705a306fc06a8ce705a10cde3358679048d07b629381ec827f05e409f40bd8d4a1b2c05e88de81a707bc069433597762234583430d861a2c22199c1c704b5045608a831e864f056418f432582f2017a131c01302ae098a191c12f05250c7e1578600863b1adc469430d8026055c0a7811d0422071c39042a78906007a03fc5c709e500960e686a504061b846938621001e04ec167890b004a0a9c149894300fd0bde1e382f684330d0c10c422b82ae08aa0b5c3c902d50c2e1e388fc86130f2c46a4305808208d2181c56b027612c217fc1571a790bee00981b283bf0c540ef40db82a605bc06d42f9868a04341d383bb08220e2a10cc6430aee086217bc2e114f90bce11e80d485e30b2403e42eb838e06f2172c035001501de20b8076824305640dc402f99ce1764017812085c70d0c1a342e199fa06fa027c68b009e1aa210cc3030d6a086216dc5c11b410b660ac82d787f60352067c297019d0b561a181b70d66234a15ac3430d310abe33d80d4855b0cdc69b8206837706ec33541ab868605e40d581be852b0564115414b82f20a2a001c00302950a4e00188ea8523000c449426180060982147c0031a0906c600181b0840b000c102428d800622c2144c00305110a2e0018cfa850f000c222427d80060b5a09fc003027d09ae001861e84c7000c38d425f8006340212dc00311290956001852e8493000c19e423d8006125211ac003112108ae00185fe8443000c30142198006181a103c0030c15080e00183e883fb000c67941cd8006126a0dfc0030dd506ee0018610800f000c00341b980061a420dbc179068606aa0d9c0030c9906ae30e88c8816b002c05980b7006610041be4033816a00ca0cdc497129a1bb20c4cda311ca233c1d8850282370c3c35440a380060fcc330812d001e028c17f811a82e7000c0ac848b067905ae46082d282d30eec46a4161868604f60018179008233ec1d3858f0279051e46782f903f5050618983e2826310440984111861e0442098c3bb0d5d048e09382c9119d044e1e383668223054c0fd410f919e160425b40ff800614bc2d3830f129214ea073c003025a0fcc054866103b605cc0e3892e81ab000c1f940bf878e0b3c231894e817b25d41e240bb83b602a205ac3ed12b206cc1018146806700cc05940af8ad2023a056c277081102a600183fc8147000c45d40a1878e095204ec00313ad023e67e8ce7057e12ec091408d8006183a045c0031289021e53e83430c9d01f647284930ad221aa03dc003078e0a2203cc723014901c600186ee80bb0d0c0bc805c80df2cdc599835d167901b620b803a80bf000c6b4405d859e157403c404f861e0e341808d7b066d01160ab8604805701040a840058006001200ec62f0a9e02ba002c3970281000e14780bd008a0a4c0018005003a01c463f400380060016149828f017a0a44022816080070014001814d0cea339c149828f017a0a440228c7500560f5c1ec8c8517ce1d146294045816a00ae05e8293052a0a4464f802b003a0b1a015c0bd05260a540158cbf1982000c61380e718cd00ae05e806c80432b34575812f1581000e0378003052a0a4402f802a8007013c0158295000601bc03d80dd010d000e01082c70006013c68e802b052a021c022808a8043000c0278d1d00ba00842d48293052a023465f82df017e09ac03e408d809e017401085a900560a4c14a808d197e2b8c09887a6811b0a4c14a8cbf09f23302043c4dd0151008601082c680f7013c0018d1d00f501be05a804e80bb013c00182b1009e00ac26e80031b42017416e841500de0eac03dc09d005501be027802b09ba0a5403d80dd01510176001804f1b4201740158291014201140be80a280bf05e462e405d85260a44043804f8056137414780ad009e000c26f404f851e0a4c015817918a500ae0b78293051e01740158c81009e2e7c0bb8c52809f0a3c149829118ea0a5463d8005058a0b1c2da8677077600740278c8517ce31fc145805f09e60dbc03780ef015618e467c825b0c2608440a7807182be2d0a037c06f036e023c1c984da80bf174c038402b8056017602e805f0006368400184df052a0a441d58ba902ee3172043c2950756327a02fc05d00be0a4c1488295022501761638003039a017203ec27d00f90176010805d016a02ec0018293052a021c0b88c6715c604d43cc87a30f3605dc21c82f708b61afc36a841a810f023400182d9010d02ee149829502e232fa05ac3ab00bd023600182b080f702ec163405f8006368202ec38f0007000c02e80bd0355000e05e8293052a0a4402e8c9f02d205ac010800306d60db42d4807b197e2b8c1f381310eb1)))) (q (q (ReplayFast.packedGroup 6 0x22404b81d6803b302c02081b70441004600d819d180e309c55f8011059a041c5c0801d17ae0e2c320401d803606746038c27003a2afc1668011019500761dd83c70c8a30c40f8801c81970e2c44c40af97e230540bc80ae817b076c12940af81120b04609408998120f1c609401b8036067461682bb06fa2e1a032cb7b02c22e32013c34311a61acc67384850d1a26ea00dc58b017a006c057804106860aec5c1817d17ee032c5ec8089187a148c18e82fd066e077435386b90e1e18b41e082bd136213ac032806706ca10e40b0802681970aec06540af815e0aec17b83890a4606d415a820b16e502be02082971b5e01cc17b8c0102162e2a039c1ef009a1cf41088151090a04cc20b8b8c8037006c0394089879e078c0574073817a2fdc0bc8343052e36bc0c58088803702f400d8073036a017415a829717b60b546a282a4836b0ad45e84073956e2ae446b83c9015e220c564401b852e36bc17b80730a46013439e8211003606520bfc1dd171905465bd81511805006e0bf8485082e2e3400d8ac882ff2dec0a882a080e70d0c0208c01158e2e2c0bc822f00ca01cc5954151882e06d205ec19d02fe02ac6138297056e02f45eb83c917ea00cc0bc868b071a1c54618852303ba36bc5c040bd984e0adc5fa803302f20bb44ac812713d619ac3338cf902a2084402680bd186105fe0ce8abf071606cc08dc00d163d006e1a5817905fa0cdc353862d057a006c19740cb9642032c5c1410b816e046c0bf40cb868601042a4810b0cf20e44300408997062b04590807310a6022406582b08723014c05b422f8c5618a435186b3045d042e020810b114223621c5c039163d0e2615a8bde870f2c7c4688b2a870b00e444b43838406169c26541d583aa1022083c34b007a236205fc135017d00ce019819d182d00ce0ce8c29020e309c0198c070596118461885230bf61bcc1dd8bd70cb607bc0e385630ad200140ec8c2e8067309c0198c310327148c4bb4033852e2fd4614819308c22afc16486c3006630bc5eb81e300f5041e614858b180e0b2c2fd83bb08ee0e341618750814f041c053437986f20352138c20301aa1b846ad827082ff0a5c01982c902fd0de629182fc8327064c0df435b833a2fd21acc3bb1add0d461cb8286869300540ca414f82ae053a199c2fb16a10c4e17781b2840f175c103430d8526028c54d426784ce302a07cc03901f1078610882d683bf135c23984d480f3010400a81de80c707840d9405780f2018c02b413d827a2fc2170c2c305e501e60ce8299001600d403c81b3058722745a18013180d0aae5c9805b170101e6294819500f2000468e8d71061e24ea03cc529032a055416383d107aa108403c42a195a6003c601429d981e004456241a786b6005c0d342918026005c58a428f982a0054596421d843a0654141cbf100262cba10ec195041b005c09ec0151631031e283820c814f14a406388390482112a030c3490279015e1b183ab1a3a0874470835306f2029a014c84b063600a4030805682130a0c0be83bb0e1604220e0c51d03810876243821c83131b0c0c4414986360522046c001011905560f0815485130a741cf41e98a4607a2143c315050d018e1ec806305850a0e1a482830d1a18fa141c64909562552031c3d900c6347210ec0ed043905ce0fe8cf900820c4c0b98d1484cf0a24608425f958200345904259910a09620e1c5d90385096602d825918120bbc0ca425b80ea060c284846684b3016c60c852700b60aec5c1820b8a920cda0e1c2230a4e070a07cc013045502ee2d5894d1a490236097800280b7023402d40ab806a360202dc0ab0176016c02088db036502ee02d819d1152071c12d8b60815704bc05d8db8811b0a5c6d7808c812f1044111872a80b7023439a805a8127003c049405b811a0aec02d40918026005c5a0405b8122005c0aa80910026005c5a2819d011a2d0c0218d9f1682016c4c4898d115236e401681d903b62c545a683c9037e1a64325863719ce0d0419d8395072202ac092847b012e03e2048c19d0122096410581b284b309641488a9a84b31bec571809300722a7a102c0390409082e096800282870eec0ed80af868605e430c4091832a02340ce8143005a02bc5af8b43115207646dc81db038e2c5c0488b64815f0ccc45440918792222c04880af0d89050e45481c70086367c12d8b52816f20bc34d83590d660b241dd8ce7016d00b629380c504ca06b40a180850059036e12780db03f5051e00b8013168904560bb8114823b1ec41498a9481330d1401f82ab000e026414186b90542082a05bc95907f202da046c08d067a004c00b897f16010236046811d1b72076c45481c70b36051c02080d50cc219ec18641479b72076c1a8411d811a06746dc81db1152071c08e859b176504766dc81db1152071c2cd89130cc6349c08e815716c104461a2803f0a0e05dc45186750d66053408889b082431b9c101408d832a023204ec2e104cd0236339819d011a051c5d888a91b72088c0e381db013a1b3c093825902422ed212cc52712ee2e7c46784b7059209645dc810f10fe01345ba42598a7e007a04ec1db013a2eda0fcc24f04b2043a0ddc2c903f1051e6dc81db007a06ec489408d833a02344428ba6811b067404685271152071c1c18977110a31d401e823d04be0a3c34e815302b2) (ReplayFast.packedGroup 6 0x69c1728005003e219c5bf4031800a2e3400f8b7f006200fc0088047882e010406a80710cf61a84220403f8422191a018c00500362df45c488510061006e0028297003e2dfc6b6801a806f093c13a8187034a077a00fc01f006e1a1c002819d0556053c57e403792fe007e00f800500c500c60ce8b80803f00145c6817101962e02002c381003e001460c8885070200140188c27003e05c460c4031870200140188c09003e00dc60c40318702001400f8c19006205c461340318702001400f8c1906c62b0412f8381000a30fc5fb803100c230e2018c381000a007c60c80cd17ee05dc0188105164100c614c8c371ada031c1078c34800b00c400f800517e60684002801f17e600fc0b88bf4807f00145ff803f17e20e5c5f88287163100fe002801f17e60a3458c800d06c62ae2018c00506b6007c0028bf300ee300a002c1c1067a0012013c417009d00160028027006200fc24b831f0dda06cc02982728063305401f834d1659009e013803106c62b2406a8d5b04ae310c16e835900a100c60028077004d00ae196890e804f001400f8c25007e066a002c02705c2007c0b88c21184a301401e8177072e0b4406a80710516148c6ad8d370dee0844611891303b606f40e380050cfa15342c68376804f007c0158c17186605dc01e8b1f004e12fc0238c2d02ee27e44fe81bf063e0a2c168805f04fa18740cc815b042a148c0fa83630d2a30c40598abf0e3a18c427381350061011e14b8d6d06c6031c55f820f185100ae0b88033003e00f40158c1f07721304045402b82fa130418f401f870200ac00f81c117ed007e023803f068a021c035802b01322fc400f8c0106720f1c1538bfa803f01ac0158087008e00442ec809917e200fc1a282b706722fec00f83a9071a1044505837b07761b1407a8cfd0c2a250a04cc0cf013a3002043c06b008e130c601404780d600ac0438c010226011a043c0fb17e901ae0e0802b870200ac0358bf7033a0964613406b810e01ac1ad8bf1027a0262043c33d005501ae4bf802a808f2fc401e813d0e7500ae1c0802b00d6035c023406b86f22fda023c52301aa356c33d8047048e2fd2023c0d50cf6356c1a2803f0322091c601402b8702021c07b802b008e06ac068404780d62fda015c2b701ee0bd40198011010e0e040158c0118260d3c0bb8047022100ae00881b5007a00aa068cc131896311c1cb80d1165504460e6805f0246059207bc087070206a40ea80f7039a1adc365815d028103de07b801117ee30246138345022210740eb415d878e02744638c06828330246138141186d03de00881b501ed021e0088381010e300c5fb8bff180208b40ee8bf502fa2c645fd815f02b9021e00882b70702021c17a803302fa01ac0898c47068e2caa0a9c18d07660292035cc3700d60c7a043c38102a606a4043809d004f009c18f41538702054c0d4cc3d1862130c627415380220e0404381dd03f2141c0d4803d0cf605dc0a68d6102a6084411c81bc83ab075461741dd856e027401941d7986a08b462141d5987608b4626417d86520b6a086c16f049d03de04e8461180e0b2c614408786fa309a031c1a700c5019e0be834b007a073408680d5010e18b41e1867b065e019c2ed8869048603da0e9c21105b106a6353872f035106d60e681b500e105761e382551142057207bc8b901ed058e11d816304ee07520dcc157037106de0ab85f4836b1a9436981a8815b141c0fd84d5047211cc11f80ac8357011c16941a9878e0bc41e2418b859e0c0a0bfc0f30c1225520a8c041117d005600a8b1c829f2df402b8b8306a22e2208dc11b157d050e00b801316a104ce1a1861a81b303f406c41318b261a84038410b8026003c54f41098aae1b4c038410782b2133a077c159049103860ab8b6e819701040cd40b7855e0222059cc310b9230b204bc8d71695022601c814e810f06a40df4073879e13fc337406581de1044070405d80820e2a01bc0791641009e58f815f18550076137827f03ce022200dc1131715004601b802700ba0074008801b00ca05f4292842f048a0eec11b80870422171c2d140658082069c10c402780ba0074020801100e60194084802705f23002013c529004e04c40ee40738a52300c04b8131004d018e03181b280bb1cd4008c011006f006c6078881164d004600d801118120bbc2ba8b208023004400d8073006e01cc02e80351b0a0e2a04bc17f180501ce5e983c9033a301c46b8a7d182a1a9c6ad8db903b626ec5f84037832a0ad401b81ab0c2d01760d98865033a2f5a01bc343056a10745ed401180222c8401c801b00570c4c60440118036004400e804105ea01740158073006e02dc18a838716562cb457e83c706fd00de5bd8c01006e0c5458c402b818a0d0c15b8daf01fa010c065802b050a127407580b30d460eec13281e714ea01d416483670c2901761a1809716fa01cc02e40cb818a03f41428143016502be0f787468113074c2964063807a00e457e401d803a018c00a819d163d018e0ce838b0e75007600d819d180d004600d801118720a741ba8011033a30b2008c01100c60072015ccf90d6a234c208872b0422088c015817917ee105c60140638082018a02ecbf1015e02241bf401d8036004455d8bf100ba055400e409797e2302404b873d009a305410884170909025e0208343015e)) (q (ReplayFast.packedGroup 6 0x71c0ed81490e9a1164645810d1911003610880b6800f00640038735033a30246028c13078e019c017800d008a2aec111873903b600b43238266808b301c6098c09018230340308223035a191c0c18c11017e093c605400d980e2c6c6048c0518260f1c60a800d082e00e410888fd007223540228054805f301c58d803918262f4c0f1802f182a030460682230e721c8410081f30c8e061412e8c110caa01ec605404580a611d2017c417008a0c2434f882b024e1b140aa82c90c6e209c223402380ea060c48a40078032019c6028735181206746038007015e2f4c0b58c1503da086c0f480750d0e060c23385090385001e55d81551636019c6028c07000e2f4c02682110e7a011c60a40078072148c1e4826d000e008c36681db11aa071460a8211005e047c135403b808200ea031c0f900c501ae04f830c80cf0044602406396360a545a4405d80ba010401c808d16c1012e67e804b017a1d3a030c21f03d61ce200fc417008207340388161092e064436586a106ae0d0446a86df078e1aec00f832080bf2d1400d8c8a807700e45a9401b8636080c0fe803b0dfe33e400d40498092219a028c7350005013e58788e916cd012e67380c88093010401c8b42804f0104013404586be0c22006c72b008603f406c80ed086611a44908048800f0034003403782f20d0c04140198032016c028402b808200e45af402780722d92012c16f08b100662c580270032014401283291b420c1c208838d01ba16ac0154025804e014401282bb0057032c0ab818f04c22da2012c019004e014415d82971ada00ac01081bf19fa00dc0128045061e0ac416483c5161e0c8c5e44045800601141918b05092e2c42022cbb3092e2f2a01bc07706c61ec414980a9161e078c57d402780320ee400c8051004e00dc02582bb03fa1ad400180450d520c3c027813f105e2d7a027ccc306fa2efa025c063009e0bb4354830f057607f435a80030096049c4ac805f027e20bc58b405f97de0df45bc404f89420a5c6d780630006012c096804f027e052c0338a94809f2ba41be8ab0809703546ad8325052624f45864037819a012c2838036804f014400c8027009e0bb41c9805f06e1013e028893515ba08145aa4045808a04b41b74045864a2efc0228b6c804f0064028804f05da017c15d83930006018409f8ca5004e32f2030cb5d16a62c0c0308b5a80bf0a5c6b68188809f0064028804f00bd012e025806a80bf017c043812d064a0bec5ad405f80fe0334035805e80ff01fc0408087953a04fc5704081852e04b41928b5b1b5e055c08c8933175d01fe066804b00bf017c54e82631551017e096829300be05dc581404f815a00ac0a980cd010e02ac1c7830f039a01fc24b804f036501fe11a8af9027e2a92012cbab06462c0a00cc2790031008601e80b28033006405c8051004a0084669812f05262daa010c05101720064012802119960c8c5b1402180a202e400c8021004a03546ad807f04c234a40ed82bb052e2f3c05280d3016901fe020829719b632d40c883450016010c5e24025819a00940ac80cd064e02040978cd919ae024c0748b68804b056406a83270cf60204097812902560094049804102060b64045817500fd024e15d8bb280ff056403f819104260cec15d8bc713861a3c1c1407f85762f2a012ccb7194232e40748b568043006405c805100fe00846698aed195e009466040218042020610180010152349c16c81db022e0844175407f819a01fc10181cd0dc202040498ccb15ce33340c580e7199d024e1018d2701262bc44468aa2812701040494081996a2b7c046823480ff056410180d51a4e356c188807f15ca02340e9808080ff05641018d27062201c435080d50cf6356c020810305b234cc0b7821101022bd457b8af30706169c27b807f12110206694883b03b60baa00cc0cd05760254354868b076a03c40a9836d06aa10cc18780b900a2006404d8203063e1bfc04e8bbc8033000c354830f02ce006406a80990cf62ed40db860080331aa418780190942056419380d505b203bc101808b0cf6089c37f814d099a05d40fb80810e22213c342858d042d025615d80b900a2033c05c8051012a028c29180d101ae2b9c5da835d16c5035e0df8cfd01320c3c15882c906fa0f145e640d189820c7c5d6409581720254028409d864e05140834099813a073435b809903a20602067c09519822ef41be8cae812b080c6938159064e0254188817915520b8c555409581aa19ec10186e71a4e12840ac832706222acc55a895f15560e0c12a80ff02060d840cb81cb03920252065c203063e349c19a40b986c6014449a82971b5e02e406587b105262c2a065c31f04c2038205cc2031a4e05641938311023902ce08a81b281470b440518aae815b0cac11440a5977a2eb45da816b16ed0276020803d1769026620b8d18810f031c283843080ef0d4c1e6406b852e35b40c482ed015a058c0c1824e809700ac14b8d6d0a0e062417382ed05d20294058810109e202e4025810e80c706fc0388d3719fa09a2028c2bb0009013e085811a807f050c1474031841a0a0a001c03d02a100060008002803700e42464005800a006c1c08b82803f01040e686b70b4e1cfc69288d30b22085418b83410495006e002801f033a0aac020801b16fa0d3457e401f800a006c0188b810536) (q (ReplayFast.packedGroup 6 0x7fc0c080e518de1b4c6348c6d05920ae403e4009801200c439d40098016002462c400b80160094018801c8017002c066802700520034016802b001e01bc009831b00da0a54293801e801f002c00380270a460a54007801306c62a62016c3810016001c0168c6901aa19844858363159900b6005802b926a001a014c00b02e2001a013c041007a0034474801080170adc005402582b21c1c0e388a9003e05cc00a401d836600e4597400b802a0bec00580068033002400f400b808222ac00d8b2e800f00640008bf30072002c0668381000231745f982970032055c01c80131422080c0e680d505ae03e43118d270d6e19ec108852305fe00940e381bd1b5e004400380270052007463081f918bd006600c819d16a500665988019163a02440ca40278002005200ec0d50cc207f467c8293011217cc17f8137027208440e382250e4206f4495801f03b6005c0c88497003a06c419f8319077e0932012c00118c9008e10e800c80431694098401f98060bec59f400b91563142004c52712ee000445481c7006200245f881b9165d0026004867304461a1c00b819d001a002c45481c7062a2cd400f85a5024219f200fc5270b42068c00f40098ce61a1c00b819d04f6003445481c70011002e33986871152071c0ce830f0002003413d8017001300c40058bf1165e0a040ab80210cbe1044313805901c60022005c031033a09ec00688a9038e149c11180210822168400485a501c6008c5fb8b3502ae05ec0054023872e030c33e402180620c043588d2700420a0459a8069165d00865fb806917e1007e26c84d506d61262004c22301be00246a2401d837e1c9c0e686cb0aaa0424298858f06ed006e15d837d0021005e5ff82fb167500560ce800d802a314c5fa82bb01aa0044006823c802b2fd400b827b0e7500460088b8f15fe06741a48b92802300540c98010802b24d400a8363154d005600d8b97039a2bfc06a8661000a005411a859f006a0acc5cc401b972600140e68363060a2a9a00ac13b000900465cd8b910022044c5ca401195fe14a407c8004801b004c599400781e6318a000c001000e003400b829905ca06ca006c001000e003417d801900b62d440e686cb02e20b1c0b48b42801b0004003800d00ae00641b9400d80ae0b14006839305be2d141918c88801b003416282c900ae04b41388293168a24d45b4400d80ae2b5c550893506462baa003c00109220012000c00d0002001c008801705f60bcc14d816d16050046003800d000200ec455400d800e00040068c190006305c00a8c210d0e004200ac351163900460208c25082e13bc58e400d800e000400685cd182d003600a819480030674000400b8cf2197c0ab80890e3234fa001c29b02da0012000c0070022006c0df8ce700e21b4c0e686cb0d2e1a9400b801f113600d401e803900ba00040018369024e2a7c005849d0482008401385730c8e076c128812502de008c58b801d001a2452011c3c900e6023c2bc804e80430aa444582c912b22c5a00fc89b00a200aa00dc0070df6004600380050022007c00d851d004200cc2b9864704a2008c0088381184e30c41e381db0a0e093c0b786c7048206ea011c64703b207a429a824f03060792010c51d002200142b981d90c8e076c1088cf702de00842db802f049e067a010c2890c8e08440088349165a011c590401b803e00440028007070200846138033185e07340df83970d96131c5eb801b005e00b461880a1157d006e6138c2f072e131c5eb80110a0e001401180fd0096006c4908abe8043001c00f8381004a0014008802f00820d34010402f843607a40f6825a804b0e040124023808603f407581e90cb601340118238804b0d245948b2110a22cb2010cb2916561b94590401f800e007c05380211856035433d864704220e1458f4021804201041a68b2480430354151867b0c8e08441c28b20803f001c00f8021184e30ac6178331163d00860088021186e31143728851188e070c624402180220a8c2e7401f8e6a0012006c08500e9001e0ce8007003200140068c75173e00f400f400d800a00845ce83811742001402d8ba5136626dc006401f822a219a006c1cd0d96010424b841705f616ac46a843d077a007c15f40078e6a006400680068037141c00d400d801a0bec5a0400d91d2003200dc5f101620f82006c00d05860122006c00d004a006c02d802f193a326c5a883c702ae14e43558a7c805f010402d8417007e00bc5a78c9902ae00da00dc01b00b60cca00dc4170082016c01f830b169e0c8c64a804101aa125c00d867b061e036c64b403f80262d3c1e38044805f105c1854025804a148c07c8b42804b00340128041005e07bc3a181b3018a0552017c05b008206cc01f8013012e0a42012c00d008200940f78743018a196c291804d0462016c0f78743041205542bf806b00c6141c24f82390012008a012c0410a46016c0128211038a076c01783c9008a0f940328206808b18cc01f402580b6148c012802f81f22c52012c025008e00fa012c04107ca02dc20b8b50801b31ec02d8c91168a055c0068c8f004a32340bc81330a71009602d8c9118f6017c5a283231912055c01781cf03b60094127402f98f62d140ab804103c1008e11981af0045003663d805b192205846468b4502ae051c02d8c910a4631ec0068d9d038a) (ReplayFast.packedGroup 3 0x40038005057600040018022800f0674003800d00160104004801f082e00c400780170a3a191c0ec80110a8a0e34156400f801600340208009003e004c42880068017003402082fb000e002c59c800f0175004e17d8b2e80230844010801e801f003420b8018800f00541c08b35000e148c07c400787022cd4009804118de08ac1c0800f18aa2cd400d8007003a31b40ab8527003e05fc008401d8702002c63582971ada15941b180c718d21fd4149401b8702003c00d8c5480230aec008400f8702010414f8031166a003c03c8006801f0e0418a800b18d603e42918071114a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20696 : (runProg 6 (evenMask 217) (s20696,get4 s20696 0) p20696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h70 h74 h77 h82 h83 h85 h89 h103 h114 h115 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s20696 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4643 u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1440 96),(R Z6374 u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2273 112),(R (R Z7499 u82 82) u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3318⟩,⟨⟨Z378,Z5183,Z378,Z378⟩,⟨(R u96 Z1653 96),Z6676,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2474 112),Z7744,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3566⟩,⟨⟨Z768,Z5749,Z768,Z768⟩,⟨(R Z1896 u53 53),(R Z6891 u70 70),(R Z1896 u53 53),(R Z1896 u53 53)⟩,Z2864,Z3813⟩,⟨⟨Z1173,(R (R Z6045 u70 70) u82 82),Z1173,Z1173⟩,⟨Z2115,(R Z7087 u82 82),Z2115,Z2115⟩,Z3101,Z4152⟩⟩,⟨⟨⟨Z160,Z4715,Z160,Z160⟩,⟨(R u77 Z1508 77),(R Z6432 u83 83),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u77 Z2328 77),(R Z7536 u82 82),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3351⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5413,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1723,(R Z6724 u70 70),Z1723,Z1723⟩,⟨Z2628,Z7770,Z2628,Z2628⟩,Z3644⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5811,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1950,(R (R Z6952 u70 70) u82 82),Z1950,Z1950⟩,(R u113 Z2933 113),Z3847⟩,⟨⟨(R u32 Z1219 32),(R Z6088 u70 70),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2164,Z7130,Z2164,Z2164⟩,(R Z3156 u117 117),Z4292⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4769,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u32 Z1574 32),Z6560,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2361 48),(R Z7553 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3432⟩,⟨⟨Z590,Z5503,Z590,Z590⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6799 u82 82),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2748,Z7798,Z2748,Z2748⟩,Z3684⟩,⟨⟨Z1015,Z5863,Z1015,Z1015⟩,⟨Z1988,(R Z6992 u70 70),Z1988,Z1988⟩,(R Z2993 u114 114),Z3873⟩,⟨⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z6142,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨Z2198,Z7155,Z2198,Z2198⟩,Z3207,Z4367⟩⟩,⟨⟨⟨Z310,Z4912,Z310,Z310⟩,⟨(R u96 Z1607 96),Z6608,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2408 48),(R Z7600 u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3496⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z5652,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨Z1850,Z6852,Z1850,Z1850⟩,Z2796,Z3761⟩,⟨⟨Z1114,(R Z5974 u82 82),Z1114,Z1114⟩,⟨(R u48 Z2044 48),(R Z7010 u70 70),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z3047 u115 115),Z4012⟩,⟨⟨Z1378,Z6280,Z1378,Z1378⟩,⟨Z2236,(R Z7319 u82 82),Z2236,Z2236⟩,Z3252,Z4540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4660,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1451 96),(R Z6384 u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2281 112),(R Z7524 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3322⟩,⟨⟨(R Z401 u70 70),(R Z5277 u103 103),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u96 Z1657 96),Z6692,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2478 112),Z7748,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3613⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5759,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z6895 u70 70),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,Z2870,Z3821⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z6061 u70 70),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R Z2134 u73 73),(R Z7092 u82 82),(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3108,Z4172⟩⟩,⟨⟨⟨Z186,Z4723,Z186,Z186⟩,⟨(R u32 Z1532 32),(R Z6440 u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u77 Z2337 77),(R Z7540 u82 82),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3384⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z5423 u103 103),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1736 u50 50),Z6739,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2648,Z7774,Z2648,Z2648⟩,Z3653⟩,⟨⟨Z990,Z5816,Z990,Z990⟩,⟨Z1956,(R (R Z6956 u70 70) u82 82),Z1956,Z1956⟩,(R u113 (R u89 Z2939 89) 113),Z3854⟩,⟨⟨(R u96 Z1235 96),Z6106,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2170,Z7138,Z2170,Z2170⟩,Z3166,Z4300⟩⟩,⟨⟨⟨Z260,Z4804,Z260,Z260⟩,⟨(R u32 Z1578 32),Z6572,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2376 112),(R Z7560 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3437⟩,⟨⟨(R u77 Z646 77),Z5531,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨Z1818,(R Z6805 u82 82),Z1818,Z1818⟩,⟨(R (R Z2755 u50 50) u53 53),Z7802,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3703⟩,⟨⟨(R Z1041 u82 82),Z5867,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1993,(R Z6996 u70 70),Z1993,Z1993⟩,Z3005,Z3878⟩,⟨⟨Z1322,Z6154,Z1322,Z1322⟩,⟨Z2204,Z7161,Z2204,Z2204⟩,Z3222,Z4396⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5053,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1636 32),Z6624,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2428 112),(R Z7612 u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3503⟩,⟨⟨(R Z697 u10 10),Z5697,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1858,Z6859,Z1858,Z1858⟩,(R (R Z2810 u51 51) u53 53),Z3765⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z5992,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u112 Z2067 112),(R Z7016 u70 70),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3052,Z4028⟩,⟨⟨(R u89 Z1390 89),(R (R Z6352 u82 82) u83 83),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2240,Z7362,Z2240,Z2240⟩,Z3260,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4680,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1466,(R Z6413 u83 83),Z1466,Z1466⟩,⟨Z2295,(R Z7528 u82 82),Z2295,Z2295⟩,Z3326⟩,⟨⟨(R u74 Z497 74),Z5312,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6708,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2482 112),Z7753,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3618⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5784,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1927,(R Z6900 u70 70),Z1927,Z1927⟩,Z2890,Z3826⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z6066 u70 70),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2139,(R Z7098 u83 83),Z2139,Z2139⟩,(R (R Z3126 u53 53) u57 57),Z4243⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4733,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1546 96),Z6537,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u77 Z2341 77),(R Z7544 u82 82),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3395⟩,⟨⟨Z548,Z5453,Z548,Z548⟩,⟨(R (R Z1761 u66 66) u114 114),Z6744,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7778,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3661⟩,⟨⟨Z995,(R Z5837 u103 103),Z995,Z995⟩,⟨(R Z1972 u70 70),(R (R Z6962 u70 70) u83 83),(R Z1972 u70 70),(R Z1972 u70 70)⟩,Z2962,Z3859⟩,⟨⟨(R u96 Z1242 96),(R Z6120 u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u74 Z2177 74),Z7145,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3181,Z4316⟩⟩,⟨⟨⟨Z265,Z4817,Z265,Z265⟩,⟨(R u96 Z1599 96),Z6588,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),(R Z7588 u83 83),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3455⟩,⟨⟨(R u77 Z654 77),(R Z5564 u103 103),(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1834,(R Z6814 u83 83),Z1834,Z1834⟩,⟨Z2774,Z7811,Z2774,Z2774⟩,Z3710⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5872,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z2001,(R Z7000 u70 70),Z2001,Z2001⟩,(R (R Z3020 u51 51) u57 57),Z3885⟩,⟨⟨(R u89 (R u74 Z1336 74) 89),Z6166,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2217,(R (R Z7307 u82 82) u83 83),Z2217,Z2217⟩,Z3232,Z4411⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u103 103),(R Z5065 u103 103),(R (R Z352 u67 67) u103 103),(R (R Z352 u67 67) u103 103)⟩,⟨(R u96 Z1645 96),Z6640,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),(R Z7619 u83 83),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3515⟩,⟨⟨Z741,Z5706,Z741,Z741⟩,⟨Z1869,Z6869,Z1869,Z1869⟩,(R (R (R Z2836 u103 103) u115 115) u117 117),Z3773⟩,⟨⟨(R u21 Z1149 21),Z6008,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u112 Z2074 112),(R Z7023 u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3066,Z4044⟩,⟨⟨Z1405,(R Z6365 u82 82),Z1405,Z1405⟩,⟨(R u48 Z2247 48),(R (R Z7491 u82 82) u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u48 (R u32 Z3280 32) 48),Z4583⟩⟩⟩,⟨⟨⟨⟨Z141,Z4699,Z141,Z141⟩,⟨(R u89 (R u77 Z1498 77) 89),(R Z6422 u83 83),(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨Z2316,(R Z7532 u82 82),Z2316,Z2316⟩,Z3333⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5372,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6718 u70 70) u83 83),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2487 112),Z7764,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3635⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z5792 u103 103),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1933,(R (R (R Z6946 u70 70) u82 82) u83 83),Z1933,Z1933⟩,(R u113 Z2924 113),Z3830⟩,⟨⟨(R u32 Z1212 32),(R Z6074 u70 70),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2157,(R Z7102 u83 83),Z2157,Z2157⟩,Z3147,Z4279⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4751,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1558 96),Z6542,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),(R Z7548 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3425⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5480,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1770,(R (R Z6793 u82 82) u83 83),Z1770,Z1770⟩,⟨(R (R Z2677 u114 114) u115 115),Z7786,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3670⟩,⟨⟨Z1004,Z5853,Z1004,Z1004⟩,⟨(R Z1976 u70 70),(R (R Z6966 u70 70) u83 83),(R Z1976 u70 70),(R Z1976 u70 70)⟩,(R (R Z2970 u50 50) u57 57),Z3866⟩,⟨⟨(R u89 Z1281 89),Z6134,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2183,Z7149,Z2183,Z2183⟩,Z3190,Z4355⟩⟩,⟨⟨⟨Z272,Z4870,Z272,Z272⟩,⟨(R u96 Z1603 96),Z6601,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),(R Z7592 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3467⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z5586,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨Z1845,Z6842,Z1845,Z1845⟩,⟨(R (R Z2785 u114 114) u117 117),Z7822,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3756⟩,⟨⟨(R u21 Z1102 21),Z5934,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u48 Z2035 48),(R Z7004 u70 70),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3031,Z3987⟩,⟨⟨(R u89 (R u74 Z1343 74) 89),Z6262,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2230,(R Z7313 u82 82),Z2230,Z2230⟩,Z3248,(R Z4484 u103 103)⟩⟩,⟨⟨⟨Z359,Z5137,Z359,Z359⟩,⟨(R u96 Z1649 96),Z6656,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2465 48),Z7737,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3524⟩,⟨⟨(R Z748 u13 13),Z5739,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1880,Z6880,Z1880,Z1880⟩,Z2841,Z3797⟩,⟨⟨(R u21 Z1161 21),(R Z6030 u70 70),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R Z2107 u9 9) u57 57),Z7064,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3080,(R Z4091 u103 103)⟩,⟨⟨(R u32 Z1424 32),(R Z6369 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2255 48),(R (R Z7495 u82 82) u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3306 96) 112),Z4615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4644 u103 103),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z1444 96),(R Z6376 u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2274 112),(R (R Z7500 u82 82) u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3319⟩,⟨⟨Z379,Z5189,Z379,Z379⟩,⟨(R u96 Z1654 96),Z6680,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2475 112),Z7745,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3572⟩,⟨⟨Z775,Z5750,Z775,Z775⟩,⟨(R Z1897 u53 53),(R Z6892 u70 70),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z2865,Z3816⟩,⟨⟨Z1184,(R (R Z6046 u70 70) u82 82),Z1184,Z1184⟩,⟨Z2121,(R Z7088 u82 82),Z2121,Z2121⟩,Z3103,(R Z4160 u103 103)⟩⟩,⟨⟨⟨Z161,Z4716,Z161,Z161⟩,⟨(R u89 (R u77 Z1511 77) 89),(R Z6433 u83 83),(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,⟨(R u77 Z2331 77),(R Z7537 u82 82),(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3372⟩,⟨⟨Z512,Z5414,Z512,Z512⟩,⟨Z1727,(R Z6726 u70 70),Z1727,Z1727⟩,⟨Z2645,Z7771,Z2645,Z2645⟩,Z3645⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5812,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1951,(R (R Z6953 u70 70) u82 82),Z1951,Z1951⟩,(R u113 (R u89 Z2934 89) 113),Z3848⟩,⟨⟨(R u32 Z1221 32),(R Z6092 u70 70),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2167,Z7133,Z2167,Z2167⟩,(R Z3157 u117 117),Z4295⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4775,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u32 Z1575 32),Z6564,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),(R Z7556 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3433⟩,⟨⟨(R Z591 u10 10),Z5505,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R Z1812 u103 103) u115 115),(R Z6800 u82 82),(R (R Z1812 u103 103) u115 115),(R (R Z1812 u103 103) u115 115)⟩,⟨Z2749,Z7799,Z2749,Z2749⟩,Z3697⟩,⟨⟨Z1034,Z5864,Z1034,Z1034⟩,⟨Z1989,(R Z6993 u70 70),Z1989,Z1989⟩,(R Z2994 u114 114),Z3874⟩,⟨⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z6145,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨Z2200,Z7157,Z2200,Z2200⟩,Z3208,Z4375⟩⟩,⟨⟨⟨Z320,Z4957,Z320,Z320⟩,⟨(R u96 Z1608 96),Z6612,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2409 48),(R Z7601 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3498⟩,⟨⟨Z671,Z5671,Z671,Z671⟩,⟨Z1851,Z6856,Z1851,Z1851⟩,Z2797,Z3762⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R Z5977 u83 83),(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨(R u48 Z2047 48),(R Z7011 u70 70),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3049 u115 115),Z4015⟩,⟨⟨Z1380,Z6284,Z1380,Z1380⟩,⟨Z2237,(R Z7326 u83 83),Z2237,Z2237⟩,Z3253,(R Z4560 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z4663,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u96 Z1452 96),(R Z6385 u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2285 112),(R Z7525 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3323⟩,⟨⟨(R Z403 u70 70),Z5281,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1658 96),Z6696,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2479 112),Z7749,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3614⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5774,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1922 u117 117),(R Z6896 u70 70),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z2878,Z3822⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z6062 u70 70),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R Z2135 u73 73),(R Z7093 u82 82),(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3109,Z4184⟩⟩,⟨⟨⟨Z187,Z4724,Z187,Z187⟩,⟨(R u32 Z1533 32),(R Z6442 u83 83),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2338,(R Z7541 u82 82),Z2338,Z2338⟩,Z3385⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5427,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1737 u50 50),Z6740,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7775,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3654⟩,⟨⟨Z991,(R Z5832 u103 103),Z991,Z991⟩,⟨Z1962,(R (R Z6957 u70 70) u82 82),Z1962,Z1962⟩,Z2946,Z3855⟩,⟨⟨(R u96 Z1236 96),(R Z6114 u82 82),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u74 Z2171 74),Z7139,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3167,Z4303⟩⟩,⟨⟨⟨Z261,(R Z4805 u103 103),Z261,Z261⟩,⟨(R u32 Z1580 32),Z6574,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2377 112),(R Z7564 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3439⟩,⟨⟨(R u77 Z647 77),Z5555,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1821,(R Z6808 u83 83),Z1821,Z1821⟩,⟨(R (R Z2756 u50 50) u53 53),Z7803,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3704⟩,⟨⟨(R u21 Z1045 21),Z5869,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1996,(R Z6997 u70 70),Z1996,Z1996⟩,Z3006,Z3880⟩,⟨⟨Z1325,Z6156,Z1325,Z1325⟩,⟨Z2205,Z7162,Z2205,Z2205⟩,Z3223,Z4400⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u103 103),Z5056,(R (R Z348 u67 67) u103 103),(R (R Z348 u67 67) u103 103)⟩,⟨(R u32 Z1642 32),Z6628,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2430 112),(R Z7613 u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3505⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z5701,(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,⟨Z1859,Z6863,Z1859,Z1859⟩,(R (R Z2813 u51 51) u53 53),Z3767⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z6002,(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨(R u112 Z2070 112),(R Z7017 u70 70),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3054,Z4036⟩,⟨⟨(R u89 Z1398 89),(R Z6361 u82 82),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2241,Z7366,Z2241,Z2241⟩,Z3262,Z4575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4683,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1475 21),(R Z6416 u83 83),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2300,(R Z7529 u82 82),Z2300,Z2300⟩,Z3327⟩,⟨⟨(R u74 Z498 74),Z5362,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6712,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2483 112),Z7755,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3619⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5785,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1930,(R (R Z6919 u70 70) u83 83),Z1930,Z1930⟩,Z2891,Z3827⟩,⟨⟨Z1201,(R Z6068 u70 70),Z1201,Z1201⟩,⟨Z2141,(R Z7099 u83 83),Z2141,Z2141⟩,(R (R Z3130 u53 53) u57 57),Z4255⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4736,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1547 96),Z6538,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2342,(R Z7545 u82 82),Z2342,Z2342⟩,Z3397⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z5473 u103 103),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R (R Z1762 u66 66) u114 114),Z6745,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨Z2673,Z7781,Z2673,Z2673⟩,Z3663⟩,⟨⟨Z997,Z5848,Z997,Z997⟩,⟨(R Z1973 u70 70),(R (R Z6963 u70 70) u83 83),(R Z1973 u70 70),(R Z1973 u70 70)⟩,Z2965,Z3860⟩,⟨⟨(R u96 Z1244 96),Z6129,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2179,Z7146,Z2179,Z2179⟩,Z3182,Z4327⟩⟩,⟨⟨⟨Z266,(R Z4818 u103 103),Z266,Z266⟩,⟨(R u96 Z1600 96),Z6592,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),(R Z7589 u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3456⟩,⟨⟨(R u77 Z658 77),Z5581,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨Z1839,(R Z6817 u83 83),Z1839,Z1839⟩,⟨(R (R Z2781 u114 114) u117 117),Z7818,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3733⟩,⟨⟨Z1095,Z5914,Z1095,Z1095⟩,⟨Z2002,(R Z7001 u70 70),Z2002,Z2002⟩,(R (R Z3021 u51 51) u57 57),Z3886⟩,⟨⟨(R u89 Z1337 89),(R Z6238 u82 82),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2223,(R Z7310 u82 82),Z2223,Z2223⟩,Z3234,Z4416⟩⟩,⟨⟨⟨Z354,(R Z5094 u103 103),Z354,Z354⟩,⟨(R u96 Z1646 96),Z6646,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2457 48),(R Z7627 u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3517⟩,⟨⟨Z742,Z5707,Z742,Z742⟩,⟨Z1870,Z6870,Z1870,Z1870⟩,(R (R Z2838 u103 103) u115 115),Z3774⟩,⟨⟨(R u21 Z1152 21),Z6012,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u112 Z2076 112),(R Z7054 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3075,Z4047⟩,⟨⟨(R Z1411 u83 83),(R Z6366 u82 82),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u48 Z2248 48),(R (R Z7492 u82 82) u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3283 32) 48),Z4584⟩⟩⟩,⟨⟨⟨⟨Z154,Z4703,Z154,Z154⟩,⟨(R u89 Z1499 89),(R Z6425 u83 83),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R Z2317 u13 13),(R Z7533 u82 82),(R Z2317 u13 13),(R Z2317 u13 13)⟩,Z3335⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5381,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6721 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z7765,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3639⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z5794 u103 103),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1934,(R (R Z6949 u70 70) u82 82),Z1934,Z1934⟩,(R u113 Z2927 113),Z3831⟩,⟨⟨(R u32 Z1215 32),(R Z6076 u70 70),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2158 u10 10),(R Z7105 u83 83),(R Z2158 u10 10),(R Z2158 u10 10)⟩,(R Z3152 u117 117),(R Z4283 u103 103)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4754,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1559 96),Z6552,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),(R Z7549 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3427⟩,⟨⟨Z565,(R Z5484 u103 103),Z565,Z565⟩,⟨(R Z1787 u3 3),(R Z6796 u82 82),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7790,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3675⟩,⟨⟨Z1005,Z5858,Z1005,Z1005⟩,⟨Z1978,(R (R Z6968 u70 70) u83 83),Z1978,Z1978⟩,(R (R Z2971 u50 50) u57 57),Z3868⟩,⟨⟨(R u89 Z1287 89),Z6136,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2189,Z7152,Z2189,Z2189⟩,Z3201,Z4359⟩⟩,⟨⟨⟨Z300,Z4900,Z300,Z300⟩,⟨(R u96 Z1604 96),Z6602,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2403 48),(R Z7593 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3488⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z5597,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨Z1846,Z6848,Z1846,Z1846⟩,⟨(R Z2786 u114 114),Z7836,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3758⟩,⟨⟨(R u21 Z1103 21),Z5938,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u48 Z2038 48),(R Z7005 u70 70),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3032,Z3988⟩,⟨⟨Z1360,Z6264,Z1360,Z1360⟩,⟨Z2232,(R Z7314 u82 82),Z2232,Z2232⟩,Z3249,Z4500⟩⟩,⟨⟨⟨Z360,(R Z5157 u103 103),Z360,Z360⟩,⟨(R u96 Z1650 96),Z6660,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2471 48),Z7741,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3525⟩,⟨⟨Z749,Z5743,Z749,Z749⟩,⟨(R Z1892 u53 53),(R Z6885 u70 70),(R Z1892 u53 53),(R Z1892 u53 53)⟩,Z2843,Z3799⟩,⟨⟨(R u21 Z1163 21),(R Z6032 u70 70),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z7082 u82 82) u83 83),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3081,Z4124⟩,⟨⟨(R u32 Z1426 32),(R Z6370 u82 82),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),(R (R Z7496 u82 82) u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3309 96) 112),(R Z4624 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4647 u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z1446 96),(R Z6377 u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),(R Z7522 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3320⟩,⟨⟨Z385,Z5192,Z385,Z385⟩,⟨(R u96 Z1655 96),Z6684,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2476 112),Z7746,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3589⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5751,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1906,(R Z6893 u70 70),Z1906,Z1906⟩,Z2866,Z3817⟩,⟨⟨Z1194,(R (R Z6048 u70 70) u82 82),Z1194,Z1194⟩,⟨(R Z2131 u73 73),(R Z7089 u82 82),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3104,Z4164⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4719,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1520 32),(R Z6435 u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2333,(R Z7538 u82 82),Z2333,Z2333⟩,Z3375⟩,⟨⟨Z518,Z5417,Z518,Z518⟩,⟨(R Z1733 u50 50),(R Z6730 u70 70),(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨Z2646,Z7772,Z2646,Z2646⟩,Z3649⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5813,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1953,(R (R Z6954 u70 70) u82 82),Z1953,Z1953⟩,(R u113 Z2936 113),Z3850⟩,⟨⟨(R u96 Z1229 96),(R Z6096 u70 70),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2168,Z7136,Z2168,Z2168⟩,Z3158,Z4296⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4799,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1576 32),Z6568,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2364 48),(R Z7558 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3434⟩,⟨⟨(R u74 Z593 74),Z5507,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R (R (R Z1814 u67 67) u103 103) u115 115),(R Z6802 u82 82),(R (R (R Z1814 u67 67) u103 103) u115 115),(R (R (R Z1814 u67 67) u103 103) u115 115)⟩,⟨Z2750,Z7800,Z2750,Z2750⟩,Z3699⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5865,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1990,(R Z6994 u70 70),Z1990,Z1990⟩,(R Z2997 u114 114),Z3875⟩,⟨⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z6148,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨Z2201,Z7158,Z2201,Z2201⟩,Z3210,Z4384⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5001,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1628 32),Z6616,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2410 48),(R Z7603 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3500⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5679,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨Z1854,Z6857,Z1854,Z1854⟩,Z2807,Z3763⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z5978 u83 83),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u48 Z2048 48),(R Z7013 u70 70),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3050 u115 115),(R Z4019 u103 103)⟩,⟨⟨Z1385,(R (R Z6349 u82 82) u83 83),Z1385,Z1385⟩,⟨Z2238,Z7353,Z2238,Z2238⟩,Z3254,Z4563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4667,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1457 96),(R Z6396 u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2286 112),(R Z7526 u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3324⟩,⟨⟨Z404,Z5303,Z404,Z404⟩,⟨Z1659,Z6700,Z1659,Z1659⟩,⟨(R u112 Z2480 112),Z7750,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3615⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5777,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z6897 u70 70),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,Z2879,Z3823⟩,⟨⟨(R Z1198 u85 85),(R Z6063 u70 70),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2136,(R Z7094 u82 82),Z2136,Z2136⟩,Z3115,Z4188⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4727,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1534 32),(R Z6448 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u77 Z2339 77),(R Z7542 u82 82),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3388⟩,⟨⟨Z544,Z5429,Z544,Z544⟩,⟨Z1749,Z6742,Z1749,Z1749⟩,⟨(R (R Z2650 u50 50) u51 51),Z7776,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3656⟩,⟨⟨Z992,(R Z5833 u103 103),Z992,Z992⟩,⟨Z1967,(R (R Z6958 u70 70) u82 82),Z1967,Z1967⟩,Z2958,Z3856⟩,⟨⟨(R u96 Z1238 96),(R Z6116 u82 82),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u74 Z2172 74),Z7140,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3175,Z4307⟩⟩,⟨⟨⟨Z262,Z4807,Z262,Z262⟩,⟨(R u32 Z1581 32),Z6580,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2385 112),(R Z7565 u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3452⟩,⟨⟨(R u77 Z652 77),(R Z5562 u103 103),(R u77 Z652 77),(R u77 Z652 77)⟩,⟨Z1822,(R Z6811 u83 83),Z1822,Z1822⟩,⟨(R (R Z2757 u50 50) u53 53),Z7809,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3706⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5870,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1998,(R Z6998 u70 70),Z1998,Z1998⟩,Z3009,Z3881⟩,⟨⟨(R (R Z1330 u10 10) u25 25),Z6160,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2208,Z7165,Z2208,Z2208⟩,Z3224,Z4404⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u103 103),Z5058,(R (R Z349 u67 67) u103 103),(R (R Z349 u67 67) u103 103)⟩,⟨(R u96 Z1643 96),Z6634,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2433 112),(R Z7614 u83 83),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3506⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z5703,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,⟨Z1860,Z6864,Z1860,Z1860⟩,(R (R (R Z2834 u103 103) u115 115) u117 117),Z3769⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z6004,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u112 Z2071 112),(R Z7018 u70 70),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3060,Z4039⟩,⟨⟨(R u89 Z1399 89),(R Z6362 u82 82),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2242,Z7370,Z2242,Z2242⟩,Z3264,Z4576⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4688,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1481 21),(R Z6418 u83 83),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2306,(R Z7530 u82 82),Z2306,Z2306⟩,Z3328⟩,⟨⟨(R u74 Z501 74),Z5368,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6713 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2484 112),Z7757,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3620⟩,⟨⟨Z895,Z5788,Z895,Z895⟩,⟨Z1931,(R Z6922 u70 70),Z1931,Z1931⟩,Z2892,Z3828⟩,⟨⟨(R u32 Z1206 32),(R Z6070 u70 70),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2142,(R Z7100 u83 83),Z2142,Z2142⟩,(R (R Z3131 u53 53) u57 57),Z4260⟩⟩,⟨⟨⟨Z194,Z4742,Z194,Z194⟩,⟨(R u96 Z1549 96),Z6539,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2348,(R Z7546 u82 82),Z2348,Z2348⟩,Z3422⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5478,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R (R Z1763 u66 66) u114 114),Z6747,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R (R Z2675 u114 114) u115 115),Z7782,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3665⟩,⟨⟨Z999,Z5849,Z999,Z999⟩,⟨(R Z1974 u70 70),(R (R Z6964 u70 70) u83 83),(R Z1974 u70 70),(R Z1974 u70 70)⟩,(R (R Z2967 u50 50) u57 57),Z3861⟩,⟨⟨(R u96 Z1245 96),Z6130,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2180 74),Z7147,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3184,Z4348⟩⟩,⟨⟨⟨Z267,Z4848,Z267,Z267⟩,⟨(R u96 Z1601 96),Z6598,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),(R Z7590 u83 83),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3460⟩,⟨⟨(R u77 Z659 77),Z5582,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨Z1840,Z6840,Z1840,Z1840⟩,⟨(R (R Z2782 u114 114) u117 117),Z7819,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3735⟩,⟨⟨(R u21 Z1099 21),Z5922,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2030,(R Z7002 u70 70),Z2030,Z2030⟩,(R (R Z3023 u51 51) u57 57),Z3975⟩,⟨⟨(R u89 (R u74 Z1339 74) 89),Z6254,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2226,(R Z7311 u82 82),Z2226,Z2226⟩,Z3235,Z4463⟩⟩,⟨⟨⟨Z356,Z5106,Z356,Z356⟩,⟨(R u96 Z1647 96),Z6648,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2460 48),Z7733,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3519⟩,⟨⟨(R Z746 u13 13),Z5721,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨Z1871,Z6871,Z1871,Z1871⟩,(R (R (R Z2839 u103 103) u115 115) u117 117),Z3793⟩,⟨⟨(R u21 Z1159 21),Z6020,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2084,Z7060,Z2084,Z2084⟩,Z3077,Z4055⟩,⟨⟨(R u32 Z1418 32),(R Z6367 u82 82),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2253 48),(R (R Z7493 u82 82) u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u48 (R u32 Z3284 32) 48),Z4607⟩⟩⟩,⟨⟨⟨⟨Z158,Z4707,Z158,Z158⟩,⟨(R u77 Z1502 77),(R Z6426 u83 83),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R Z2319 u13 13),(R Z7534 u82 82),(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3337⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5410,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6722 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),Z7768,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3641⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5803,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1943,(R (R Z6950 u70 70) u82 82),Z1943,Z1943⟩,(R u113 (R u89 Z2928 89) 113),Z3832⟩,⟨⟨(R u32 Z1216 32),(R Z6080 u70 70),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2159 u10 10),Z7128,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R Z3153 u117 117),(R Z4284 u103 103)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R Z4760 u103 103),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1560 96),Z6553,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2359 48),(R Z7550 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3428⟩,⟨⟨Z574,(R Z5487 u103 103),Z574,Z574⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z6797 u82 82),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R Z2679 u115 115),Z7793,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3680⟩,⟨⟨Z1009,Z5859,Z1009,Z1009⟩,⟨Z1980,(R (R Z6969 u70 70) u83 83),Z1980,Z1980⟩,Z2982,Z3869⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6138,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2191,Z7153,Z2191,Z2191⟩,Z3205,Z4363⟩⟩,⟨⟨⟨Z308,Z4903,Z308,Z308⟩,⟨(R u96 Z1605 96),Z6603,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2406 48),(R Z7598 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3491⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5643,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨Z1847,Z6849,Z1847,Z1847⟩,Z2787,Z3759⟩,⟨⟨(R u21 Z1104 21),(R Z5956 u70 70),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u48 Z2039 48),(R Z7008 u70 70),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3044,Z3996⟩,⟨⟨Z1369,Z6266,Z1369,Z1369⟩,⟨Z2233,(R Z7316 u82 82),Z2233,Z2233⟩,Z3250,Z4511⟩⟩,⟨⟨⟨Z366,Z5161,Z366,Z366⟩,⟨(R u96 Z1651 96),Z6664,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2472 112),Z7742,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3536⟩,⟨⟨(R u77 Z761 77),Z5744,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1893,(R (R Z6887 u70 70) u82 82),Z1893,Z1893⟩,Z2852,Z3800⟩,⟨⟨(R u21 Z1164 21),(R Z6038 u70 70),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z7085 u82 82),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3092,Z4132⟩,⟨⟨(R u32 Z1431 32),(R Z6371 u82 82),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2261 48),(R (R Z7497 u82 82) u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3310 96) 112),(R Z4636 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z4659,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R u96 Z1450 96),(R Z6380 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2280 112),(R Z7523 u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3321⟩,⟨⟨(R Z400 u70 70),Z5213,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u96 Z1656 96),Z6688,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2477 112),Z7747,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3591⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5757,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1918 u103 103) u117 117),(R Z6894 u70 70),(R (R Z1918 u103 103) u117 117),(R (R Z1918 u103 103) u117 117)⟩,Z2867,Z3820⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z6050 u70 70) u83 83),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R Z2133 u73 73),(R Z7091 u82 82),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3105,Z4168⟩⟩,⟨⟨⟨Z184,Z4720,Z184,Z184⟩,⟨(R u32 Z1523 32),(R Z6436 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u77 Z2334 77),(R Z7539 u82 82),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3378⟩,⟨⟨Z519,Z5422,Z519,Z519⟩,⟨(R Z1735 u50 50),(R Z6735 u83 83),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2647,Z7773,Z2647,Z2647⟩,Z3651⟩,⟨⟨Z989,Z5814,Z989,Z989⟩,⟨Z1955,(R (R Z6955 u70 70) u82 82),Z1955,Z1955⟩,(R u113 (R u89 Z2937 89) 113),Z3852⟩,⟨⟨(R u96 Z1232 96),(R Z6098 u70 70),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u74 Z2169 74),Z7137,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3163,Z4299⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4801,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u32 Z1577 32),Z6570,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2375 112),(R Z7559 u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3436⟩,⟨⟨Z616,Z5508,Z616,Z616⟩,⟨(R (R (R Z1817 u67 67) u103 103) u115 115),(R Z6804 u82 82),(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R (R Z1817 u67 67) u103 103) u115 115)⟩,⟨Z2754,Z7801,Z2754,Z2754⟩,Z3701⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5866,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1991,(R Z6995 u70 70),Z1991,Z1991⟩,Z2999,Z3876⟩,⟨⟨Z1307,Z6152,Z1307,Z1307⟩,⟨Z2203,Z7160,Z2203,Z2203⟩,Z3211,(R Z4392 u103 103)⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5047,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1629 32),Z6620,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2411 48),(R Z7605 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3501⟩,⟨⟨(R Z695 u13 13),Z5692,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1856,Z6858,Z1856,Z1856⟩,(R (R Z2809 u51 51) u53 53),Z3764⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),(R Z5980 u83 83),(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨(R u48 Z2050 48),(R Z7014 u70 70),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3051 u115 115),(R Z4020 u103 103)⟩,⟨⟨(R u89 Z1389 89),(R (R Z6351 u82 82) u83 83),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2239,Z7354,Z2239,Z2239⟩,Z3258,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4671,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1458 96),(R Z6412 u83 83),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),(R Z7527 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3325⟩,⟨⟨(R Z405 u70 70),Z5309,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6704,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2481 112),Z7752,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3617⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5778,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1924,(R Z6899 u70 70),Z1924,Z1924⟩,Z2887,Z3825⟩,⟨⟨(R Z1199 u83 83),(R Z6064 u70 70),(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2138,(R Z7097 u83 83),Z2138,Z2138⟩,Z3121,Z4207⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4732,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1535 32),Z6533,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u77 Z2340 77),(R Z7543 u82 82),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3394⟩,⟨⟨Z545,Z5430,Z545,Z545⟩,⟨(R Z1759 u114 114),Z6743,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7777,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3658⟩,⟨⟨Z993,(R Z5836 u103 103),Z993,Z993⟩,⟨Z1971,(R (R Z6961 u70 70) u83 83),Z1971,Z1971⟩,Z2959,Z3857⟩,⟨⟨(R u96 Z1241 96),(R Z6118 u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2176,Z7141,Z2176,Z2176⟩,Z3179,Z4308⟩⟩,⟨⟨⟨Z263,Z4808,Z263,Z263⟩,⟨(R u32 Z1582 32),Z6584,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2386 112),(R Z7566 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3454⟩,⟨⟨(R u77 Z653 77),(R Z5563 u103 103),(R u77 Z653 77),(R u77 Z653 77)⟩,⟨Z1828,(R Z6812 u83 83),Z1828,Z1828⟩,⟨(R (R Z2759 u50 50) u53 53),Z7810,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3708⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5871,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1999,(R Z6999 u70 70),Z1999,Z1999⟩,Z3018,Z3882⟩,⟨⟨(R Z1333 u10 10),Z6162,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2209,Z7166,Z2209,Z2209⟩,Z3229,Z4408⟩⟩,⟨⟨⟨(R (R Z351 u67 67) u103 103),Z5064,(R (R Z351 u67 67) u103 103),(R (R Z351 u67 67) u103 103)⟩,⟨(R u96 Z1644 96),Z6636,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2434 112),(R Z7616 u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3510⟩,⟨⟨Z724,Z5704,Z724,Z724⟩,⟨Z1865,Z6865,Z1865,Z1865⟩,(R (R Z2835 u115 115) u117 117),Z3771⟩,⟨⟨Z1148,Z6005,Z1148,Z1148⟩,⟨(R u112 Z2073 112),(R Z7022 u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3061,Z4043⟩,⟨⟨(R u89 Z1402 89),(R Z6363 u82 82),(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u48 Z2243 48),Z7373,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3274 32) 48),Z4579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4696,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1489 u13 13) u25 25),(R Z6420 u83 83),(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨Z2312,(R Z7531 u82 82),Z2312,Z2312⟩,Z3331⟩,⟨⟨(R u74 Z504 74),Z5371,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6717 u70 70) u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2485 112),Z7761,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3632⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z5790 u103 103),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1932,(R Z6924 u70 70),Z1932,Z1932⟩,(R u113 Z2921 113),Z3829⟩,⟨⟨(R u32 Z1210 32),(R Z6072 u70 70),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2144,(R Z7101 u83 83),Z2144,Z2144⟩,Z3141,Z4275⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4746,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1556 96),Z6540,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),(R Z7547 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3424⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5479,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1765,(R Z6765 u82 82),Z1765,Z1765⟩,⟨(R (R Z2676 u114 114) u115 115),Z7784,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3668⟩,⟨⟨Z1002,Z5852,Z1002,Z1002⟩,⟨(R Z1975 u70 70),(R (R Z6965 u70 70) u83 83),(R Z1975 u70 70),(R Z1975 u70 70)⟩,(R (R Z2968 u50 50) u57 57),Z3863⟩,⟨⟨(R u96 Z1247 96),Z6131,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u74 Z2182 74),Z7148,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3189,Z4351⟩⟩,⟨⟨⟨Z270,(R Z4868 u103 103),Z270,Z270⟩,⟨(R u96 Z1602 96),Z6600,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2401,(R Z7591 u83 83),Z2401,Z2401⟩,Z3462⟩,⟨⟨(R u77 Z660 77),Z5585,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1843,Z6841,Z1843,Z1843⟩,⟨(R (R Z2783 u114 114) u117 117),Z7820,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3738⟩,⟨⟨(R u21 Z1101 21),Z5930,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2032 48),(R Z7003 u70 70),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z3025 u51 51) u57 57),Z3983⟩,⟨⟨(R u89 Z1340 89),Z6258,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2229,(R Z7312 u82 82),Z2229,Z2229⟩,Z3236,(R Z4483 u103 103)⟩⟩,⟨⟨⟨Z357,(R Z5107 u103 103),Z357,Z357⟩,⟨(R u96 Z1648 96),Z6652,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2461 48),Z7734,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3521⟩,⟨⟨(R Z747 u13 13),Z5734,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1873,Z6873,Z1873,Z1873⟩,Z2840,Z3794⟩,⟨⟨(R u21 Z1160 21),Z6024,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2105 u9 9),Z7063,(R Z2105 u9 9),(R Z2105 u9 9)⟩,Z3078,Z4067⟩,⟨⟨(R u32 Z1420 32),(R Z6368 u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2254 48),(R (R Z7494 u82 82) u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u112 (R u96 Z3300 96) 112),Z4611⟩⟩⟩,⟨⟨⟨⟨Z159,Z4711,Z159,Z159⟩,⟨(R u89 Z1505 89),(R Z6428 u83 83),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2327,(R Z7535 u82 82),Z2327,Z2327⟩,Z3339⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5411,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1712,(R Z6723 u70 70),Z1712,Z1712⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z7769,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117)⟩,Z3642⟩,⟨⟨Z941,Z5807,Z941,Z941⟩,⟨Z1944,(R (R Z6951 u70 70) u82 82),Z1944,Z1944⟩,(R u113 Z2930 113),Z3842⟩,⟨⟨(R u32 Z1218 32),(R Z6084 u70 70),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2162 u10 10),Z7129,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R Z3155 u117 117),Z4288⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4762,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1561 96),Z6556,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2360 48),(R Z7551 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3430⟩,⟨⟨(R Z588 u10 10),Z5500,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6798 u82 82),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2734,Z7797,Z2734,Z2734⟩,Z3682⟩,⟨⟨Z1014,Z5862,Z1014,Z1014⟩,⟨Z1981,(R (R Z6970 u70 70) u83 83),Z1981,Z1981⟩,Z2988,Z3870⟩,⟨⟨(R u89 (R Z1302 u81 81) 89),Z6140,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2192,Z7154,Z2192,Z2192⟩,Z3206,Z4364⟩⟩,⟨⟨⟨Z309,Z4906,Z309,Z309⟩,⟨(R u96 Z1606 96),Z6604,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2407 48),(R Z7599 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3495⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z5649,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨Z1848,Z6851,Z1848,Z1848⟩,Z2795,Z3760⟩,⟨⟨(R u21 Z1105 21),Z5957,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u48 Z2041 48),(R Z7009 u70 70),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3046 u115 115),Z4003⟩,⟨⟨Z1370,Z6272,Z1370,Z1370⟩,⟨Z2235,(R Z7318 u82 82),Z2235,Z2235⟩,Z3251,Z4512⟩⟩,⟨⟨⟨Z377,Z5179,Z377,Z377⟩,⟨(R u96 Z1652 96),Z6672,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2473 112),Z7743,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3564⟩,⟨⟨(R u77 Z765 77),Z5748,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R Z1894 u53 53),(R (R Z6888 u70 70) u83 83),(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2853,Z3810⟩,⟨⟨Z1167,(R Z6040 u70 70),Z1167,Z1167⟩,⟨Z2110,(R Z7086 u82 82),Z2110,Z2110⟩,Z3099,Z4136⟩,⟨⟨(R u32 Z1432 32),(R Z6372 u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2269 112),(R (R Z7498 u82 82) u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3317,(R Z4639 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20696 ok20696)
