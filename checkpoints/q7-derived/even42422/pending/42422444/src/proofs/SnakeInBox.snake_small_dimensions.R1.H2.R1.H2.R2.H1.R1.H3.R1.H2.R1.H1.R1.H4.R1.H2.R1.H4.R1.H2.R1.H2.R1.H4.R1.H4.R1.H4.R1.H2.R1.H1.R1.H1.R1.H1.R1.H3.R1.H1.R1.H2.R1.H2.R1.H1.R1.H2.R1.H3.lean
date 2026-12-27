import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s15455 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 909817289648668680) (lf 1138823) (lf 1138823)) (lf 3825541145) (lf 8523604055) (lf 7895990173451506008088)) (node (node (lf 44531361898505) (lf 891797393312530452) (lf 44531361898505) (lf 44531361898505)) (lf 1515681) (lf 136905641074869) (lf 8043564128240474112028)) (node (node (lf 15944730714125) (lf 9076707901557701165092) (lf 15944730714125) (lf 15944730714125)) (lf 1695823) (lf 3440925) (lf 981879285088993324)) (node (lf 376876) (lf 9076798002144061571222) (lf 7379409277394614468624) (lf 90170758299668))) (node (node (node (lf 565285) (lf 693631310173995020) (lf 565285) (lf 565285)) (lf 11585104751533025091610) (lf 106390194915959185433296928) (lf 9150404799263056248856)) (node (node (lf 30238650343447) (lf 1098969576328445972) (lf 30238650343447) (lf 30238650343447)) (lf 5235081287) (lf 13872528070710125068344) (lf 8043744272225569259548)) (node (lf 52228882915343) (lf 5436416017) (lf 3440961) (lf 8043699252721969889338)) (node (lf 104465350049934) (lf 16711885013) (lf 7896134284241535614992) (lf 1107974029354909722))) (node (node (node (lf 10403029131) (lf 9076680866765797359628) (lf 10403029131) (lf 10403029131)) (lf 8389107757) (lf 1892519) (lf 8043708241229526974488)) (node (node (lf 84628054252200188107210760) (lf 1126015363751493652) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 8486466157489704943750) (lf 68727732084829) (lf 783713205037154334)) (node (lf 270353) (lf 102762974726248130400518164) (lf 3539297) (lf 88520752545800)) (node (lf 133053390684306) (lf 138003676356819) (lf 6862900447727854010392) (lf 76967156219912))) (node (node (node (lf 918828892453732493) (lf 7231862345302922264590) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819325111) (lf 1679533) (lf 6862900449926877265948)) (node (node (lf 102815008792731) (lf 7748371185964799000602) (lf 102815008792731) (lf 102815008792731)) (lf 8634058124478226456770) (lf 3482023) (lf 8043699237328807100446)) (node (lf 96218610196615) (lf 47834326425623) (lf 878301993096364056) (lf 891801246301208588)) (node (lf 12416639143) (lf 6241820749) (lf 7527028270378879615000) (lf 107756703088648)))) (node (node (node (node (lf 1597579) (lf 882796790993436680) (lf 1597579) (lf 1597579)) (lf 12416639129) (lf 14967070935) (lf 783709906502271000)) (node (node (lf 10738606222) (lf 1125984577425457172) (lf 10738606222) (lf 10738606222)) (lf 1663171) (lf 69827109511223) (lf 7379535384781250838556)) (node (node (lf 85837127663781805736280084) (lf 9076680881059448520742) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 5302181903) (lf 3408159) (lf 837765196658720814)) (node (lf 3020201997) (lf 1777753) (lf 6420241635954756255760) (lf 111061479538708))) (node (node (node (lf 11208417415) (lf 891789696731086860) (lf 11208417415) (lf 11208417415)) (lf 16845889723) (lf 1810649) (lf 7600896311467144855576)) (node (node (lf 29688827412503) (lf 945863679390810132) (lf 29688827412503) (lf 29688827412503)) (lf 127007486189767) (lf 2056315) (lf 85770363699228)) (node (lf 86441664369572614550765582) (lf 6040485971) (lf 3547567) (lf 9150566947541339553850)) (node (lf 3288719377) (lf 16711884953) (lf 5829873772398985314328) (lf 882796797234806822))) (node (node (node (lf 13624369291) (lf 9224263826554996965388) (lf 13624369291) (lf 13624369291)) (lf 12685107357) (lf 1892553) (lf 7896161310237346398232)) (node (node (lf 972878685320454294) (lf 9224110709665224228886) (lf 972878685320454294) (lf 972878685320454294)) (lf 119310502125765) (lf 114852675792889672658288700) (lf 7896026205547059920926)) (node (lf 1319057) (lf 134704470319301) (lf 3375485) (lf 108862456250376)) (node (lf 93091568025198314593222676) (lf 138003407855771) (lf 7822131139562495524888) (lf 882782497342062600))) (node (node (node (lf 43433863553039) (lf 693636807732150292) (lf 43433863553039) (lf 43433863553039)) (lf 12819292319) (lf 16443662547) (lf 8043492070646436053020)) (node (node (lf 102814874558603) (lf 9076680874462378754074) (lf 102814874558603) (lf 102814874558603)) (lf 8634058124478159274122) (lf 3375377) (lf 981871588507598878)) (node (lf 1035927981531660455) (lf 119311441748167) (lf 878304192522305566) (lf 88520215658510)) (node (lf 12819292311) (lf 6241755165) (lf 8043537104443686584344) (lf 135247849226248)))) (node (node (node (node (lf 172041) (lf 1125991174495322120) (lf 172041) (lf 172041)) (lf 16711622837) (lf 14967038111) (lf 7896017195049270280216)) (node (node (lf 14161207443) (lf 909817289648668692) (lf 14161207443) (lf 14161207443)) (lf 5704884293) (lf 136905775538391) (lf 8043618171436002656284)) (node (node (lf 121506572230797) (lf 9224263857341322543172) (lf 121506572230797) (lf 121506572230797)) (lf 122609439694991) (lf 3506473) (lf 981880384734838830)) (node (lf 11611185293) (lf 5973385241) (lf 7822203192758487072784) (lf 909815645481811990))) (node (node (node (lf 1677860873) (lf 1125976880844013580) (lf 1677860873) (lf 1677860873)) (lf 4094124085) (lf 1925351) (lf 7822320290746845429784)) (node (node (lf 118209782145159) (lf 945864778902454292) (lf 118209782145159) (lf 118209782145159)) (lf 127007083520135) (lf 69827243499579) (lf 7379454321087469649950)) (node (lf 7010483411371519295630) (lf 8929188018558074372242) (lf 3490125) (lf 1117012562812010586)) (node (lf 12282405011) (lf 67626072694811) (lf 7379400274593406222360) (lf 1107976778603741222))) (node (node (node (lf 42334217707533) (lf 747675606019375118) (lf 42334217707533) (lf 42334217707533)) (lf 1564735) (lf 1646761) (lf 981868289972715544)) (node (node (lf 50029859676187) (lf 9076680872263355498518) (lf 50029859676187) (lf 50029859676187)) (lf 5235114059) (lf 8523833439) (lf 7822257243650597011486)) (node (lf 98967590600869) (lf 1098999269854716114) (lf 3506557) (lf 137449758998536)) (node (lf 16443220149) (lf 9224371956933029609626) (lf 711652312329994264) (lf 78066667864072))) (node (node (node (lf 113809185431687) (lf 891795194289242132) (lf 113809185431687) (lf 113809185431687)) (lf 466993) (lf 2023667) (lf 6862945485923151052828)) (node (node (lf 120409073901723) (lf 7231871364596804927524) (lf 120409073901723) (lf 120409073901723)) (lf 121509793849541) (lf 3490065) (lf 8043618178033072422952)) (node (lf 1384489) (lf 122609976631495) (lf 7895891089861657165840) (lf 882794047180668942)) (node (lf 16577388695) (lf 14832853149) (lf 6420241640352802766872) (lf 738675003700232200)))) (node (node (node (node (lf 303117) (lf 1107994367903711240) (lf 303117) (lf 303117)) (lf 1531963) (lf 761945) (lf 7600878297068635340824)) (node (node (lf 1946361877) (lf 882796790993436692) (lf 1946361877) (lf 1946361877)) (lf 112163609419970) (lf 1117028513516142774) (lf 8043681221830785957916)) (node (node (lf 1302559) (lf 9076707920249398837318) (lf 1302559) (lf 1302559)) (lf 122059683872910) (lf 3424567) (lf 8043618185729653817398)) (node (lf 3154436111) (lf 14564384969) (lf 837748703850086416) (lf 891801247240732698))) (node (node (node (lf 22541666230281) (lf 7231862344203410636812) (lf 22541666230281) (lf 22541666230281)) (lf 4094074925) (lf 1990851) (lf 900803496679899160)) (node (node (lf 7896026202252887867526) (lf 945866977925742612) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8486466157489772093634) (lf 138004951548090) (lf 8043555122140730982430)) (node (lf 1318945) (lf 64327135158341) (lf 3408225) (lf 88521021857818)) (node (lf 16308986003) (lf 138003542139091) (lf 6346391613663047041048) (lf 945864784204152902))) (node (node (node (lf 774704907479523466) (lf 1098956382188765198) (lf 774704907479523466) (lf 774704907479523466)) (lf 4228309039) (lf 16846250187) (lf 6198817663272125448220)) (node (node (lf 49481915793435) (lf 9224281846451064619030) (lf 49481915793435) (lf 49481915793435)) (lf 129207314784459) (lf 1056893) (lf 837756400431480862)) (node (lf 1368103) (lf 1761367) (lf 3539327) (lf 725164211797442572)) (node (lf 34638307581975) (lf 6241869909) (lf 6641584554839210524696) (lf 82464848642056))) (node (node (node (lf 7600842271574581174406) (lf 1125982378402168852) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1564857) (lf 2007157) (lf 8043555121041219354652)) (node (node (lf 8043618172539944263818) (lf 9076680879959936892964) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 13758980237) (lf 3490073) (lf 900812292772921384)) (node (lf 11342766245) (lf 135804653068487) (lf 7600761199080276983824) (lf 88520752545812)) (node (lf 3825655833) (lf 1826911) (lf 6862972505321892069400) (lf 909811792090447880))))) (node (node (node (node (node (lf 1204359) (lf 945846087204503560) (lf 1204359) (lf 1204359)) (lf 8120639513) (lf 8523604047) (lf 8043564126041450856472)) (node (node (lf 82209907429036952849072140) (lf 909811792090447892) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 104466222612640) (lf 134706416484532) (lf 6862999529118679597084)) (node (node (lf 51129237069837) (lf 9224281854147646013476) (lf 51129237069837) (lf 51129237069837)) (lf 5302214727) (lf 3473693) (lf 981879285223211052)) (node (lf 475180) (lf 9076770979996205891734) (lf 7895918111459421437968) (lf 91270269943828))) (node (node (node (lf 10134610055) (lf 738667307118788620) (lf 10134610055) (lf 10134610055)) (lf 12685107355) (lf 1827037) (lf 819738703387082776)) (node (node (lf 47830836387863) (lf 1125991174495322132) (lf 47830836387863) (lf 47830836387863)) (lf 5771952199) (lf 16712130805) (lf 9150566931048665137180)) (node (lf 34636696838159) (lf 1728595) (lf 3473729) (lf 8043708259921224646714)) (node (lf 12752117926) (lf 14564368537) (lf 981863891926204432) (lf 1125988427864424474))) (node (node (node (lf 13624254603) (lf 9224254819355742208012) (lf 13624254603) (lf 13624254603)) (lf 8389107741) (lf 16577781959) (lf 9150512885654113337368)) (node (node (lf 84628054252200188107194376) (lf 1126035154961088532) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1646665) (lf 68727732084797) (lf 6862999530218191224862)) (node (lf 1319071) (lf 119311307530437) (lf 3482023) (lf 90170758299656)) (node (lf 133053390700690) (lf 122610245066907) (lf 7379409281792660979736) (lf 675616911396012040))) (node (node (node (lf 1171471) (lf 7453223274187839537166) (lf 1171471) (lf 1171471)) (lf 12819325103) (lf 15705145516) (lf 7379409283991684235292)) (node (node (lf 120407194837147) (lf 9076536759274302636058) (lf 120407194837147) (lf 120407194837147)) (lf 8043708269824413548682) (lf 3514795) (lf 8043708244528061857822)) (node (lf 100616656707719) (lf 65426781003799) (lf 900827138058944536) (lf 909815644810723340)) (node (lf 12416639127) (lf 8389369941) (lf 7600815246673852039192) (lf 108856348934152)))) (node (node (node (node (lf 1597587) (lf 891803990382395400) (lf 1597587) (lf 1597587)) (lf 16711622839) (lf 14967070927) (lf 6715425574329711493144)) (node (node (lf 10738606220) (lf 747687700647411732) (lf 10738606220) (lf 10738606220)) (lf 1728707) (lf 66528440148023) (lf 7527109337371195686940)) (node (node (lf 85837127663781805736280076) (lf 9224254833649393369126) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 6375989263) (lf 3440927) (lf 7600959373956556062766)) (node (lf 11068316686594672459788) (lf 5973401685) (lf 7600833256674315042832) (lf 135250735710228))) (node (node (node (lf 13355901063) (lf 909804095509004300) (lf 13355901063) (lf 13355901063)) (lf 16845856923) (lf 1810593) (lf 7896044216647034552344)) (node (node (lf 47281013456919) (lf 1107993268392067092) (lf 47281013456919) (lf 47281013456919)) (lf 113812943986823) (lf 69827377979483) (lf 6641584558137745408030)) (node (lf 87421577519247) (lf 6040502355) (lf 3424585) (lf 981886981670387770)) (node (lf 3288702993) (lf 1794139) (lf 6198808653873847435288) (lf 891803996489564198))) (node (node (node (lf 1155085) (lf 9076743917160580661260) (lf 1155085) (lf 1155085)) (lf 12685058221) (lf 15503794345) (lf 8043744270026546003992)) (node (node (lf 118759605141657) (lf 7231871356900223533078) (lf 118759605141657) (lf 118759605141657)) (lf 13490512069) (lf 14020102025499227422780) (lf 8043600158137004769310)) (node (lf 1351717) (lf 134704738771141) (lf 3391869) (lf 111061479538696)) (node (lf 12416622757) (lf 9224371956933029675210) (lf 7895918115857467949080) (lf 891789696731021320))) (node (node (node (lf 43433863667727) (lf 738672804676943892) (lf 43433863667727) (lf 43433863667727)) (lf 12819226783) (lf 2007283) (lf 9150296715071022415900)) (node (node (lf 120407060603019) (lf 7453376403172240179226) (lf 120407060603019) (lf 120407060603019)) (lf 1679437) (lf 3408145) (lf 981871588641816606)) (node (lf 1035923583082487942) (lf 119311441748119) (lf 981891931754414110) (lf 725162012908371982)) (node (lf 16577454263) (lf 8389369885) (lf 9150341748868272947224) (lf 738672804676943880)))) (node (node (node (node (lf 303113) (lf 891820483057057800) (lf 303113) (lf 303113)) (lf 12416524441) (lf 14966972575) (lf 6863008534118911098904)) (node (node (lf 1269907) (lf 945846087204503572) (lf 1269907) (lf 1269907)) (lf 117111747322053) (lf 136905775538359) (lf 9150422815860589019164)) (node (node (lf 990895282853224602) (lf 9076707919149887209540) (lf 990895282853224602) (lf 990895282853224602)) (lf 122609439662223) (lf 3506477) (lf 95665968349230)) (node (lf 12684992653) (lf 5973286937) (lf 7895990169053459496976) (lf 1125988427595989014))) (node (node (node (lf 2751602697) (lf 7231799293808627335180) (lf 2751602697) (lf 2751602697)) (lf 4094124077) (lf 1990887) (lf 7896107267041817853976)) (node (node (lf 6715326495144419672198) (lf 1098987168514752532) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 127008023109831) (lf 68177976049722) (lf 7895963155152276619294)) (node (lf 8191075032088930599054) (lf 8929206032956583854226) (lf 3391829) (lf 119855224160346)) (node (lf 16308953269) (lf 67626072629275) (lf 7600761203478323494936) (lf 891820489163980868))) (node (node (node (lf 42334217805837) (lf 882783596853755918) (lf 42334217805837) (lf 42334217805837)) (lf 4228341815) (lf 16711753897) (lf 981868290106933272)) (node (node (lf 50031738724379) (lf 9224254824853300346902) (lf 50031738724379) (lf 50031738724379)) (lf 6040420427) (lf 8523833407) (lf 7896044219945569435678)) (node (lf 11544101029) (lf 1098997070630109380) (lf 3539325) (lf 725157614727577612)) (node (lf 16443154597) (lf 9224362949183415074970) (lf 711652312464211992) (lf 738668406630367240))) (node (node (node (lf 6420178585566483398790) (lf 909809593067159572) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1056817) (lf 16846315731) (lf 7379454319987958022172)) (node (node (lf 6862900449933387776138) (lf 9224119724561060380708) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 13758980293) (lf 3522833) (lf 7822320299542938452008)) (node (lf 10920724719606218145800) (lf 122609976631447) (lf 5829873768000938803216) (lf 891801246435426318)) (node (lf 9076653869361651826838) (lf 14832804045) (lf 7600833261072361553944) (lf 747682203089190920)))) (node (node (node (node (lf 565261) (lf 1126010965704917000) (lf 565261) (lf 565261)) (lf 8254890043) (lf 761937) (lf 7822239225953552613400)) (node (node (lf 29139004497941) (lf 891803990382395412) (lf 29139004497941) (lf 29139004497941)) (lf 116561655931074) (lf 1117028513516011702) (lf 8043699236229295472668)) (node (node (lf 17044242358287) (lf 9224281872839343685702) (lf 17044242358287) (lf 17044242358287)) (lf 122059683840142) (lf 3359035) (lf 981884782647132214)) (node (lf 385063) (lf 16711885015) (lf 837748703984304144) (lf 909815645750247450))) (node (node (node (lf 40133852274697) (lf 7453223273088327909388) (lf 40133852274697) (lf 40133852274697)) (lf 4094074909) (lf 133056612319426) (lf 900803496814116888)) (node (node (lf 7896026205551489900678) (lf 1098989367538040852) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 7896134315035445444742) (lf 138004951417018) (lf 7379481342685233922078)) (node (lf 270367) (lf 46734814781461) (lf 3440993) (lf 88520081375240)) (node (lf 102266796671122) (lf 121510733439131) (lf 6420178589958019465240) (lf 1107994370789785670))) (node (node (node (lf 918820095555379338) (lf 1107963581577723918) (lf 918820095555379338) (lf 918820095555379338)) (lf 8523341879) (lf 1925325) (lf 6346391615862070296604)) (node (node (lf 49481915809819) (lf 6125057707475405668378) (lf 49481915809819) (lf 49481915809819)) (lf 120410282221707) (lf 1056889) (lf 837756400565698590)) (node (lf 3087335463) (lf 48934106587159) (lf 878288798956634136) (lf 738678858970333196)) (node (lf 65425170161687) (lf 6241869901) (lf 6715371531134182948888) (lf 84664140333064))) (node (node (node (lf 1187857) (lf 738675003700232212) (lf 1187857) (lf 1187857)) (lf 1564833) (lf 68727597867093) (lf 774704906136551452)) (node (node (lf 8043618171440365453450) (lf 9224254832549881741348) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 14832738501) (lf 3522841) (lf 7896134297435675148328)) (node (lf 12416524455) (lf 135804116066455) (lf 8043483056850111528976) (lf 82472029306900)) (node (lf 8120639543) (lf 6376087639) (lf 7379481339386699038744) (lf 747687700647411720))))) (node (node (node (node (node (lf 1597575) (lf 1107975676205760520) (lf 1597575) (lf 1597575)) (lf 12416639157) (lf 6375989279) (lf 9150368770466037219352)) (node (node (lf 82209907429036952849072136) (lf 1098962979258581012) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1614019) (lf 2023543) (lf 8043591149838238384156)) (node (node (lf 85835946946058649289785356) (lf 9224317882944665042980) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 43435743043599) (lf 3490077) (lf 8043618181331607306286)) (node (lf 475182) (lf 9076798002144061472918) (lf 8043492064049366286352) (lf 107762944606228))) (node (node (node (lf 11208351879) (lf 747674506507747340) (lf 11208351879) (lf 11208351879)) (lf 16845873339) (lf 1827033) (lf 819738703521300504)) (node (node (lf 47832447000599) (lf 891820483057057812) (lf 47832447000599) (lf 47832447000599)) (lf 5772001351) (lf 16712130745) (lf 981870488995971100)) (node (lf 52228882882575) (lf 50033618231379) (lf 3506497) (lf 8043735281518988918842)) (node (lf 12752117902) (lf 16711885001) (lf 981863892060422160) (lf 747687708901818404))) (node (node (node (lf 10403045515) (lf 7453376395475658784780) (lf 10403045515) (lf 10403045515)) (lf 12685107381) (lf 16577781927) (lf 927825094444171288)) (node (node (lf 101165808427158) (lf 9076491721079005593622) (lf 101165808427158) (lf 101165808427158)) (lf 12101460473106039095304) (lf 14020102025499227619420) (lf 8043591150937750011934)) (node (lf 1319069) (lf 134704738771155) (lf 3408249) (lf 91270269943816)) (node (lf 64324987297813) (lf 138003407855819) (lf 7526983234382605828120) (lf 738667307118723080))) (node (node (node (lf 25840603766799) (lf 7231871352502177021966) (lf 25840603766799) (lf 25840603766799)) (lf 12819325087) (lf 8456355886) (lf 7526983236581629083676)) (node (node (lf 102814874558611) (lf 9224110711864247484442) (lf 102814874558611) (lf 102814874558611)) (lf 8634004080183119200394) (lf 3547567) (lf 8043744273325080887326)) (node (lf 127005875314855) (lf 65427317907479) (lf 963877532842246168) (lf 1107974028415385612)) (node (lf 101717107859607) (lf 6241820701) (lf 7822176175558769311768) (lf 111055640625160)))) (node (node (node (node (lf 106662426919046) (lf 909818389160312840) (lf 106662426919046) (lf 106662426919046)) (lf 12416622761) (lf 14967070879) (lf 7379508360984463310872)) (node (node (lf 10403111059) (lf 882795691481792532) (lf 10403111059) (lf 10403111059)) (lf 1613893) (lf 69826975031351) (lf 7600896313666168111132)) (node (node (lf 85837127663781805736230924) (lf 7453376426261984362564) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 122609439695047) (lf 3490079) (lf 8043708253324154880046)) (node (lf 103915460010125) (lf 8120901719) (lf 7379481334988652527632) (lf 137449758998548))) (node (node (node (lf 13356032135) (lf 945832893064839180) (lf 13356032135) (lf 13356032135)) (lf 1126004373065261210) (lf 1777825) (lf 8043618169236979400728)) (node (node (lf 118208171532435) (lf 1126007667169984532) (lf 118208171532435) (lf 118208171532435)) (lf 127008023060679) (lf 69827377979451) (lf 6715371534432717832222)) (node (lf 122608365592731) (lf 120410953392339) (lf 3490121) (lf 981886981804605498)) (node (lf 3288670225) (lf 67626072694859) (lf 6420169582758764707864) (lf 909818394999078950))) (node (node (node (lf 24740957921293) (lf 675618010907705358) (lf 24740957921293) (lf 24740957921293)) (lf 12685058205) (lf 2040009) (lf 9150548914451132366872)) (node (node (lf 1269787) (lf 7305793441184017317910) (lf 1269787) (lf 1269787)) (lf 118760746303684) (lf 14020102025498824769596) (lf 7379535385880762466334)) (node (lf 3020234789) (lf 134705007206597) (lf 3416479) (lf 134151224066056)) (node (lf 16443187381) (lf 8191345281055680184474) (lf 8043492068447412797464) (lf 945832893064773640))) (node (node (node (lf 42884040622095) (lf 747680004065902612) (lf 42884040622095) (lf 42884040622095)) (lf 860289795624386718) (lf 16846348531) (lf 711654511353249820)) (node (node (lf 120409073885339) (lf 7748524308352129875994) (lf 120409073885339) (lf 120409073885339)) (lf 12249052440094493458444) (lf 3440913) (lf 7379508369780556333096)) (node (lf 1035927981128999046) (lf 135804250415303) (lf 981891933633462330) (lf 725164211931660302)) (node (lf 12282290327) (lf 14832853205) (lf 756688308603781144) (lf 747680004065902600)))) (node (node (node (node (lf 565257) (lf 909834881834975240) (lf 565257) (lf 565257)) (lf 16711622825) (lf 778333) (lf 7379517368183718068248)) (node (node (lf 14161240211) (lf 1107975676205760532) (lf 14161240211) (lf 14161240211)) (lf 954875284611965122) (lf 136905775308983) (lf 837755300919853084)) (node (node (lf 8117414157133615939724) (lf 9224281871739832057924) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 122059683872966) (lf 3391797) (lf 8043618184630142189620)) (node (lf 103365704188044) (lf 8120901657) (lf 7896026197850478526480) (lf 738678859909857306))) (node (node (node (lf 4899086345) (lf 7305586270103599759372) (lf 4899086345) (lf 4899086345)) (lf 4094124061) (lf 1892547) (lf 8043681219631762702360)) (node (node (lf 7895918115861830975622) (lf 1107994367903711252) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 118211393151111) (lf 69277487677498) (lf 8043537107742221467678)) (node (lf 8191210140627843104910) (lf 8929206034056095482002) (lf 3359067) (lf 136347898577016)) (node (lf 12550840467) (lf 104576584825608357357961242) (lf 8043483061248158040088) (lf 1107993271278157892))) (node (node (node (lf 112710479093899) (lf 891790796242714638) (lf 112710479093899) (lf 112710479093899)) (lf 4228341791) (lf 2056427) (lf 1116976278928293912)) (node (node (lf 50031738740763) (lf 7453376400973216923670) (lf 50031738740763) (lf 50031738740763)) (lf 6040436811) (lf 115457138711704186634616894) (lf 8043618172535514284062)) (node (lf 12080971941) (lf 1098999269653364932) (lf 3359103) (lf 88520081440780)) (node (lf 1098981675520925860) (lf 9224371956382669815962) (lf 6346436649659320827928) (lf 747675606019325960))) (node (node (node (lf 7600770206283894702214) (lf 1098960780235292692) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 96718788214909369626001440) (lf 2056435) (lf 8043537106642709839900)) (node (node (lf 8043492070650799079562) (lf 7305793448880598712356) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 112713566560397) (lf 3408153) (lf 7896107275837910876200)) (node (lf 10920724719606218129416) (lf 135804116164807) (lf 6420169578360718196752) (lf 909815644944941070)) (node (lf 1515577) (lf 14832803997) (lf 6641611576436974796824) (lf 882790193923571720)))) (node (node (node (node (lf 303125) (lf 639588114242846732) (lf 303125) (lf 303125)) (lf 8254906427) (lf 1056861) (lf 7896026202248525037592)) (node (node (lf 46731190542357) (lf 909818389160312852) (lf 46731190542357) (lf 46731190542357)) (lf 116561924366530) (lf 1117028512710705334) (lf 8043708243428550230044)) (node (node (lf 34636696870935) (lf 9224317901636362715206) (lf 34636696870935) (lf 34636696870935)) (lf 5436465169) (lf 3375425) (lf 981884782781349942)) (node (lf 385039) (lf 14564384921) (lf 7600959357463881646096) (lf 945844442769276954))) (node (node (node (lf 40134926082057) (lf 9076536751577721241612) (lf 40134926082057) (lf 40134926082057)) (lf 8389107765) (lf 2023655) (lf 7822347312344609701912)) (node (node (lf 7896026205551422750854) (lf 1107996566926999572) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8486430125394151096454) (lf 138004414546106) (lf 7600842271570151194654)) (node (lf 270365) (lf 64327135043605) (lf 3490145) (lf 88520215609352)) (node (lf 133053390700724) (lf 121510733373595) (lf 6641539518842936737816) (lf 1108000967859552338))) (node (node (node (lf 918828891648401546) (lf 6051207674188580175886) (lf 918828891648401546) (lf 918828891648401546)) (lf 8523341871) (lf 1925293) (lf 6420178592157042720796)) (node (node (lf 87421711769747) (lf 7231862351899992031258) (lf 87421711769747) (lf 87421711769747)) (lf 129207314800843) (lf 3416479) (lf 7600959365160463040542)) (node (lf 3624255527) (lf 52232641470487) (lf 878294296514854936) (lf 747686058225090572)) (node (lf 65424633159703) (lf 8389369947) (lf 6862945483724127797272) (lf 90162369560584))) (node (node (node (lf 9346855575561) (lf 747682203089190932) (lf 9346855575561) (lf 9346855575561)) (lf 1548473) (lf 68727597867061) (lf 6862972507520915324956)) (node (node (lf 8043618172539877081226) (lf 7748524313849688014884) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 13758931085) (lf 3375389) (lf 92367433465896)) (node (lf 101166412513444) (lf 9076798002144061571270) (lf 6346391609265000529936) (lf 88521021014036)) (node (lf 3825639449) (lf 8523604059) (lf 7600842268271616311320) (lf 882795691481792520))))) (node (node (node (node (node (lf 1204363) (lf 1125990074983677960) (lf 1204363) (lf 1204363)) (lf 12416639145) (lf 8523603999) (lf 783709906368053272)) (node (node (lf 82209907429036952849055752) (lf 1107970178647539732) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1630403) (lf 69827109511255) (lf 8043600157037493141532)) (node (node (lf 85837127537679366701088780) (lf 7305793449980110340134) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 5302214671) (lf 3359007) (lf 837765196524503086)) (node (lf 1417261) (lf 9076798001593970114710) (lf 7895963147455695224848) (lf 108862456250388))) (node (node (node (lf 13355835527) (lf 882782497342128140) (lf 13355835527) (lf 13355835527)) (lf 12819325083) (lf 1826977) (lf 7379535382582227583000)) (node (node (lf 47832447049751) (lf 909834881834975252) (lf 47832447049751) (lf 47832447049751)) (lf 118211393167559) (lf 1121531563521802424) (lf 981870489130188828)) (node (lf 86441664369572614550798350) (lf 5772050515) (lf 3522881) (lf 963872583295090746)) (node (lf 104465350049934) (lf 14564270233) (lf 79173293932560) (lf 882795697723179044))) (node (node (node (lf 13624270987) (lf 9076689873965052117004) (lf 13624270987) (lf 13624270987)) (lf 12685107373) (lf 15503777959) (lf 927825094578389016)) (node (node (lf 118757994471574) (lf 9224065673668950442006) (lf 118757994471574) (lf 118757994471574)) (lf 12101460473106039078920) (lf 14020102025499227619388) (lf 6863008537417445982238)) (node (lf 1319065) (lf 121510330785989) (lf 3449251) (lf 107762944606216)) (node (lf 11363464596172608667668) (lf 120410684874907) (lf 7600770210677578252312) (lf 747674506507681800))) (node (node (node (lf 43432789811215) (lf 9002956941965119864846) (lf 43432789811215) (lf 43432789811215)) (lf 12819292335) (lf 16846332147) (lf 7600770212876601507868)) (node (node (lf 120407060603027) (lf 7231871359099246788634) (lf 120407060603027) (lf 120407060603027)) (lf 8634058123378647646346) (lf 3383707) (lf 9150566932148176764958)) (node (lf 100617059360903) (lf 65426780905495) (lf 981891931620196380) (lf 1125988426924900364)) (node (lf 12819292327) (lf 8389369933) (lf 7895963151853741735960) (lf 115454224007176)))) (node (node (node (node (lf 106505) (lf 945847186716147720) (lf 106505) (lf 106505)) (lf 12416622745) (lf 14967038159) (lf 7600869289869380583448)) (node (node (lf 1237139) (lf 891802890870751252) (lf 1237139) (lf 1237139)) (lf 5704851525) (lf 69277219209270) (lf 7822257242551085383708)) (node (node (lf 103914386186381) (lf 9076689904751377694788) (lf 103914386186381) (lf 103914386186381)) (lf 113813078204559) (lf 3424553) (lf 981880384600621102)) (node (lf 12684992677) (lf 8120901717) (lf 7600842263873569800208) (lf 725164212468531222))) (node (node (node (lf 891803995751956615) (lf 1107962482066096140) (lf 891803995751956615) (lf 891803995751956615)) (lf 1548349) (lf 122060556402848) (lf 7600959361861928157208)) (node (node (lf 118209782210711) (lf 909835981346619412) (lf 118209782210711) (lf 118209782210711)) (lf 118210990497927) (lf 68727731871803) (lf 6862945487022662680606)) (node (lf 105014031999119) (lf 8043744303020015894674) (lf 3457357) (lf 117656200904790)) (node (lf 12550856885) (lf 50033349713947) (lf 6862891440528599253016) (lf 945847192018108454))) (node (node (node (lf 42333143965709) (lf 738668406630416398) (lf 42333143965709) (lf 42333143965709)) (lf 12684992669) (lf 2039977) (lf 963853891597418520)) (node (node (lf 32437673631771) (lf 7453367393773962166294) (lf 32437673631771) (lf 32437673631771)) (lf 1663051) (lf 8523833463) (lf 7527109338470707314718)) (node (lf 99517413531813) (lf 990910679573217476) (lf 3441021) (lf 135250735710216)) (node (lf 12685058213) (lf 9224371956933029675162) (lf 9150296712871999160344) (lf 1107962482066030600))) (node (node (node (lf 42884040736783) (lf 882787994900283412) (lf 42884040736783) (lf 42884040736783)) (lf 499761) (lf 16577880275) (lf 711654511487467548)) (node (node (lf 102815008776331) (lf 9224263834251578359834) (lf 102815008776331) (lf 102815008776331)) (lf 12249052440094493409292) (lf 3457297) (lf 7379517376979811090472)) (node (lf 1035927981531652230) (lf 119311441649815) (lf 6420151563962208682000) (lf 738678859104550926)) (node (lf 16577388711) (lf 14832853197) (lf 756688308737998872) (lf 882787994900283400)))) (node (node (node (node (lf 172045) (lf 1126007667169984520) (lf 172045) (lf 172045)) (lf 16711622809) (lf 778329) (lf 7527091320773662916632)) (node (node (lf 1728659) (lf 1125990074983677972) (lf 1728659) (lf 1728659)) (lf 954875284611965122) (lf 135805189939383) (lf 837755301054070812)) (node (node (lf 990895282853224588) (lf 7748542346939895201862) (lf 990895282853224588) (lf 990895282853224588)) (lf 999912930287337614) (lf 3424565) (lf 981883683269722164)) (node (lf 1433647) (lf 14564384981) (lf 8043618164838932889616) (lf 747686059164614682))) (node (node (node (lf 2751668233) (lf 6125057699778824273932) (lf 2751668233) (lf 2751668233)) (lf 8389107771) (lf 1990891) (lf 9150485864056349065240)) (node (node (lf 7896026205551489900690) (lf 1126008766681628692) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 127007486173319) (lf 138004951548122) (lf 6862963501421172195358)) (node (lf 8191210140627843072142) (lf 1744981) (lf 3375457) (lf 10805583880)) (node (lf 16308986039) (lf 121510733439179) (lf 6198817661073102192664) (lf 909835987185123398))) (node (node (node (lf 112711552966797) (lf 945833992576466958) (lf 112711552966797) (lf 112711552966797)) (lf 8523341883) (lf 1925323) (lf 83571340443672)) (node (node (lf 31887850700827) (lf 9076707893861119770646) (lf 31887850700827) (lf 31887850700827)) (lf 120410416455883) (lf 1056895) (lf 9150422816960100646942)) (node (lf 12081004709) (lf 1098999269854716100) (lf 3383707) (lf 76974471151628)) (node (lf 1499191) (lf 1810525) (lf 6420223625954293252120) (lf 882783596853706760))) (node (node (node (lf 7600842271574581174410) (lf 1107967979624251412) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 1564861) (lf 1990867) (lf 6862963500321660567580)) (node (node (lf 8043618172539944263826) (lf 7453367401470543560740) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 14832738507) (lf 3424537) (lf 9150485872852442087464)) (node (lf 101716168335525) (lf 118211661586583) (lf 6862891436130552741904) (lf 945844441963970574)) (node (lf 3825655861) (lf 14832738461) (lf 6715398552731947221016) (lf 891797393312530440)))) (node (node (node (node (lf 565269) (lf 675616911396077580) (lf 565269) (lf 565269)) (lf 8254873627) (lf 1056849) (lf 8043600154838469885976)) (node (node (lf 1237015) (lf 945847186716147732) (lf 1237015) (lf 1237015)) (lf 1630279) (lf 113643749955258445950812216) (lf 8043735265026314502172)) (node (lf 52228882915351) (lf 5436448785) (lf 3408193) (lf 8043681238323460374586)) (node (lf 3154436111) (lf 14564368585) (lf 8043681215233716191248) (lf 1098966830100152346))) (node (node (node (lf 9597722763) (lf 7231871351402665394188) (lf 9597722763) (lf 9597722763)) (lf 4094009373) (lf 1892551) (lf 7896134288639582126104)) (node (node (lf 13745439023113) (lf 1126010965704917012) (lf 13745439023113) (lf 13745439023113)) (lf 8486466154191170060422) (lf 1130536563082215610) (lf 8043564129339985739806)) (node (lf 270361) (lf 102762089264516544363790356) (lf 3514795) (lf 10804690952)) (node (lf 133053122248850) (lf 122610245066955) (lf 6715326495137909162008) (lf 639588113840177160))) (node (node (node (lf 918828892453707914) (lf 6125057700878335901710) (lf 918828892453707914) (lf 918828892453707914)) (lf 8523341855) (lf 15772262573) (lf 6641539521041959993372)) (node (node (lf 87421711769739) (lf 7453223280784909303834) (lf 87421711769739) (lf 87421711769739)) (lf 120410416439435) (lf 3449251) (lf 8043681222930297585694)) (node (lf 100617059377319) (lf 65426781003847) (lf 878297595049787416) (lf 882794047046451212)) (node (lf 11437512784544570728486) (lf 6241869853) (lf 7379454317788934766616) (lf 91262015406088))) (node (node (node (lf 26939175854089) (lf 882790193923571732) (lf 26939175854089) (lf 26939175854089)) (lf 1548449) (lf 66528305913909) (lf 7600842270470639566876)) (node (node (lf 1286173) (lf 7748542328248197529636) (lf 1286173) (lf 1286173)) (lf 990904631520952460) (lf 3391773) (lf 8043618180232095678508)) (node (lf 3959808045) (lf 8191327264458147414166) (lf 6862900443329807499280) (lf 84671052595220)) (node (lf 8120639541) (lf 6376087583) (lf 7822203197156533583896) (lf 891802890870751240))))))
set_option maxRecDepth 524288 in
private def p15455 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13f4273851b044212b42f6410f81de09ac134826504a204c40a181190152027c01a803100fe05040318011001e12740fd8413021e04ca0fdc26b04d2099412881fa893b16c431d8627046a041427e84e70a3608842568638821f043c0498011002a003c4c0844b85560c6a087c09f00f6004400a800f002610bc4a6810f00920c5c2258453054e12724a6c09f00f6004400a800f00262534087c093021d25360188015001e00040208049062e112c165816f1082253441f41fb828212a448285b30bf20d0426b8235020a13fc26e851f04ea07ec4c1c4530c8601a430248c3918618ea4c0c0410092209c4bfc2c9062d257e14482d700b60a7441342ab850e0aac006410f81f60fbc02d865481df04c40a1809f006a00c4019807f00c6004400a800f0026258c09b841301de037406f80e1021e0934141449b893610cc24e4947928e12c42568650821f0504087855d0bb217bc2f185dd001a135c03480ff0bae176c0b381f308e20702087c10f09ae14cc229863a821f0504087895f0a79043e031810e92bf070421c8471001a058c0f9410f8506043c32ac82706ba208a1adc5ab0bde17a42f384d707be0d6c08340ef8026003c008809f01de018c4b1814300f625a42f882830be7073c41145f18082016229ac5f100d217ca077c09f00c6258c04980ee8a67135c26d8654876b13942a040ef8026003c008807b00c6027c4b18143026e03bc206853286b713f427f84e709ba14d429c835b076a12ac2f648c389ae14f630a860d01fe189a299c0fb008225cc411849f831e0a0a077c14301de0f5c1fdc24705050f5e02c89728263050c04f8063026209e409b8425018d094e083842109fe153429c41318286031206bc3d904a5033646181048153027c01a8031006601fc0a080630022004c066811b015204c413c896312be16dc1068207042a16f42df85cf09b603fc06b432587ae0fc41fa85cd0b92094e1fd832481ff094c07f438b82c206820edc4db0392145426e851f0a8a09d40ed849e8263046c01a8031006625c409885b708a2170a19fc14507ee015c08a432587160c94210833f0a72153429944e389c614f4210497b84c6170412882670b7e174c26b80fe92f30904177496d855600ba4b3c29302ae2232298c38907320e941cf85cb0b9e17240ff847f07c6036a177c3e703160bbc289853f0a61147628e89418aae15520c6c47d031904c601880cd015225c404f8063028604c4099826b04ee108c2098113068124162fd80690c5d1ab6244848d0c991aae48283af12051826142835d00aa0a7207fc23103ee09d407f81c68b6718240348646895317dc034861886bb05e414282cb06b90d962fa80690c1d0d062d680690b6506360e4827501ff14542a6851e81b7136c1a0853309ba14e42a2842106ca127a054c11b019a027c018803300fe05040318011001e004c05484a901b607d413c827d12c603fc2db820d040e16f42df896d045a254a07fc27d04f2084c355822d0d5d036e4a0811b013e00c40198011001e004c35689710b6e25e4018809f023600d4054897101b6046c04f86ad12e2087c2e08263033a02aa06dc0310d5a03fc008801301b606344be824512cd06360e7897a81b700c403d8011002a004c0c6888d12fa25fc03082f511220ecc10f80da92ff091c4b3497d8f020a0a0c6c157031a25ee25480cd045a259e10f85c08153250408d80cd013e00d4018803300c6004400780130152259c13c896312be16dc41181771049257e140809f12bd259e05489410236027c01880330022003c00986ad12ce16dc4bcc82302f22092114c22903ce11d40e140c5813e03124bbc4530b9d25d63aa828292e7055c411475b8eb60a0a4b8c09f12cd25b611d896c92df0bf4446496588da10ea4afc21312b11ab60668063028604c4066895f01a62592355c23503ea083c10982090d561ab44b6c253083b10740e3496b888210ea4b4c24b0505259e0a380c492cb09ec031813304d61094206841312ae180c034864092c7050c098496188aa10ea4afc27b00c604cc132826b084a104c4ab85f98c5201a42fc49598d620e9e1d380c692a71abc10985c09187141413a84e30a491be63c18282837b17b406486f881571aec06485ba8153250407f811b006201ec00889531186000c003809700b2016c0de80a908e211d405541bd85d6004400a8013111a0bd4169889081530bac01882d30236004400a80db0432256405481bd029e257c45384590971257e17a889d02da10c425c48c3823600c4008895f08e211d423b80ab918623041b180aa92bf254c08d80310152070c10c80da92bb061c4adc19d0301256645f82f51159254e0ce89528193051c1d380c892af051c064495584c608b2054c1d70151254e069818492a3050c1328130929f0a1421d4435886a1114221835d805e00321adc35d06b610824a6c1dd01510ae614382b89297153427f494988e210ea4a3c1c308e211d4461494583a606f24a1c21912752506019893f8332056a20ec5150a2e137426f851f0a0209d420e810c927b025c006493b8332061249cc30105a924de1bb802b017924d623a843a92670a2417a829c92630ce4194492f83360602496c19f02b924a601f892892570c0c16a4929804e0032493c0970385249601f800c92470c0c15249218336061248fc4450931) (q (ReplayFast.packedGroup 6 0x25ec12585bf12ee032406e803100fe0504008801303b1092e0af81a683b3136c0a280ff0b82092414140ab8b7a027c0a0806301f202ac0ec85310ba107662de855b028a04142e5824b08a6173c26d81d88497156c08285cb0b7a16fc22985cf09b6122c07f85c1064a08c612481450226039407482ab09360b341ae8894842f0cfc2e241d983b20c9421741d983fe136c1fc840b0b9a174c243825d03b217040bdc231096205ea0ecc145049209841414105828a103c153842f059a0fd4071c3f7053903160a280c4819b038c1e640c981ba02a401a8031006601fc0a08011001e03240fa810503b2177c3588673041e085c09186ed019a1bda0ecc1f5041a084c10a860d0b8616c40ec8636820b032413c80dd006200cc0318105049616dc03281a50bad094e26d844d0bd5092e140823b813e0e9a082c0c904f207d406e80a9006201fc0318011002a003c009820d040e084c10a81050476092c41181770341092e03d80630082016c13c81a102ee25ba11dc14101de08ec03282590b5216f406685ce847716ec2d685f50c0a076609180cd8476136c066410780d2019c2dd41058426081c106827903ea0504031887b02ee21f40d0819901de16b42fa81d904761072064c0dd0152027c01a8031006602040a08011001e041406485df0d6219cc4ab812507120e8c1d486f30dee0f9426d82528193041406e80a9013e00c4019814100f6018c0088015001e004c06485b70b560194091812500ce175c2f181070872209c411875502aa054c21a824b01ee137e13182828873004c00780150022027c06485b70b56178c083804100b6069413d826304ce03dc2ed840b07de029c21783990bcd0dfe233843a820f027c3be887b10fe1dfc0aa8153086a092c2f4828307be098c13381070bde17742ed84fd0962029c27385e70aaa0e6420782a7070a121426a410581ba02a401a80310282018c008800f12e204142e18065024617ec1bf81a486b706840af853c820b0d6c06e806300220054007810504f610e441384df086a089c07b44df801e004406e835b020a10e44b8809f006a00c407c826301ee024c0798049105612a61d5849d860e0b5221cc041044e024c0794119881610ba082c10506b601ec008800f00260f6c2f8875505060414009800f002201ec1ad83db0be217ca07cc119071903de07c800701ed10d6142840b0682043c21782d7073e0a721edc14f049625f21ebc409085d05f6142835d001a05840be4365881604c2082c10501260d6a098c2d7063104660348067015504164b8835b01ba02a4018807f002200540078013020a04640cb826307ae03ca08cc27b00c60464004804100921d5c4138131044e0d9407b411984f601ec03180f502320aac2058317077a257c1cf842e823304c426b85b2820b25c41ad80dd0152027c018807b00c6004400a800f002604140cb811907af01044b98247830e060208cc0f307ae091c4be835d0f0a0a0a082c063023200240208049104e25cc3aa8283048e03dc08283658816043c1a0c3ed07de0a72082c755050608bc0a08341020a0d9208cc07b01ea03cc1eb824712ea018c03d805b0232071e155840b05ae0c5a08cc14106820d9411d8105820a140426f85170232071a1d0c26304ce230a1c6c5c700ca17f21c5c51f04e90dfe131849c86b702a4008801510fe003c410807b06b6004c43d814f05fa01821adc0a90022003c009887b10420a5e0c8815684d7065c0c0425b814e1862098c25102820d041b2823b020a13fc26e851f04ea04660ff8982821f25fc21740ef8b7e01942fb40e3865e0cc423983d081c3038403480670d75038636e80650e15037e142829a81bb02a404f8035006200cc03f80810282018c0088015001e004c0a1813101c607d413c8963026e0fe42068411082603bc07080dd01be043c2ef85ef0bd2179c2ee84d704ae12c408c820b040a17ac2ec8487046205ee26a851d04e904662f784d70bce035c2f284b104ae176c24680ff09aa17642aa821109ce17ac24d88ab0a6e0e34149842107b61782087c2790282018c1068207042a230c299810f0232109414282870599043e0a08365095203fc2fc40ef813e018c0a18279026e104420683f902820d6c04f8063028609e409b841303ea0834103810f01dd04661c5800c821f09e40bd81a081df05042d9834106ca12a411d825b0839038e0988143013e00d4018803300c603bc135810f01c6177c2eb80690bc6104c09980dd01be112a071c10f01de09a413281310286027c01a8031010205040318011002a003c08c84130266037406f80e30896158c31d86270c2a18d426b812d085e0a5c31b8489128d0a5e1d0839b0c62035c319412d87ea0fdc0888297104d046608780ef04ee050c08c8423025a044a0fdc8e90c12238a08cc031026203bc13580130022050403f82650bf209a425485b309ae03fc1b28035120a043c0a18119013e01ec0318015001e04cc06e80df01c607ec1cc83a5073e1ab424d822106fe015c4558535059224cc45a88bd02fe0c14037437f873e0e642fc8841107a0a14164814f065e211c29a884b06c205fc30041fb80c607ea157c49b086a126421c846f001a0abc1bf4221912a20bc0a7805c83f710bc0888654821f03bc1328251026202a4018803302820044007810f0b5617bc2ee8235020a) (ReplayFast.packedGroup 6 0x32071c2c7051a0d5a06ec0490019036e11e84cc81af090c1f584a1099a1514064c54d0a95031610c81828157053c0ea40a989ca13ea053c4750456024c0e14081845603ca03fc3770065015e015803280ab0254022800c806b00d411b82330cf500d633b82410d2900ce14382c0805f00d4018803300fe02040a080630022005400980a901ba03240a2802f03ea02ac06285b70bbe0194091812500ce175c2f1825301ca17940718389084a10a41cc83a50bce17ac05380d70bb617a410285d908fe036c1f085e105ae043c17f805700aa054412e81c681cb15740a2809f07ea0e7c2178119081e17a42f785e7014e176c10582050bd61764243817b0bba045c07280e8818b018c07580c481d30fd407640e581d2039400640ed84fa044a075c2790349031610380ab00c6041c077838d018a019405385fb03b21802062c0ab020e0e3410380ef042a083413e81f5013e05042e185bd0b9e136c07f8953018a17241c7847f03b608e42dc80eb0732172c06b80db0b9a0f84076821681d7156c08281190b96035c2e640c5820e0e342ad820701de085403183f5073e04142e585d3091a08c2055c145013e084c10480c501561bbc05386f5073a031a062c213028a027c4ac40ab828a08ea017c0c901ba00d4018803300fe02040a08063002200540078013005e03142db85df00ca019c2eb85e3015609340a28253022a038c1cc80ea822f059c4b64115849a05141fa839f085e103c075c5e7014e176c1338282815717642ef8253015617940718389084a0e641d285e70bd6035c0ff847f0bd2036c1f081310bc1038e2f2855d0232038c2f480d70bcd02ae2ef839f0155038e0a2840f054e10bc07182cc8157051404f83f5085e103c2f380a70bb6099c0558282819b010402e40ab8bbe08bc12785d5037a0bbc4b385e0805f03240a280dd0152027c01a803100fe02040a08063002200540078013018a02ac2b185c300ca048c09280670bf618bc066824d050604541318267071210a431d86270c2a029c3198397073618c431b848904b618d4073811701d6003415a8161005d045e214824d022705140894115849a0514141826304ce18ec3138615014e18cc20781150c6e122408b8631071e096c08c8634822f05141fa842e822b05142b18115022e04b42174117853621fa08ac24d028a0fd42408113094e024c07cc471038503360a283a105060e84124863909b20d6a055c013001e00540088081006200d406e80c9018a0514054809f028201ec03180ab049a0454091812500ce045c1c4842508520e641d2839f01f20724141826304ce126c0fb81630aca1874327862b0d5a096c32580e706ca03320b1c267093614cc126809f014e06342b086250c42039c1b28487019b0334075822081f3019404f814100c603e42af86010c0a17fc05384db01de035c30180e702c5045e03381250246050403d8063022e05f20fbc61b014e192208bc24d028a027c141826304ce114c08b81d90c8e18a430c864309120aac31e838f04b60abc3204117849a0514141826304ce114c29981c90232045c0c6861d0c9a193c31586490c960e3c356825a831b029c30d80d70c3d045e126814507ea044c08b8041012603f20bec065013e050403180f90abe076430080a701de07dc2ff81190c06035c26c8606822b09340a0807b00c6156c0c6824b0b7e07ec212842907320e941cf85cb0b9e172426d848b01ae126c2e680e704da03360a28115019a23a4021817c83f7092c0fd85c703b2114c2df85cb0b9e122c26d81190b9a126c06b82590b9107ee12585bf049a0514141825104c6174c2e0840303f6114c2e78489055617241c7825b0b9a0abe1f883d684b7135c1ec84b10842096c26a42ab849a05141fa82590226045c0208093055e102407e41fb8ba6135c12585bf0b961234229849b04b2172406b85cd07e2039c0fd826d81d605f445541fb849a05140fd811484b7250429b4259849a05141fa8113022e22ac0208293044106360a0807b00c603e40c6842508520e641d2839f0b96173c2e484db01ae09642e6416382c603ac16f80cc84b3039c2ad825881cf09340a280e70225096612c80eb089509661268145022a0334021844a831b156c0ec85cb031a114c2e784db03ee172406b81190b9907de126814507ea044c08b80410362058e155800d02c600ba0c6c5bf03b2172c22985cf0916136c12681450232173406b85c907ea0634089811707b6010402e849b052622aa08cc145023106361fa823104d902ae00980150022020403f8031019203140a080630156048c092806704b206341c48399074a0e7c19281c90496051412d861d0c9a19240fb84db08fe03fc0ed862b045e137a12dc0a70c42186c26d81ff08fe035c06d861f07c20d9430b41c98c7e092c12d418d867e063422981d9049605140e4861d0c9a136c07f862b0492137a0e4c0a70c4207240a2828304c61894309848702f6187c08cc3f1023107260ff84db045e09d4311851f08fa137428a81c8831b092c30c81f708a6190c26d818d0c890cfe30781d9064b1844053860b0497099c125425980ca09642fa425d81ce237212cc06502460504229860509b607fc303818d847a06320bdc1ff09b605ea0ecc40f054e0c6a055c013002a0044040807f006200d406e80c9018a050403185bd0156))) (q (q (ReplayFast.packedGroup 6 0xd2c1a6842e8b770bcc15543db88aa0f6a241c1d308d6120a2dcc1c1040a070a2dbc2f5055d16ce22c84b68a5b09840ab852d02a916c629d840b0555020604980808b5b074c0aa45ab816602dc015837c8b4305240a1859d804e0c3c03a41638286051c04881628b2b10b42138445088e0e121c3c46b037d083601c873a80f30834102816c80ef01dc000807887070e1c2128382815f025c23b80af03862544132813506e61652057c477012e09a405781350b2b10341704587873e0e5c15f458388460c622b8c047061e0b922b2c44512c9158e1b083268ac3102c18d405d85f2064402e455f82da099c10289688abb0af401981db8812076a2adc3ad05a9155e1cb83848a8700b42a1455582f2054a2a6c02d0065084e10980b289f7111c27d41db8732076a2a5c2f1059210ba296c20707f502be13480af082204da293c79702021e0a129c143028e149a01bc1490b42050c2c1806b0b26151c0508253013e0a0413d81f302be00dc29645478292050c0a3863f0ae2019c2e5454588ee0ba22a1c4470579150623a81c08a7f11d40df453d87d603244a5835b043e042a29dc2f30a01112622e80bb889210ea05bc0b7000602ea29cc2fd053114de044805a8a6b066c384452b8a561ba2299c0d10d2914c6383870909561c12297c69b0dc2033c39043c98cb61ae406986b684570f2411584868a5b1acc37d80670b0d14ae39580cf0d4914a61bb82e08a4f07b40594525805a05b2291c1f10931029636986c7014a1702290c4ab0db5147e021800c8a3b010c17a82e48a3700b415f4519890a050228bc11b00dd145604b82e082c30a1c0b0432581920c92287c3ad0655143638284ad0e1d141e14680210991141622b804305f20b92280c45705c913fe1f683d089fb011c00644fb805a05ba123c17909be065c123424f8336093a27cc8090022226227bc363065513ce1ce80ca82b7066c0ad44f186c60c9a277c09705c50e9e1d3818280ab0a2c02a44e78022227a272c79d0505093e1278247848e054a0b0c04502c1137e22084de89c30d7c15140ad882202b41c044df82f205aa26ec1d3037d0f961d783e489af007c44d44d586b2123a266c7d500222142265c01d11610a8618182a08993132400a8011111913263fe801f0fb9131e04b81c0898b0c14150439b8042007445442a187360a8225fc347053912f63fd8011111512ee009801d0fbd0f0600e87d087730ee41e0842e896b11cc17044a1802a1f4a24dc88f00221ffa246c0210911122e07a8145022210ba244c01d114906160c283ab0432121e25e8437097510e621f843888ff004c3e34467833207760ee815c867f0cfc13a444b80261f5a21cc2cb057d0fc61f880de8843037c14c839707e610ba20ec41d0ff60054478441d8042004c40444038432075c0e143f9875e0b4c19483f785d60cdc14e43f1866e0c9a1f4c3af05a50f961c683e185aa0d6418080328117022c03a43db88ce12fa1dac475011e07b40e143a980820a1400643a7830e055a1d2c89b07430044405439b85a20b0c1758298822b0a1c08a438f803a226a1c6c3af065504560158114827b0c1415240ff827a03fa06bc4d901ad03a61c880e882a304f40a841f5872207d20f4c08f03d1076626c81d881b7136c06d410b827a042a084c13d0211050626b84d4827f136426340878282021a041c1410105030e09f80c2818304fc060438989b213221b2c4d909990d7626c84c486b7136426543418a7e14b219fc53f0a190cd62a1852e8667151c29543318a8e1462197c54108410c9629c842084eb149413a42ff8a4609d209dc2851249049e09d8126810b05040424129827604a20c6c289031901fe015807e85df0a141a0408b8292022a14cc28505310b9614482e4826f050c09b429d850a0a72174c28b06610b9e145832e852b0a1414a42bf850e0afa15dc28705750af614382bc85c70a2c19942e185160cd2160c28905c10ad614482e88197051c06540c7828e031a157c28905c50aae14482e68267050c0994135828604d2044c1490111039e1f880e6853705cc13a85210a8e143a136c27508420ed4293425d875e0b5212dc2750a52149a12cc027006508f6014823c84a71b24033859484a300ac006424f82e2056a126c3ab0655092e26784b484930ecc16a424187620caa046c023011908f60f680bc8477065c0c2423986c20a92046c08d025602f2119c3b106c20caa118c4cf08c908be10c81848443087c0c2421783ae24b210ac19d0309082e223831483ff1bfc256870083f7019c03486be83ef03842ce41f5827a027410080c283d307a40e182650165076e1f7842e83b3090c26541c98732071e207842e837b008c039410d8282013c1f4810c831b010c171417d85ea010c02d40e9813a0f94074417b8a7e13c20b3c35f06fa1cba07fc3eb01fe04c4266416386ee02d20b0c093001905461f58243099a0424098c551025b14fc2824125824a1a9c34b80d50cdd049609286db01a21cb2092c0d3019e1baa091c21f0305046609f83eb013603fa08bc471093103a609f80e8822b0234089c0410019041e2a384f6820b14fc27c40e5808e039207fc2430219036e23e80da81db108409380ed0a6d03ce21084f70a8e14ea077c4e109dd03b62ab850681d3030c074810c81d7139427940e989fe153427a40e5804a) (ReplayFast.packedGroup 6 0x80c09481490b2e043437f804d035611e40938069085a0a0413f842b03aa0d5c0a5829303161c7c0828512826305242cb810d0dfe06ac26c8127028e18b403481390b96113c22686f10e3e08040828274825305242cb810d0dfe01340a3862d028a1c8403081290132113c10686f0825305242cb831f021a1bfc02681ab08f210b4140827f085611f423d87150e4a07541ab814b051a25e2086c4790292165c140827f01da04340d686f1089e026423e80ab0e29043607683eb0292165c0a186d5084e1184390831f009e0434077833501060bb40318067025104360a4859708c21c8409381470c5a15b4216842b0a06043404e872506ae0d4414c8477089104a616783190e45049e121872a82130d9418f832481ef01a407b83db08f2050c0a2812502860514330825f07fe05242bb85af0a3a14cc1ee835d0a9225040a08485089e042433840f787b611e40348149028605140a380d301aa15cc2d4812509620ff412b866d046e04fc2a489410282121422781090cb100f60a1814500d2049419f8149089e113409380f7007200f42cf41278286051433a80cf0d69042e25181490b2e051c316844f0de2042601c80f78ea2133c3a7409980d2026439440ed80d2050c0a2852a8133050c0a285c280d3121c0768143028a03dc3d18599013201a408481270a6212c40854127884e0a040a4814304fe09ec0ce819b0eda1e5c03b85d3004a1e6c18a8073075a001c272846f06ea0b82084c143028a03dc3d084cf0212042e29884af0e2504260a1814501ee1e842678281029209fc13d819d03361db43cb80770ba60094105879b02de01cc1d681d7000e139423b84d505c101a60a1814501ee04243d084cf0e2201a40ce82d50eda174c3cd41098286051407b879f0286051407b847102121c44375819b024e07bc3cb41098212067428641098286051407b84d109a61ce409c8147021214c436a862d0e5606a40cd84c302521e5c0f787188213050c0a280f70a6a12b4387817f033607fc3cb845d021503b60a1814501ee1e8c13d8599013208ec07684b1034a133c03181090f4103b610d821d0286051407b879f085a0a040a381310f42129c0a884af098214843298731072a065c39c813904f606941188063080a0c7407641518286051407b87a1085a109c140814904fe09ec0a387330cae1cd4101815108ee13941d6879b034a011c2ce81670f31054613d81a3028e195c39c813902b2169c493815f0dfa00e40d6829a8263050c0a280f708e204c439985cd03de249c2d3413188e2050c13d84af0a42049c0f781a2824f051c3298143028a03dc0e1871d011e02843c7410b88e207bc0e1800b087500260a48143001104262428143028a03dc3d1827b028e166404c8109043a12b432886e9080e049c2858331034605640f7871b03f2077a084c143028a03dc3cf842d085609ec0a386d50d2218b4395825f080e0fac26181270a12252c084810b013a013402787250dfe1c840d1835108be11c42ca409988d602642cc8143028a03dc3d181510b36050c0a280f7084e04c403181fb033a1c4438684cf0636110c3d0413188f204c429ac1490286051407b876d00ee082c29a87108417109c0cd85d304161e5a29ac143028a03dc25684cf0f42111429a87968b37054424cc27b0882068a098c1450d22126437f84610e561c841f58243009e04c224cc1450d2208fc026872b07d604c61b281310215054604c85990286051407b81510ada10ec22d845d0b361bfa0a8c0990b32050c0a280f70f46086c0a1814501ee0544256827b099e1e84251849903de1e5c0d1853583361c3a0a8c4790286051407b873904fe051c32986a70e660fac0a883650136154438b812d03a6042c025804d032a1c0a04cc143028a03dc3d1827b01321e5c2d185350956068c0cd87068013002400280748a6b1e5c13d81a30a69168e0a1814501ee1e8c25784b101321e5c13d81a303361c4a04cc143028a03dc3d181470b4612c4257877d0cae026435445a7850209fc13d84e5075a1e6c144845712d5168e2358143028a03dc140827f04f6169c22b879b075a13942d184c68b4f050c0a280f7085a109c140827f04f6165427283ad0f360a2421d8445088e1e843cc837d099e0d7c39345958516025c493843b05c207b42ca448f899e123a2d2c45700860be4155459b830e05240a280610eb20144026868a8b33050c0a280f70f4605242cc859a8b47074c2e8459b8286051407b85a30f4516662cc84af0956166a2ccc5990962169a2d1c1490b2e168c25685a48ba7011c0a48143032e01cc012819b0f2d17463ca801d0ef917261d682d28a43148425784ad0dd5148629086d480d3065c0a48143060201dc034876c815302a407585c88b97050c36a814504be0492082c10502f60e4c2e545598286080422986b4871310b414081430ab2154c0a08485094e11e41c445cf8286051412b81248b9b09ec0d1438987121ba22e5c03b064217260618101010d171e240869e8b8b050c0a286d701a21a4a28ec143028a14722d7c143028a051c2d780d10b81170e35180cf0dcd16fe06783eb0dd10cfe0a18145028e173406785b4825302840fc833f025116f60a18145096212b4295453382860514255851d8a661b621a6c2f50a3a0aac2b884350531081610281f28447024c11181c08697)) (q (ReplayFast.packedGroup 6 0xf40348031006a11e403185af04060e5406b851c806301a401e85af029205142bb8031028605140348035024a00f433083ff029215dc23c80630b5e080c1ca84db027200e4026826f035619dc230868b02121472026c145027216bc0a48577028619841ff825f010a14cc041403980d2026c01e4035828a00f4034804d01a20ffc03185af072a136c0a18139013600e433880a1065e138c0758551013e19dc043868b006a026428e409f81360514140827f0a3a036c0558682810f05240a2857703560144043803b013d00d604d814508c200d41ad851c814300f4034804d01a2051401c8671029215dc190809f88a21a2201cc069007a051403185af04060e5426d81430a3a00e404cc4ab024900e60688145029215dc09c85af07fe026c04c831f0d1614742308035007206b4041835b023a153c08380c081370f7428e4099807206b4042c0f3065e03ac0424083829205142bb813908360c7c3458461006a147412d855306b501360318069007a16bc101842d0292050c0a2842b0afe198404186af0072049404c8533063e1b3c23083c9090e08fc026876701d20bf41ab86d08107050c0a4857f00d2051404181ab07921184367831f0131020e01e8143028a19841ef81490afe018c03485af04060e5426d8139024a0ff404184510d990266034803d02860514092853307fa19841ef80630b5e0e5426d813909c615440ec851c810700ec19080a9065d018e0318069007a034c06881430dae113c01e806900c603440a180d30dae051c2e081490afe0f7c0a286af0072020c23c83db024a1474299824306ca153c08381f50da21204361809b0f19020e034803d00c6034c0a3814301a217040a4857f007206b436b8569085a0a040a284a7087a020c04c8087009a013c1e486cf08be10ec28e8493092211b429080a5016e1e4a04cc143029215fc2168083028e170401c842b09da041c19981f50da21134366839301c5020e190844d0d99018e01e80690292051404f80f70132020c05085af0aee018c0618321089a1a22061c149028a15dc3388039035a030c0424063829205142bb86710072050c330806302360194033867d0d1a10f4213827b089a069c18d874106f6146a061c149028a15dc3388039028619841ff842d027210ac27680eb06661134344873707260b1c197828d07b20d5c34740a1850200f407b80690292050c0a2827f028e03542b985a90cb208040d68039089a198c3a6839306420284288817502e6052c051808509da041c06181c503aa197a051c1590286051413d8063033e069c32e40a1828a05240a185730642051c2d48393084e05ec1a08085058a018c14f83090636199a04fc143028a171406a866a813300f4216828101ee129a041c1450106113c3494083807a01a40a1814501aa113c335403d8292051401e857b013206b433a80ef007a02640348145029215ec06780ed035619e4230869b07ce0c7c22e81ad0cea06a4340827104e6050c33481470b6a159c140813904f60e5404180c1013e0284051811f0d0e1a84271815f0aa207cc06d86850366125c21d4083807a02640768145029215ec0d5867908c21a6c1f3826f09ea0324041835a81e7046c09080f30181033e0a281490af606b433a81470b6a00ec22886988133033c0a2803d0d2201a40a1866904aa05242bd8103082a020c092810502160214274809912821462085c147028a16d40a480310af502660418145007a1a44076823709b2050c3348255028e16d42168281027213ac0bd80c904ea04fc1018479094e0262082c487028605140348103010600f407683e30d3e0f9c2978669029215ec21684270856018c08d80670f261a7418d83190056058c179834e820703b408180838286051403480ed007a020c3484103828a00f4348823709b2033c0a1866904aa051c2da8069085a0a0409c835b0a9215442a9894104b6080c0fe80990d0a0494203814109c612141c885c7094d033e0a2803d0d22050c3348255028e16d40a4857b00d204e420f841b063e14bc23080ed006a033c1ad855304b60804101867501df113c04c40cf80d2050c0a28083895a049201ec0690216020c06785cf0079033e0a180690216033c26c86e8810705240a180690216033c2c2814503560f2423086e1009e16fc076845d03521afc2b5833f050209fc243852103b21d9c2a88191025a126408c843b0d8a11ac0ea403d828601a408580cf046a0cfc09c8145007a105c20c83950726026436f8559024a096c2de8388807b050c034810b019e0cfc0a2808303f2080c3658099024a03b42df84870b7a07642a4894101de10043728495007903be0858141090a00f2041c149028601a408580cf0b0a08d419f8139071609d408280ef0106040c2df826c820701a408580cf02861b7c031814300d2042c0678427028a0c2c371831b054e1b942008124810704e40858235071603bc12d85530292050c03480cf0b0a020c20a80ed0a420d6a077c149028601a408580cf0b0a08d40a2831f0a5e118407683c9009a14f2041c2ff04da03bc0818082821b11b44b0410b828e18b40858099072a049c08680d70e55042e08681490b2e051c316810b089e1bc401c874c8217050c0a2806907b6042c0924127828e18b410180990402113c378410d8e5604c404c847b0e4a11f438a81470c5a) (ReplayFast.packedGroup 6 0x7dc2c6806b0b0107de0a4814303ed06e62168427028609fc215827b08ea11dc1e580310372034411641f5804207d2112c0130e79087623881be843711ac26e41ad89e606b20e5c177039605520fec477012e09940fe412783de049c06d40e7888a039a109c39d07460ba2099c26704c609e413b81d508d6070a05cc269017204ca106c299069d074e112854081a7074c47580d3122d074e0e9891d076623b20e9c3af075a23ba06ec28901b9070623581d30381080610088e511c20eb446f42018d560ecc1d888fe835b00a4059411d88ee13ba06bc0d7035900f60f0808f00520474100803c8417023c11e4205810a0814041420183c6083c05941ff87060e041cc82bc83fb09a40e140f788ee03da01ec4330079070629681c083f311a4001816d05d1079622e855483b700ac1b781b5819602ca0d8c43308620aac17182e107e606b61cb811e82ff0fb41cb83d682db037c14e81db05c5059617a82988037006c00a801f0f8104a6024821c82070a2410640e5888205b206dc46f0205030e22b80c2814300a405040d98512009c27e40cd850e24a2002c00501b5026e023830f004e026a064c28901c9018e1878258807300e411a801f019a007c094800b0192018c22c8565007205fc11f4063803e00e411d824f00c5033601c82550435017e003805e80c7007c0668039803e00e403180d903f1018e06c801f0192018c22c803904aa22ba031c0d9019200e40058021035a06c419d8339111e22cc1bf85ad02ca018a0d8c00b019206b42b28039003e13c445a41ad835a00e426b41ad803e008401c824f111d05fe1af82a3051e0c9a06dc4410415032600f80c9007207e410080d986c2036c19340c98252032406c80db851e04fa06cc0c90ac604a2064c01f011e036c3bd83b1043e0ca4498833702fe03640c184b3090607fc0c480c88253007c01c81fc81d30c0c12e40d38762246a01cc3230071033601081fe807306b401c8443088e007c066801b0042034c074833912620c9c1d583630b4a20ba074c0e9049e077444a40e9904a222c12f88a081a722741278890819b095400f809310fa07744434039835a033400f81b10126002c0da843b08e211ac0dc847500720794094830101a6067428b40d390b6034c2784039851a03a401c8252836b06c4049828d0036008422b8455007220ac4488297036a074c07482528363007c049800b1106115c21d846b0361033600183e5012606b400580cd087611ac00f81b18362084a066c01f01261154066888884a722ec45f833904ad06c60d8888480bf169417c819100be0a5a10ec45704a506b612d8271011e08d42188447043a06b419d823b03362484110821904da036a0d6c28d06520eac2d281ac84e3096c11a801f011e002c10d8457041a079406d884d04df087c10a426d886612e212fc1d3052d096e00f8201075e096c218844704760b4c49782eb030e118a12dc00307ca080212bc3b1043e1c9212ac3af07d20a441944253861a10bc17b83bd0555033600183ad04a501ee03d81870199094e1f0850e849b0ec4121c21f049504a600180070251026e15e809b006508fe04788768477023c43641dd8336077211bc3f50a6d08d600f8200843b007c10d40db811e21e204dc09b061e036c2b8421b811e21ca109c471110d04a6094803283630ce4278416d800605e40b681b102a9083622c89348417137c0bc81550abe054a101c07912d10806047809310d107fe047886a80df067c03741fd802a1f8a0fdc313085d0796001800703c907e6049888083cb15c4187809b03c907d600a874283e70db415f41e58aba0ad20efc097117106a601081a883b3007c44841c5803207120e3c01d104d05fe19d833902fd071600b888c835b06b400d801710dd06b6419801f103d06ae0d5801b002e22b20d5c843003e20c20d4c01b003e208a0c5c18b11b9064e18482a481db03b411c418b80261fd20bfc08f10e905ee26588fc82eb00744574173802605620b3c01d1171058e00e80130fc9057e008886a82b300743f341518022200a0a0c013004200743f0413f86c20a8a06ac0d50896218209cc40b09fd04c61ac8098825b0ddc15f4129856a0b9420483ef079d01660a2814900b1049e1228084824b0e5c1ab40e783de05a202fc0e700bd0486130826309f5047e0e382b4823b00a40f2821302d90466211842506ad042e17482e107da0d5a084c73d00221da2083c3170816103c055410583260a0a081c09703de06fa07fc1ed007903de04b81be81e7087c49040d787da0fcc15540d381ae034c43340d78672035a077c36b05d103b6180824d056903ae1d580aa81d30d54214835281c70eb419440db83b60ad206bc33d10ad035601084a081a70ce419d885881a3010424540cf80860d32064c24301fd030e17985b08183115c2dd40ab88ee1452054c0910a51029602185b680bb010c02e40a1811e094a01ac08f0069027e01581628137011c2d04099888e1532043c0970a89021623b8926810711dc263406987560d64170406388d6074c4a28219074d013612281d4807b023c0df403987aa108c1e9403588e207c40df403182860514034812500c601a401e803101a6050c0a3814501aa16a41018395029215cc26d813909620ff412b866d07ba08dc1ad85510aa6138c12d831f0356199423083c88063)))) (q (q (ReplayFast.packedGroup 6 0x13c01b802300b21d4c49d875c809f0284029803b0012023c0178031043210b42138143028e016c02c875d12761d4c011804f0169016e047828704a1014e0008019001e1d0a027c37d05160032000c03b0012023c01780310502050c0a2814702a6055c0bc81af016e02cc0ed8001004603d402c804f00a61e643c381010ec1013e01d800902a605e40a18147011e055c0178031035e02cc01181090432013c49d8744809f00ec004815302f2050c0a3808f02ae00bc01881af0166008c0008059028a03d421380b70502076c18b821903ea05240a2830512761d74293807d0af100ee0278001005e00c413d827f0286051404780f5045a1164015803b056a109c18d404f805e023c0a38143006202cc0db804f04f609fc02485b30459013e0478289001900ee0a4814304f6011c0de80a1034500be0a4814304f60284017803b008e068c0de403b814200bc01d808f009e11dc1e3827b04fe0f1411681c303ae05240a2892d0ed2005c3a9817d00e5013e0a4814500d61d740be80648077023c0508143028e00ec1ac80b7016a07c4015804f0f5e1ec41af87aa809f051c0a1808f00760d6405a802b016e07c40eb80a1005e013c0308149028a05f40fb805a80c3051c0a1808f06b202d401580b703e201843a7800f0ec901861af80770ec1016e3da835f0f65013e3bb8199009d00ee0a3842d084e050c047803b03ae16ac05b837b00b61d2403382a480b700ec04781d7028e10b421381430b5600bc059800100b601d201dc02f011e00ec01b800108e20a24030823f05ba10ea030c43d0a020a2416c843a80b70a240a2853705b210f44a4403b84f602840d0802f0512023c21684270292050c0a281470b560184021817d00b600340fb82d7005602c43d487710e8e0b342a3819901c200ec2c94061837200bc22b8289011e10b421381430856051c030809d016a0374006837d046a0b6c068820d01be020204ec0010a7602060fb80c50ebd0186047802f0512028418082df001a00ac49682a50f5500be04780a1084e050c0a2842b028e00bc1e683cb0102029c000804503ae02d41ac83ab00c20cac3d74061875624b41958776805f023c0508143028e00bc3d6809d004602cc0eb8061007e07d204ec143014200bc3d6808f028e1dd404e8217016502760478009013e00bc083827b014206843d687750332039c19683590f6e05240a28147000201643a58763017601f42b78575013a1642073c7750f6e05240a18147016a000402c874b0ec601f4184858e80ef005c3c3402f828600bc05083ab0292173449c807680c305240a18205037900be04f8009014209ec08381a10212027c1d58149028a039c16982eb005e01843b040e78756097a062c00f0e8d02ee09e87888147028c39f801d0e85028e00980110f010266179829880eb00441294073847a1dc2035c00f0e89019e184873c80cb1ea400f878280a71eac2138149028a09ec3b9831b034e067c051857500ce19fa028c2cb01bd013e0ae87ae806f050c0a38258805f05240a1802f006e013c029857d00d61622027c149028605142ba806b0ae500de0a1814500a2019c027865a805f00bc0278064805f05240a2858b00a615e2004c03700e600bc05d842704f60c5400481a502f2039a004c073005e11140a48143004a01d40048045021a031201bc073005e061c0f7826b09f500be039802f004a00dc04c80550189026601b828b00e611cc2208960806f00bc01b8427028605142158099079a01140404099805e095c01bc4270286051421580c50796024c02280f4805f01cc2168427014200bc01b83810632026201bc073005e111c0168037017502fe0ce8230806f061c0c08183032e08640b5814f010500be03980a104ba01cc0508037085a109c1c28317017e0954017874b027a1cf2017c255002200bc3b4425586c20d9c3de40bf8e921dcc3dd87870f7202fc1b18546806f095421680730142109c1c280ab075600dc134836704b509a603980a10ed61e4412fc30505a900de03980a1006e1dac09e8790806f10b403980a1084e0e1418b81090a8e04f43a580bf0f1100be017803682d305e4220816884bb1d04008877884b71d3c008878a84b307c4059407380e6061c4ad81490286109c18a827b034601dc08442558f0e00443a44205832e05720fac763002e1e220dcc753002e1da2032c143028a19fc0328666818b109c13f842b04f606e2039c287084e09fc215827b00e607d4022825908ee031421d8455037308b41e88030818b09640c3895d037201cc00381f5008a05240a1827b034601dc12a828708620314102425980e607d4022827b04fe109c21583cd006208b412bc47508aa12da12ac287084e050c13f842b04f6051c04f80b501660f341598031036e258411641f592ba0422039c95d037209ec0d18149028601cc08441b9804e04220cac1f70f0a00443a340d18286051c15682b1011e02d205dc149028a09fc0ca825703ea14e402d804101a206e422a828501750896112876e83eb07d412a40d1884e10ac1e880d084af07dc13f819505fa09563d3801d0f09094e0078754847f109c15b831a847b005439e42358512109c215843b020611dc1e740e18292050c0704205840a110c4a440d1806210b4213814304fe09ec06841f7802a007c39f40d1845a024c06840e181c2) (q (ReplayFast.packedGroup 6 0x1840dc8583082602d2037c30700dd018603f80e7005602441bb81b900c202e405281350195015e40b8011115900ce0848032807704041a18057007503ae075849c80d710fc03540078686001a054c377015105e62388522828b111c0c04077888601da098c015033504461a18144821f115c0e44033845200ca07ac445026102660d48098818f11040bc4095888a080a030c02b06ee06e408780c7082612fc0304041808202542118111077603d20dbc1b7112105460a8889283670d840d9813e841b22c4066882c82b70d7c1b088d0829b05340ad42098026008440a40ed86c203b20dec1c5037a208a09ac279026905360a6892e840f007400987c083e300640f8420588e60f142d94181805a060409842038052023c098413b804a04ea0fdc3070ab507e61d684f6821b156c086850e83ef11d44b04149833a085424e8307029107a6008887c83ab0c0c11c41b385860fc20bbc1e9045905ae0b58176833f17241fb80e282d7004c00e87da80d7253c0c082cb08b605ac035829482ef06cc43d4169850a25820a3c187045a09e40ea40a3804e028c15f413188e207bc03c410d860204c203ac16900ea155206bc28b01ae02ec49e40a381460af207bc11909fd020e3fc8011110501f607b807d0105028e1b480a2816b043405a40b9817202d20a1c19f1149037e10c821480af02441bb807f00ae10cc206814305d1031e1bb8091005600ea052c0cb018e082406f406783f20d1c05580670149037e048893680cb0e7c1cc808680b7010c0324007868e05dc02d82ab03ee001c170406b868e0514035814701be0ae20b5c34305920a5201dc03b0179043e04a81fb05260b240b582e6815300ac15f8433021e02a20fdc3ef07e60b9a0fcc34302ed030e1b883690186051414e416d8062027205bc095016d030e178805a814f012406184570092029c17240c388ae0bdc0b680c283ef102420782c083eb11fc41b41f3904a00443e3405781520ddc2198056816f01241e380b68337066c42941c7802a1fbc008886e838b005c00c800f0fb9061e0e18245037d05de1df81868183005c4554099838a071c41c405982ee0162027c04705e60264060829d05de013c1a840f9877e0edc07c808683e3007441441db842207520e9c93b080624b20e6c35f048101e603c81be831b083c065409d8512147a019c1d30a7e078402c40318006001c17a8933006606340188587061e0c3411b805a8067000c04e843105ba00ca0e4c2ab03830bdc02d41bd80221f120d8c31100b5041622b894880ef000c0d88007057a041403b805b05de0aba0dcc2c906d20afa0dbc011100106d60088806836700443f841b1859207ca0d7c01d1181069e00e88bc8347005c41f41a18022204a0cfc01d11e9066e00887d6833300744564195833a066c4324187876e016a03cc079038505e60bc852480a7023c029418385fa06440a98451053106060018073887e01ca045c003000e022a0bfc1b5070905f64028011112900de01b82e882e3004c00e87e880d701ac25a407584c601d20b6c3ef0812016a05fc309017d051e0a3816b8786016a04fc0db03de111404f415d88120e1421483d0829f07340e8805881330bcc04c839f053901ce1658072829312c423240d7800e035a083c091005211dc0f6809f037d019e0338298813f01e4042404f809e027a03cc16f00f2041a0a3c2e105c605161b88143868e016a082c443020901ce15f8073057900be17c802e825b00b41234015803e0054283812d0aaa091c0c3802512b61f4209cc029048d04de04b8000825b007c00a87df049e141a00dc01b025a1f840078826825b005c00887c881631efc008881c806702c40194073881e01ca028c2cb087e0dd423782bf0572000c028810105c10016002896a80fb09840ab8155040e01f2084c1af036612e207dc4470a4903d607a810901f5031605580c5023904a60f684fa823f09dc0d2410f88160c62000c00104350436065805b0412103c05e410984ca04da083c24504c60162067c02d088e05ac292815502a6099c06740658a7603040328098816324cc05880a481770d2405d410586f200ca05cc0b90269040620583ed01f30d0c02d4037816a02f41d1803681cf00ac09640e1881a104405540df85d204e417040d788d20d24068c0d105d1000600081c081a300040b640cf8002080a062c00101ad030e000811e817700040fc40b7800206c2058c00102fd00160008004814f000409440a3800207ea050c0010209027e000834a813b000406740818002127a03ec00107f501de000854a80eb00044b4407380021082035c0010771019e00081c880cb000421a40618002043a02dc001085d0166000828280a707c407c404f808e030a01dc0b5006f0824065403185520a62004c303049100060518031032a05140a4817d0012016401f8109006206540a2814902fa002402c803f0be2109c13d80370076068418c8000807700c40ca8145029205f40048554800300040a187ad0f2e0c1c08d819d0d7900de0188195028a05240be800902a605c449f40318062003c00b873e80631d54008873a805f115c231400184ba0284000828104fe09ec01787a5003a1be2017c001006e00bc018803b007e250c112403b80a60004140827f04f61d6c00e8754806f0284029803b0012023c01780310432) (ReplayFast.packedGroup 6 0xb404b802b007a011446a403d805a025c015803d119a011608381ed008900f6016802b00ce00f40618834807b025c01e4013805a00ac0098051121a02ec48c4051805a00ac246806703e1004e0168051005605d4009805388ae01ba009c02b015e006400987f70236014c10f819d099e1b0436d811f12a9014e015891100ce2122028c02b040a05d2016c0210059011621980df038500b6016817301a201440298163012a0112029c0db00a3004c00e87e906be064a027c19d045e0ed2016c01d005a229400e88b1003a215400e81f1009e22bc0ce8307093a0b441d7895b05d601b403d816a809f016c0f8402d809e03541cd802d00a2014c00e8209021a22b2029c125003a062c13788ac80a3111c081802d050e007445383e502d6024c054404f805a01ca022c013003a05cc0ea87d880770c1409e806905a900ce49180691255009e015806a801700cc013800b00a900ce0138455004a11d4220803300f1009e013804507360542013c045019e011401d804f004e024c0b581af0996007400481de808b0404013804500a6014400f819f02c50146013804500a2014e2238025061e018c045854300ee0e640564045804e00e40308143004e014c03080250072024c047811702d6011422281ef02de065c1108198808b00e4022815b04810186030819f00a6058c08b4061804e014c028c05101260fe40b5405180a2240a029c027022e00e402784890132023c28283010472071a022c91101d2245201dc03511f9009e013803b008a224c14f8019041900ee01380d9007605ac022802501ea111c1f288bd049a22fa022c01d003d00ee093802780c201140bd80c9008a045c041802702d6034c10f803b049622d201dc21f0076014c10f80b10496211c09d890e80a7092c48c402781060324022811700a6009c45a88af03f221c2013c09b075a009c27b80111031009e05888cd0276009a04dc91911aa13c419d890d027600644224083808a045c035c01d116d01160228061804a03d2022c0c9008a01840b5803502ce00240d740618192011401a806101d205aa030c083034e07340284045808a0094006c00d050a040201dc1890245009e00c8834803f007c0158116803f040400f843f022d007e00f847502d1007e0a8810b003e009c030803b11e6236c137885e80c3007c01384bd00c20774049817d08e2074c0684061822e018408a8134804f007c013816b021603cc25e403b81e605aa013c117004e058200fc1170076026c0358093005a03d40be809301f600b40538363003e03ac247821903ae06ec27d81330349007e44b80e3003d029e42e81fb1191026e01d8117013601ae0b5802d00d5026e09381168077026c01d811310c6240c137816a8077045c04980dd007600b41d480a681bb024c08b802d01b903ee0f68129034a048409981ba8137045c093812b0072026c481816b040223dc10f81450496240204dc08f02220c3c2a18447013610dc0f780fb08a6247a088c44700c60c3c01c802d03fe1044045811111f5022e187816d011504ae01680f501b2240c480816b0402090a093c02d02c1049604980dc822700d4089401f803e23ea08bc0350935044e089802d0935044e080813502da126a07cc27903c603e2088c8f9049a2372077c469068a03ba082c00d007e0262065c11d0aae02aa05bc1ed0167037c042403d820e00a40f680b7015e082c01e80b306d6032a07cc14f070d036e21e8289020900d601a81008177027c06d8127088a07bc05d81db022d015622081f680a707b4095808d007a06b201ac2a1006901360128054806b00d40db40418082070a01ac0f9009a00d409a81650586014a085c1b5112d014e0a8813f00c1013607c813502ca0b0c0a884e102f900d621e8179006a014c25284a3009903e609a806785ea019c49940f788ae011c0d881c105c903ae1d6824a81c70ea409a40cf80560544009802b02b1030e0c4895a81630cec07140a982260262053c891002e20ea035c44707c900ae035802b004e025c14389250035028e4068011113901f600b81f280d700ac013843f059610e4088829505f6028a02bc1e90fe500ae0358057005601f4085406b80560f1c03580aa80af015c015807d0261015e01580a700fa09bc02b40a7840a00aa035c02b06d2029a015c06b0056005440a8011114d01f606180f9015501be1e3804901890146009881a8077076447b402b80de00ac04b8477059e03ac01d807d039e02c405c80510152033c23380a4819f111c0168079019e079c02c40eb805604d2037c01b005700ac167806b88ee01aa020c147037d00ae037805701ee0b3c04b8101000200ac0988015032a0884085804101d6025c0808001024a12a408e406f81ee042416780970202000401581c7026208ac085811b00dd03de0968100810f02ac07b808680ff01fc4124135837a071410340c181822102085c0150fea004443f4109802a13e2080c1410991039e00a8809001e20fa058c0b1002e003c3e840d181a20f043e940d18026004442740b98172004400b87c281731f64007881e816b204400888a2815302a43e780170fd102a60078011105d02960f9801700ff003c3ef4057802a015a030c15f0fd500ae04b847706ee00ac043810b073e02a415d403b805602441bb806108660b8401d80d080c300ac048837700fe))) (q (q (ReplayFast.packedGroup 5 0x112001c05508ee004401580ff03da00dc011805f00e20744042800303fa08b2022c28b010e0134044805700250076008801c8073011423b8049044e00e2024c4770092072c0314055813e01ac026401180aa00440158117029a01ca01ac0351115004603d8055002101ee03d80558516015203dc077003e053420e8013009a01ea044c02b001d01ee145807a809f0efc02740878056226c01583a08107009402b403781c20dcc01b408180b6107201cc1e70071000e001817e8083000c02040238006008a01dc00300750036001800c806f000c01b407f800604ea03dc003020901e600181868003000c000405d8006084a02bc0031249010e00180c88073000c0e140318b72000e04b80030062091c00540318062016c1d2805b008600e411d404380b6023c02e8039807206cc03d4039806201ec01c805b011e024c47388991196241c1b080790086068a018c03100b60292018c05b0212015c02d803101460fe403d405780b6024c02b407b80b6025c03d880f012e139a03dc09701ca002a03cc38d0145010e021823301da11644854077849e0422026c025002501160268012805b045c016838e8023093c008400f808a003a031c08100c501d60c1807e80e712ec25e4071811e03e2037c0e5000101b60c8855480d7072c07281ef08e2087403a81c2806711dc04b803280d301a423b8013000b0794002406980b61332033c137002501660aa8157031e0162031c05902a5018617983430529017e04880ee806b053401a40118022060c3e380170fbd00460c1801100fd017600887ec80b70534127801e806b093c01a40238046061c0e180bd011a04bc116404f808e03dc1db810e805b05341278116804f00b4013402180be008402e80cd0111003e3f1800f105101260e78222808b005c00887ca807b00540d088a4803b0074015815d010d007608e8119003900b6008800f1059009e3e680170fcd0086010805f013a1414038805c804314142b085a4803b00ac065400b8016004e00f80d1002600b400e802700420d640c94027805a0074115803d002601140138477012e00cc46b80bf11b1009e04b802b004d00860f68085015603c4105401d805a0114016803d002601840b58049016e008402d801d00c501260098061005a00f4027802108ee025c00e804900c713144394061805a00f40098205016e008403088c5017e231a030c05100b709bc469405188ee001a024c033119d00f6016803d008b07bc059403d802600f41b38170807b064c009402780920f1c06580e101be03f2003c45705e6001c14e4013805a00f40138149002500f6009819d030a1272009c0210026) (ReplayFast.packedGroup 4 0x24003400d839601640e78062801301b400d400780ee1322002c001000a002c0164005801e060c01e4003849e0292000c003000201bc00280d701310016001800100de019c012803f0019000600180d700020202001c05b08ee00440018055000a00bc05180530042004c02081eb00550016001805500b600cc001805500a2016c073400380b6000c00280390065001600a80050006016c01180110012001c00e401384f209f41168030800f11dc07f800700ba0632004c0b501460024473400788ee00440f6802900f205dc0424005802611dc00280070269004e003801300b601f403a401380b6001c0fa805b0046006441b80170069001e02d8007030601cc03f8012800f000c02d8007006700bc0514007802a000c00380690516020a003c02308ee001c01d8912800f008c23b8011007602fc48a4003802a016c011801100a2001c0198069006e000c05a80bf121100de03480510046004442080bf108500ce028805b0066014402d802100061072003c04b002a001c025845700b6011c062804f00ca0184019c04301cd001e034802308ee004400381ab017e0302001c0530042000a017c0330047016c01140038026000c03f805508ee004400e804103c2079c015c0a1005d000e026801308ee00440f680030081008e043808900da)) (q (ReplayFast.packedGroup 1 0xc00f8183000d000e00180010016060c0008009001600340638004801b00040068001001604e405c400d8366009a004c0010016079c00640078992) (ReplayFast.packedGroup 0 0xb6000425d800280030014000800a800b052c001c007003e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15455 : (runProg 6 (evenMask 217) (s15455,get4 s15455 0) p15455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h68 h74 h85 h88 h89 h104 h114 h119 h120 h126 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u128 := (R u120 (R u112 (R u96 Z3310 96) 112) 120)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u118 := (R (R u120 (R (R (R Z2890 u88 88) u104 104) u119 119) 120) u128 128)
  have u116 := (R (R u120 (R (R (R Z2891 u88 88) u104 104) u119 119) 120) u128 128)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s15455 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z6798 u68 68),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u32 Z1430 32),(R u48 Z2407 48),Z4973⟩,⟨⟨Z360,(R Z7193 u74 74),Z360,Z360⟩,(R u96 Z1653 96),Z2988,Z5110⟩,⟨⟨Z676,Z7544,Z676,Z676⟩,Z1977,Z3454,(R Z5501 u126 126)⟩,⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z2238,Z4774,(R Z6178 u74 74)⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R Z6902 u74 74),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,(R Z1489 u25 25),(R u48 Z2471 48),Z4999⟩,⟨⟨Z518,(R Z7224 u74 74),Z518,Z518⟩,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z3078 u52 52),Z5178⟩,⟨Z739,(R u48 Z2048 48),Z3616,Z5720⟩,⟨(R (R Z1195 u85 85) u88 88),(R u112 Z2280 112),Z4877,Z6342⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6999,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1534 32),(R u116 (R u113 Z2605 113) 116),Z5031⟩,⟨⟨Z590,(R Z7277 u74 74),Z590,Z590⟩,Z1817,Z3164,(R Z5234 u127 127)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2162,Z3764,(R Z5966 u68 68)⟩,⟨(R u89 (R Z1305 u81 81) 89),Z2333,Z4926,(R (R Z6714 u68 68) u74 74)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z7085,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u96 Z1599 96),(R u120 (R u118 Z2776 118) 120),Z5062⟩,⟨⟨Z647,Z7404,Z647,Z647⟩,Z1918,Z3335,Z5280⟩,⟨Z968,Z2204,Z4076,Z6066⟩,⟨(R u89 Z1388 89),(R u48 Z2359 48),Z4943,(R (R Z6754 u68 68) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6808 u68 68),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u96 Z1445 96),(R u112 Z2428 112),(R Z4978 u127 127)⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R Z7201 u74 74),(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,(R u113 (R u65 Z1704 65) 113),Z3006,Z5138⟩,⟨⟨Z694,Z7595,Z694,Z694⟩,(R u55 Z1996 55),Z3462,(R Z5541 u127 127)⟩,⟨(R u21 Z1101 21),Z2242,Z4799,(R Z6202 u74 74)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6908 u74 74),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u89 Z1505 89),(R u112 Z2477 112),Z5004⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),(R Z7250 u74 74),(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,Z1797,Z3105,(R (R Z5192 u126 126) u127 127)⟩,⟨Z749,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z3620,Z5744⟩,⟨(R u32 Z1209 32),(R u112 Z2287 112),Z4904,Z6410⟩⟩,⟨⟨⟨(R u65 Z238 65),Z7008,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1548 96),(R u120 (R u116 Z2660 116) 120),Z5036⟩,⟨⟨(R Z616 u68 68),Z7319,(R Z616 u68 68),(R Z616 u68 68)⟩,Z1846,Z3181,Z5252⟩,⟨(R u112 (R u96 Z823 96) 112),Z2170,Z3873,(R Z5994 u68 68)⟩,⟨Z1333,Z2340,Z4930,(R Z6721 u68 68)⟩⟩,⟨⟨⟨Z310,(R Z7173 u74 74),Z310,Z310⟩,(R u96 Z1604 96),(R u113 Z2927 113),Z5068⟩,⟨⟨Z652,Z7451,Z652,Z652⟩,Z1923,Z3392,(R Z5305 u126 126)⟩,⟨(R Z984 u81 81),Z2217,Z4212,(R Z6102 u74 74)⟩,⟨(R u89 Z1398 89),(R u48 Z2363 48),Z4947,(R (R Z6762 u68 68) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),(R Z6817 u68 68),(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,(R u96 Z1452 96),(R u112 Z2434 112),Z4985⟩,⟨⟨(R u65 Z447 65),(R Z7207 u74 74),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u2 Z1730 2),Z3028,Z5143⟩,⟨⟨Z706,Z7740,Z706,Z706⟩,Z2018,Z3514,(R Z5580 u127 127)⟩,⟨(R u118 Z1140 118),(R u48 Z2255 48),Z4819,Z6262⟩⟩,⟨⟨⟨(R u2 Z152 2),(R Z6916 u74 74),(R u2 Z152 2),(R u2 Z152 2)⟩,(R u32 Z1520 32),(R u113 Z2511 113),Z5014⟩,⟨⟨Z558,(R Z7258 u74 74),Z558,Z558⟩,Z1801,Z3121,Z5198⟩,⟨Z771,Z2133,Z3677,(R Z5867 u127 127)⟩,⟨(R u89 Z1283 89),Z2314,Z4911,Z6442⟩⟩,⟨⟨⟨Z263,(R Z7040 u74 74),Z263,Z263⟩,Z1572,(R u120 (R u116 Z2673 116) 120),(R Z5049 u126 126)⟩,⟨⟨Z622,Z7360,Z622,Z622⟩,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R u55 Z3225 55),Z5261⟩,⟨(R (R Z930 u66 66) u81 81),(R Z2185 u74 74),Z3878,(R Z6026 u68 68)⟩,⟨(R u89 Z1340 89),Z2345,(R Z4935 u126 126),(R (R Z6731 u68 68) u74 74)⟩⟩,⟨⟨⟨Z333,(R Z7179 u74 74),Z333,Z333⟩,(R u32 Z1636 32),(R u113 (R u89 Z2934 89) 113),Z5077⟩,⟨⟨Z660,Z7491,Z660,Z660⟩,Z1955,Z3397,Z5368⟩,⟨Z989,Z2226,Z4745,Z6130⟩,⟨(R u89 Z1402 89),(R u112 Z2378 112),Z4952,(R Z6779 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R Z6854 u68 68),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,Z1466,(R u48 Z2461 48),Z4994⟩,⟨⟨(R u2 Z470 2),(R Z7217 u74 74),(R u2 Z470 2),(R u2 Z470 2)⟩,(R (R Z1761 u66 66) u114 114),(R Z3047 u127 127),Z5152⟩,⟨⟨Z724,Z7774,Z724,Z724⟩,(R (R Z2027 u104 104) u119 119),Z3575,Z5658⟩,⟨(R u21 Z1160 21),(R u112 Z2273 112),(R Z4857 u126 126),Z6314⟩⟩,⟨⟨⟨Z158,Z6949,Z158,Z158⟩,(R u32 Z1530 32),(R u113 Z2518 113),(R Z5019 u126 126)⟩,⟨⟨Z562,(R Z7265 u74 74),Z562,Z562⟩,Z1812,(R (R Z3153 u126 126) u127 127),Z5217⟩,⟨Z777,Z2144,Z3759,Z5895⟩,⟨(R u89 Z1299 89),Z2327,Z4922,Z6574⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z7050 u74 74),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u32 Z1577 32),(R u113 Z2724 113),Z5057⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z7376,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,Z1905,(R u48 (R u32 Z3280 32) 48),(R Z5266 u126 126)⟩,⟨Z936,Z2189,Z3886,Z6042⟩,⟨Z1377,(R u48 Z2349 48),Z4939,(R (R Z6748 u68 68) u74 74)⟩⟩,⟨⟨⟨Z351,(R Z7187 u74 74),Z351,Z351⟩,(R u96 Z1644 96),Z2946,Z5097⟩,⟨⟨Z668,Z7529,Z668,Z668⟩,(R u118 Z1960 118),Z3437,(R Z5380 u126 126)⟩,⟨(R u116 Z1019 116),Z2232,Z4760,(R Z6170 u74 74)⟩,⟨(R u32 Z1419 32),Z2401,Z4968,(R Z6785 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z6799 u68 68),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1432 32),(R u48 Z2409 48),Z4974⟩,⟨⟨Z377,(R Z7194 u74 74),Z377,Z377⟩,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R Z2997 u114 114) u126 126),Z5116⟩,⟨⟨Z680,Z7545,Z680,Z680⟩,(R u55 Z1989 55),Z3455,(R Z5502 u127 127)⟩,⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z2239,Z4778,(R Z6182 u74 74)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6903 u74 74),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u89 Z1498 89),(R u112 Z2472 112),(R Z5000 u126 126)⟩,⟨⟨Z519,(R Z7226 u74 74),Z519,Z519⟩,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R u116 Z3080 116),Z5184⟩,⟨Z741,Z2083,Z3617,Z5727⟩,⟨(R (R (R Z1196 u85 85) u88 88) u119 119),(R u112 Z2281 112),(R Z4896 u126 126),Z6346⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7000,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1535 32),(R u113 Z2615 113),Z5033⟩,⟨⟨Z591,(R Z7292 u74 74),Z591,Z591⟩,Z1818,Z3165,Z5236⟩,⟨(R u112 (R u96 Z813 96) 112),Z2164,Z3830,(R Z5974 u68 68)⟩,⟨(R u89 (R Z1306 u81 81) 89),Z2334,Z4927,(R Z6715 u68 68)⟩⟩,⟨⟨⟨Z300,Z7087,Z300,Z300⟩,(R u96 Z1600 96),(R (R u118 (R Z2785 u114 114) 118) u126 126),Z5063⟩,⟨⟨Z648,Z7409,Z648,Z648⟩,Z1919,Z3337,Z5287⟩,⟨Z970,Z2205,Z4084,Z6070⟩,⟨(R u89 Z1389 89),(R u48 Z2360 48),Z4944,(R (R Z6755 u68 68) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6809 u68 68),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1446 96),(R u112 Z2429 112),Z4979⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R Z7202 u74 74),(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,(R u113 (R u65 Z1705 65) 113),Z3009,Z5139⟩,⟨⟨Z695,Z7596,Z695,Z695⟩,(R u55 Z1997 55),Z3463,Z5543⟩,⟨(R Z1121 u54 54),(R u48 Z2243 48),Z4805,(R Z6226 u74 74)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6909 u74 74),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u89 Z1511 89),(R u112 Z2480 112),Z5006⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),(R Z7255 u74 74),(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,Z1798,Z3108,Z5195⟩,⟨Z761,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z3654,(R Z5745 u126 126)⟩,⟨(R u32 Z1215 32),Z2295,Z4905,Z6414⟩⟩,⟨⟨⟨Z247,Z7020,Z247,Z247⟩,(R u96 Z1556 96),(R u116 Z2664 116),Z5042⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z7322,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,(R u116 Z1847 116),(R Z3182 u54 54),Z5253⟩,⟨Z883,Z2176,Z3874,(R Z5998 u68 68)⟩,⟨(R u89 Z1335 89),Z2342,Z4931,(R Z6722 u68 68)⟩⟩,⟨⟨⟨Z320,(R Z7174 u74 74),Z320,Z320⟩,(R u96 Z1606 96),(R u113 (R u89 Z2928 89) 113),Z5070⟩,⟨⟨Z653,Z7453,Z653,Z653⟩,Z1924,Z3393,(R Z5306 u127 127)⟩,⟨(R Z985 u81 81),Z2219,Z4236,Z6106⟩,⟨(R u89 Z1399 89),(R u48 Z2364 48),Z4949,(R Z6765 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),(R Z6839 u68 68),(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,(R u96 Z1456 96),(R u112 Z2436 112),Z4991⟩,⟨⟨(R u89 (R u65 Z449 65) 89),(R Z7208 u74 74),(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,Z1749,Z3029,Z5145⟩,⟨⟨(R Z720 u74 74),Z7746,(R Z720 u74 74),(R Z720 u74 74)⟩,Z2021,Z3533,(R (R Z5586 u126 126) u127 127)⟩,⟨(R u118 Z1141 118),(R u48 Z2260 48),Z4820,Z6290⟩⟩,⟨⟨⟨(R u2 Z153 2),Z6922,(R u2 Z153 2),(R u2 Z153 2)⟩,(R u32 Z1521 32),(R u113 Z2512 113),Z5015⟩,⟨⟨Z559,(R Z7262 u74 74),Z559,Z559⟩,Z1808,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5202⟩,⟨Z772,Z2134,Z3708,(R (R Z5868 u126 126) u127 127)⟩,⟨(R u89 Z1284 89),Z2315,Z4913,Z6534⟩⟩,⟨⟨⟨Z267,(R Z7043 u74 74),Z267,Z267⟩,(R u32 Z1573 32),(R u116 Z2674 116),(R Z5050 u127 127)⟩,⟨⟨Z628,Z7361,Z628,Z628⟩,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R u55 Z3226 55),Z5262⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z2186 u74 74),Z3879,Z6030⟩,⟨(R u89 Z1342 89),Z2346,(R Z4936 u127 127),(R Z6734 u68 68)⟩⟩,⟨⟨⟨Z347,(R Z7180 u74 74),Z347,Z347⟩,(R u32 Z1640 32),(R u113 Z2936 113),Z5078⟩,⟨⟨Z665,Z7500,Z665,Z665⟩,(R u118 Z1956 118),Z3399,Z5375⟩,⟨(R Z1014 u52 52),Z2228,Z4751,Z6134⟩,⟨Z1411,(R u112 Z2385 112),Z4958,(R Z6780 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R Z6862 u68 68),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,(R u21 Z1475 21),(R u48 Z2462 48),Z4995⟩,⟨⟨Z471,(R Z7218 u74 74),Z471,Z471⟩,(R (R Z1762 u66 66) u114 114),(R Z3048 u127 127),Z5160⟩,⟨⟨Z735,Z7775,Z735,Z735⟩,(R (R Z2028 u104 104) u119 119),Z3589,(R Z5700 u126 126)⟩,⟨(R u55 (R u21 Z1161 21) 55),(R u112 Z2274 112),(R Z4858 u127 127),Z6318⟩⟩,⟨⟨⟨Z159,Z6951,Z159,Z159⟩,(R u32 Z1531 32),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R Z5020 u127 127)⟩,⟨⟨Z563,(R Z7269 u74 74),Z563,Z563⟩,Z1813,(R (R Z3154 u126 126) u127 127),Z5225⟩,⟨(R u48 (R u32 Z787 32) 48),Z2145,Z3760,(R Z5954 u68 68)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z2328,Z4923,Z6594⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z7051 u74 74),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u32 Z1579 32),(R u120 (R u118 Z2763 118) 120),Z5058⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z7398,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,Z1906,(R u48 (R u32 Z3283 32) 48),(R Z5267 u127 127)⟩,⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z2193,Z4056,Z6046⟩,⟨Z1379,(R u48 Z2350 48),Z4940,(R (R Z6749 u68 68) u74 74)⟩⟩,⟨⟨⟨Z353,(R Z7188 u74 74),Z353,Z353⟩,(R u96 Z1646 96),Z2958,(R Z5100 u126 126)⟩,⟨⟨Z669,Z7530,Z669,Z669⟩,(R u118 Z1967 118),Z3439,Z5391⟩,⟨(R u116 Z1024 116),Z2235,Z4763,(R Z6171 u74 74)⟩,⟨(R u32 Z1420 32),(R u48 Z2402 48),Z4969,(R Z6793 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z6804 u68 68),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z1440 96),(R u48 Z2410 48),Z4976⟩,⟨⟨Z378,(R Z7199 u74 74),Z378,Z378⟩,(R u113 (R u65 Z1695 65) 113),Z2999,Z5122⟩,⟨⟨Z692,Z7551,Z692,Z692⟩,Z1990,Z3456,Z5537⟩,⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z2240,Z4779,(R Z6194 u74 74)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6904 u74 74),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u89 Z1499 89),(R u112 Z2473 112),(R Z5001 u127 127)⟩,⟨⟨Z522,(R Z7248 u74 74),Z522,Z522⟩,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R u116 Z3087 116),(R Z5185 u126 126)⟩,⟨Z742,Z2084,Z3618,Z5733⟩,⟨(R (R (R Z1198 u85 85) u88 88) u119 119),(R u112 Z2285 112),(R Z4897 u127 127),Z6350⟩⟩,⟨⟨⟨(R u65 Z231 65),Z7001,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1546 96),(R u113 Z2616 113),(R Z5034 u126 126)⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z7305,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,(R Z1843 u52 52),(R Z3179 u54 54),Z5242⟩,⟨(R u112 (R u96 Z819 96) 112),Z2165,Z3859,(R Z5978 u68 68)⟩,⟨Z1327,Z2338,Z4928,(R Z6717 u68 68)⟩⟩,⟨⟨⟨Z308,Z7097,Z308,Z308⟩,(R u96 Z1601 96),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),Z5064⟩,⟨⟨Z650,Z7410,Z650,Z650⟩,Z1920,Z3339,Z5298⟩,⟨Z971,Z2208,Z4100,Z6094⟩,⟨Z1394,(R u48 Z2361 48),Z4945,(R (R Z6756 u68 68) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z6810 u68 68),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R u96 Z1450 96),(R u112 Z2431 112),Z4981⟩,⟨⟨(R u65 Z443 65),(R Z7205 u74 74),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1712,Z3018,Z5140⟩,⟨⟨Z697,Z7733,Z697,Z697⟩,Z2014,Z3465,Z5561⟩,⟨Z1138,(R u48 Z2248 48),Z4816,(R Z6230 u74 74)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6910 u74 74),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1516 u85 85),(R u112 Z2483 112),Z5007⟩,⟨⟨Z551,(R Z7256 u74 74),Z551,Z551⟩,Z1799,Z3109,Z5196⟩,⟨Z766,Z2110,Z3658,(R Z5746 u127 127)⟩,⟨(R u32 Z1218 32),Z2312,Z4907,Z6418⟩⟩,⟨⟨⟨Z261,(R Z7037 u74 74),Z261,Z261⟩,(R u96 Z1557 96),(R u120 (R u116 Z2671 116) 120),Z5044⟩,⟨⟨Z618,Z7353,Z618,Z618⟩,(R (R Z1866 u68 68) u104 104),(R Z3184 u54 54),Z5258⟩,⟨(R u2 Z895 2),Z2179,Z3875,(R Z6018 u68 68)⟩,⟨(R u89 Z1337 89),Z2343,Z4932,(R Z6724 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),(R Z7175 u74 74),(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,(R Z1624 u127 127),(R u113 Z2930 113),(R Z5071 u126 126)⟩,⟨⟨Z654,Z7454,Z654,Z654⟩,(R Z1948 u54 54),Z3394,Z5342⟩,⟨(R Z986 u81 81),Z2223,Z4536,Z6110⟩,⟨(R u89 Z1400 89),(R u112 Z2375 112),(R Z4950 u126 126),(R Z6766 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R Z6840 u68 68),(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,(R u96 Z1457 96),(R u48 Z2456 48),Z4992⟩,⟨⟨(R u65 Z450 65),(R Z7213 u74 74),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1759 u114 114),Z3035,(R Z5146 u126 126)⟩,⟨⟨Z721,Z7747,Z721,Z721⟩,(R (R Z2024 u104 104) u119 119),Z3564,Z5603⟩,⟨(R (R Z1142 u85 85) u88 88),(R u48 Z2261 48),Z4843,Z6294⟩⟩,⟨⟨⟨(R u2 Z154 2),Z6923,(R u2 Z154 2),(R u2 Z154 2)⟩,(R u32 Z1522 32),(R u113 Z2513 113),Z5016⟩,⟨⟨Z560,(R Z7263 u74 74),Z560,Z560⟩,Z1809,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5203⟩,⟨Z774,Z2135,Z3733,(R (R Z5872 u126 126) u127 127)⟩,⟨(R u89 Z1286 89),Z2318,Z4916,Z6562⟩⟩,⟨⟨⟨Z282,(R Z7044 u74 74),Z282,Z282⟩,(R u32 Z1575 32),(R u118 (R u113 Z2712 113) 118),(R Z5055 u127 127)⟩,⟨⟨Z634,Z7362,Z634,Z634⟩,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z3234,Z5263⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z2187 u74 74),Z3880,(R Z6034 u74 74)⟩,⟨(R Z1359 u74 74),Z2347,Z4937,(R Z6735 u68 68)⟩⟩,⟨⟨⟨Z348,(R Z7185 u74 74),Z348,Z348⟩,(R u32 Z1642 32),(R u113 (R u89 Z2937 89) 113),Z5083⟩,⟨⟨Z666,Z7522,Z666,Z666⟩,Z1957,Z3433,Z5376⟩,⟨(R Z1015 u52 52),Z2229,Z4754,Z6138⟩,⟨Z1413,(R u112 Z2387 112),Z4966,(R Z6783 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),(R Z6884 u74 74),(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,(R u21 Z1481 21),(R u48 Z2463 48),Z4996⟩,⟨⟨Z472,(R Z7219 u74 74),Z472,Z472⟩,(R (R Z1763 u66 66) u114 114),(R Z3050 u127 127),Z5167⟩,⟨⟨Z736,Z7781,Z736,Z736⟩,(R u48 Z2039 48),Z3614,(R Z5701 u127 127)⟩,⟨(R u55 (R u21 Z1164 21) 55),(R u112 Z2275 112),Z4860,Z6322⟩⟩,⟨⟨⟨Z161,Z6957,Z161,Z161⟩,(R u32 Z1532 32),(R u116 (R u113 Z2603 113) 116),Z5029⟩,⟨⟨Z564,(R Z7270 u74 74),Z564,Z564⟩,Z1814,(R (R Z3155 u126 126) u127 127),Z5227⟩,⟨(R u48 (R u32 Z793 32) 48),Z2156,Z3762,(R Z5958 u68 68)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z2330,Z4924,Z6646⟩⟩,⟨⟨⟨(R Z296 u66 66),Z7054,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1581 32),(R u120 (R u118 Z2764 118) 120),Z5059⟩,⟨⟨Z645,Z7401,Z645,Z645⟩,Z1911,Z3331,Z5269⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z2202,Z4060,Z6050⟩,⟨Z1380,(R u48 Z2351 48),Z4941,(R (R Z6750 u68 68) u74 74)⟩⟩,⟨⟨⟨Z354,(R Z7189 u74 74),Z354,Z354⟩,(R u96 Z1648 96),Z2959,Z5104⟩,⟨⟨Z670,Z7532,Z670,Z670⟩,(R u118 Z1969 118),Z3451,(R (R Z5417 u126 126) u127 127)⟩,⟨(R (R Z1036 u68 68) u88 88),Z2236,Z4769,(R Z6174 u74 74)⟩,⟨(R u32 Z1425 32),(R u48 Z2404 48),Z4971,(R Z6796 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z6805 u68 68),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u96 Z1444 96),(R u48 Z2411 48),(R Z4977 u126 126)⟩,⟨⟨Z379,(R Z7200 u74 74),Z379,Z379⟩,(R u113 (R u65 Z1701 65) 113),Z3005,Z5133⟩,⟨⟨Z693,Z7588,Z693,Z693⟩,(R u55 Z1993 55),Z3460,(R Z5540 u126 126)⟩,⟨Z1095,Z2241,Z4793,(R Z6198 u74 74)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6907 u74 74),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u89 Z1504 89),(R u112 Z2476 112),Z5002⟩,⟨⟨Z531,(R Z7249 u74 74),Z531,Z531⟩,Z1796,(R Z3101 u128 128),(R Z5186 u127 127)⟩,⟨Z748,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z3619,(R Z5742 u127 127)⟩,⟨(R (R Z1199 u88 88) u119 119),(R u112 Z2286 112),(R (R Z4903 u126 126) u127 127),Z6362⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7007,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1547 96),(R u113 Z2617 113),(R Z5035 u127 127)⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z7306,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,(R Z1844 u52 52),(R Z3180 u54 54),Z5247⟩,⟨(R u112 (R u96 Z822 96) 112),Z2167,Z3861,(R Z5990 u68 68)⟩,⟨(R Z1328 u25 25),Z2339,Z4929,(R Z6718 u68 68)⟩⟩,⟨⟨⟨Z309,Z7155,Z309,Z309⟩,(R u96 Z1603 96),(R u113 Z2924 113),Z5065⟩,⟨⟨Z651,Z7413,Z651,Z651⟩,Z1922,Z3341,Z5304⟩,⟨Z979,Z2209,Z4172,Z6098⟩,⟨(R u89 Z1397 89),(R u48 Z2362 48),Z4946,(R (R Z6757 u68 68) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R Z6811 u68 68),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,(R u96 Z1451 96),(R u112 Z2432 112),Z4983⟩,⟨⟨(R u89 (R u65 Z446 65) 89),(R Z7206 u74 74),(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,(R u2 Z1727 2),(R (R (R Z3025 u51 51) u57 57) u187 187),Z5141⟩,⟨⟨Z705,Z7739,Z705,Z705⟩,Z2016,Z3510,(R Z5579 u126 126)⟩,⟨(R u118 Z1139 118),(R u48 Z2254 48),Z4818,Z6234⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z6915 u74 74),(R Z139 u68 68),(R Z139 u68 68)⟩,Z1519,(R (R u112 (R Z2487 u104 104) 112) u128 128),Z5013⟩,⟨⟨Z557,(R Z7257 u74 74),Z557,Z557⟩,Z1800,Z3115,Z5197⟩,⟨Z767,Z2131,Z3675,(R (R Z5862 u126 126) u127 127)⟩,⟨(R u89 Z1281 89),Z2313,Z4910,Z6422⟩⟩,⟨⟨⟨Z262,(R Z7039 u74 74),Z262,Z262⟩,(R u96 Z1559 96),(R u120 (R u116 Z2672 116) 120),(R Z5046 u127 127)⟩,⟨⟨Z621,Z7354,Z621,Z621⟩,Z1871,(R u55 Z3222 55),Z5259⟩,⟨Z920,(R Z2184 u74 74),Z3876,(R Z6022 u68 68)⟩,⟨(R u89 Z1338 89),Z2344,Z4934,(R Z6729 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),(R Z7178 u74 74),(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,(R u32 Z1633 32),(R u113 Z2933 113),(R Z5072 u127 127)⟩,⟨⟨Z658,Z7460,Z658,Z658⟩,(R Z1950 u54 54),Z3395,Z5353⟩,⟨(R Z988 u81 81),Z2224,Z4737,Z6114⟩,⟨(R u89 Z1401 89),(R u112 Z2376 112),(R Z4951 u127 127),(R Z6769 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),(R Z6847 u68 68),(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,(R u96 Z1458 96),(R u48 Z2457 48),Z4993⟩,⟨⟨(R u89 (R u65 Z452 65) 89),(R Z7214 u74 74),(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,(R Z1760 u66 66),Z3045,(R Z5147 u127 127)⟩,⟨⟨(R Z723 u74 74),Z7769,(R Z723 u74 74),(R Z723 u74 74)⟩,(R Z2025 u104 104),Z3566,(R Z5646 u127 127)⟩,⟨Z1148,(R u112 Z2269 112),Z4854,Z6298⟩⟩,⟨⟨⟨(R u2 Z155 2),Z6946,(R u2 Z155 2),(R u2 Z155 2)⟩,(R u32 Z1523 32),(R u113 Z2515 113),Z5018⟩,⟨⟨Z561,(R Z7264 u74 74),Z561,Z561⟩,Z1810,(R (R Z3152 u126 126) u127 127),Z5211⟩,⟨Z775,Z2136,Z3758,(R Z5875 u68 68)⟩,⟨(R u89 Z1293 89),Z2326,Z4921,Z6570⟩⟩,⟨⟨⟨Z293,(R Z7046 u74 74),Z293,Z293⟩,(R u32 Z1576 32),(R u118 (R u113 Z2713 113) 118),(R (R Z5056 u126 126) u127 127)⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z7375,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,Z1899,(R u48 (R u32 Z3274 32) 48),Z5265⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z2188 u74 74),Z3881,(R Z6035 u74 74)⟩,⟨Z1360,Z2348,Z4938,(R Z6738 u68 68)⟩⟩,⟨⟨⟨Z350,(R Z7186 u74 74),Z350,Z350⟩,(R u96 Z1643 96),(R u113 (R u89 Z2939 89) 113),Z5091⟩,⟨⟨Z667,Z7523,Z667,Z667⟩,(R u118 Z1958 118),Z3434,Z5379⟩,⟨Z1017,Z2230,Z4757,Z6142⟩,⟨(R u32 Z1414 32),(R u112 Z2389 112),Z4967,(R Z6784 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),(R Z6901 u74 74),(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,(R u21 Z1486 21),(R u48 Z2468 48),Z4997⟩,⟨⟨Z512,(R Z7220 u74 74),Z512,Z512⟩,Z1765,Z3075,Z5173⟩,⟨Z737,(R u48 Z2045 48),Z3615,Z5712⟩,⟨(R u55 Z1167 55),(R u112 Z2279 112),Z4863,Z6338⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6961,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1533 32),(R u116 (R u113 Z2604 113) 116),Z5030⟩,⟨⟨Z567,(R Z7271 u74 74),Z567,Z567⟩,Z1815,(R Z3156 u126 126),Z5230⟩,⟨(R u48 (R u32 Z796 32) 48),Z2158,Z3763,(R (R Z5962 u68 68) u74 74)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z2332,Z4925,(R Z6713 u68 68)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z7082,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u32 Z1582 32),(R u118 Z2770 118),Z5060⟩,⟨⟨Z646,Z7403,Z646,Z646⟩,Z1912,Z3333,Z5272⟩,⟨Z967,Z2203,Z4068,Z6062⟩,⟨(R Z1382 u25 25),(R u48 Z2352 48),Z4942,(R (R Z6751 u68 68) u74 74)⟩⟩,⟨⟨⟨Z359,(R Z7192 u74 74),Z359,Z359⟩,(R u96 Z1650 96),Z2962,Z5107⟩,⟨⟨Z671,Z7539,Z671,Z671⟩,(R Z1972 u104 104),Z3452,Z5459⟩,⟨(R u21 Z1044 21),Z2237,Z4773,(R Z6175 u74 74)⟩,⟨(R u32 Z1426 32),(R u48 Z2405 48),Z4972,(R Z6797 u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15455 ok15455)
