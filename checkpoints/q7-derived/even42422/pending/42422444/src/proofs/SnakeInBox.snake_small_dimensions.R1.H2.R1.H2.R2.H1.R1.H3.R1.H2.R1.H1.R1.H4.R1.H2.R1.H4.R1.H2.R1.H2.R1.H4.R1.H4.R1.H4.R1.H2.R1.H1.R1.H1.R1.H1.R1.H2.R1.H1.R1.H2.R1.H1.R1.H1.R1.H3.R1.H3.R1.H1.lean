import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s31647 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 7895891089861657165840) (lf 548875) (lf 548875)) (node (lf 128104984289445) (lf 9371864822732938641460) (lf 128104984289445) (lf 128104984289445)) (node (lf 120410953375891) (lf 1108019659557224564) (lf 120410953375891) (lf 120410953375891)) (node (lf 69827377979451) (lf 137450094542886) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 112710479093893) (lf 7379481339386699038744) (lf 112710479093893) (lf 112710479093893)) (node (lf 134153036562613) (lf 9150548940839411433544) (lf 134153036562613) (lf 134153036562613)) (node (lf 121510733439131) (lf 6124958620587021942796) (lf 121510733439131) (lf 121510733439131)) (lf 3211529)) (node (node (lf 152837887868952) (lf 9371900838335818137628) (lf 152837887868952) (lf 152837887868952)) (node (lf 16980091037) (lf 1157515273583230988) (lf 16980091037) (lf 16980091037)) (node (lf 1712289) (lf 7748371179367729233934) (lf 1712289) (lf 1712289)) (lf 3522881)) (node (node (lf 270367) (lf 9150368779262130241576) (lf 270367) (lf 270367)) (node (lf 1035945575462789254) (lf 1107975679092113444) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1126035163149394130) (lf 9224317877447106904090) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3244411))) (node (node (node (lf 1122313) (lf 9371720687753653223440) (lf 1122313) (lf 1122313)) (node (lf 1351112876781576204) (lf 8855337975369133785142) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1098999269854716114) (lf 7748272096877392019464) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144052310303523002) (lf 1108013059601662020) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 25840603750411) (lf 7896161310237346398232) (lf 25840603750411) (lf 25840603750411)) (node (lf 1107989974287311014) (lf 9150666037728258162766) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6241820701) (lf 9002704739286475030540) (lf 6241820701) (lf 6241820701)) (lf 3277077)) (node (node (lf 50029725442059) (lf 7600842271570151194654) (lf 50029725442059) (lf 50029725442059)) (node (lf 12819226783) (lf 1157509776159227918) (lf 12819226783) (lf 12819226783)) (node (lf 15503777959) (lf 9530015758) (lf 15503777959) (lf 15503777959)) (lf 3195219)) (node (node (lf 125905692598437) (lf 7896134297435675148328) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107668906121) (lf 1157560355305472038) (lf 128107668906121) (lf 128107668906121)) (node (lf 134705544077493) (lf 9076545771971115532324) (lf 134705544077493) (lf 134705544077493)) (lf 819738699561877528))) (node (node (node (lf 110512261111941) (lf 9298059812248247402512) (lf 110512261111941) (lf 110512261111941)) (node (lf 855780697969049742) (lf 9371927874227233570870) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 135804250415303) (lf 738665110243147784) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204578889919) (lf 137452242026566) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 927837190414786694) (lf 9371657643955939688476) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12416622761) (lf 9372081014206750490710) (lf 12416622761) (lf 12416622761)) (node (lf 6376087583) (lf 1044912086343778316) (lf 6376087583) (lf 6376087583)) (lf 3408159)) (node (node (lf 120409073901723) (lf 8855256897381701435422) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515681) (lf 1107974028549603342) (lf 1515681) (lf 1515681)) (node (lf 136905372803273) (lf 9224416950041839468558) (lf 136905372803273) (lf 136905372803273)) (lf 3228003)) (node (node (lf 161631833489447) (lf 9371900847131911159852) (lf 161631833489447) (lf 161631833489447)) (node (lf 14027448519) (lf 945864784204152902) (lf 14027448519) (lf 14027448519)) (node (lf 140204444672215) (lf 115459727441956) (lf 140204444672215) (lf 140204444672215)) (lf 1134993975838007326))) (node (node (node (lf 42332338626571) (lf 6198817661073102192664) (lf 42332338626571) (lf 42332338626571)) (node (lf 3959873589) (lf 9298122885732774887482) (lf 3959873589) (lf 3959873589)) (node (lf 8120901657) (lf 7748524298456525225992) (lf 8120901657) (lf 8120901657)) (node (lf 3187075) (lf 137455329034356) (lf 3187075) (lf 3187075))) (node (node (lf 7674638256168252833928) (lf 8855256896282189807644) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094124085) (lf 88519813398536) (lf 4094124085) (lf 4094124085)) (node (lf 1056857) (lf 9076842996352382992396) (lf 1056857) (lf 1056857)) (lf 3391789)) (node (node (lf 990895282853224588) (lf 8855364983772758523934) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12027664488512367419458) (lf 1098966830100152346) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 7583948847) (lf 747682205102555162) (lf 7583948847) (lf 7583948847)) (lf 3309941)) (node (node (lf 57727112241189) (lf 9150512897748741242926) (lf 57727112241189) (lf 57727112241189)) (node (lf 16174948559) (lf 1098993768604794962) (lf 16174948559) (lf 16174948559)) (node (lf 66528440393833) (lf 1107976775717650470) (lf 66528440393833) (lf 66528440393833)) (lf 963870381587324982)))) (node (node (node (node (lf 1204359) (lf 7379400270195359711248) (lf 1204359) (lf 1204359)) (node (lf 6789194545579406164104) (lf 8855392017465150701620) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 981902380739747986) (lf 1126035157578367094) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69827243630683) (lf 1044943972181000260) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 918820095555379332) (lf 7822230218754297856024) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1499191) (lf 9372026963314640552008) (lf 1499191) (lf 1499191)) (node (lf 138003676356819) (lf 8559928838321111941132) (lf 138003676356819) (lf 138003676356819)) (lf 3178765)) (node (node (lf 204809) (lf 9371927859933582409756) (lf 204809) (lf 204809)) (node (lf 4228341791) (lf 891801246301208588) (lf 4228341791) (lf 4228341791)) (node (lf 1990885) (lf 9076536752677232869390) (lf 1990885) (lf 1990885)) (lf 3260741)) (node (node (lf 1319071) (lf 8855256902879259574312) (lf 1319071) (lf 1319071)) (node (lf 48933166964805) (lf 91268122705958) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528305913909) (lf 134150754304026) (lf 66528305913909) (lf 66528305913909)) (lf 3416479))) (node (node (node (lf 40134926082057) (lf 7822230214356251344912) (lf 40134926082057) (lf 40134926082057)) (node (lf 12684992677) (lf 7896134305132256542774) (lf 12684992677) (lf 12684992677)) (node (lf 134155184283858) (lf 9076437670186895654920) (lf 134155184283858) (lf 134155184283858)) (node (lf 114852675792889672658288700) (lf 16778215492) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9961593097067841052682) (lf 9372026936926361485336) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 135252682399910) (lf 9372081009808703979598) (lf 135252682399910) (lf 135252682399910)) (node (lf 14832853205) (lf 7748371178268217606156) (lf 14832853205) (lf 14832853205)) (lf 3277079)) (node (node (lf 50031738740763) (lf 6715425577628246376478) (lf 50031738740763) (lf 50031738740763)) (node (lf 499761) (lf 88520216051726) (lf 499761) (lf 499761)) (node (lf 66528037642281) (lf 8560181040999756775438) (lf 66528037642281) (lf 66528037642281)) (lf 3342675)) (node (node (lf 99517413499013) (lf 9371873823335123632168) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044953874766045320) (lf 141300532297796) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 9150688575524852891828) (lf 1044925280483311652) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 1143997876692082712))) (node (node (node (lf 110512261243017) (lf 9372026932528314974224) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703085) (lf 9298276005921082507318) (lf 7583703085) (lf 7583703085)) (node (lf 9076798002144061571270) (lf 9076536749378697986056) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153061709118423230) (lf 127557442535506) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 9346855575561) (lf 6641602571436743295004) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622825) (lf 9372063014101892137072) (lf 16711622825) (lf 16711622825)) (node (lf 14967070935) (lf 1125976880844406796) (lf 14967070935) (lf 14967070935)) (lf 3260709)) (node (node (lf 981886983952629915) (lf 7600896314765679738910) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105505) (lf 738678859909857306) (lf 2105505) (lf 2105505)) (node (lf 9150666052579048063176) (lf 9076897040647423164430) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3178857)) (node (node (lf 127005338443943) (lf 7822230230848925761582) (lf 127005338443943) (lf 127005338443943)) (node (lf 14966972559) (lf 13288874054) (lf 14966972559) (lf 14966972559)) (node (lf 135805995245751) (lf 127554355527716) (lf 135805995245751) (lf 135805995245751)) (lf 1080956277062393896))) (node (node (node (lf 42333143965709) (lf 7379409281792660979736) (lf 42333143965709) (lf 42333143965709)) (node (lf 20535787574) (lf 9298140900131284402234) (lf 20535787574) (lf 20535787574)) (node (lf 14564384921) (lf 9076689871766028861448) (lf 14564384921) (lf 14564384921)) (lf 3260675)) (node (node (lf 5704491033) (lf 8043618171436002656284) (lf 5704491033) (lf 5704491033)) (node (lf 4094009373) (lf 945844441561317384) (lf 4094009373) (lf 4094009373)) (node (lf 1827033) (lf 9224479999337111142412) (lf 1827033) (lf 1827033)) (lf 3277107)) (node (node (lf 6375596059) (lf 8855401012569777553438) (lf 6375596059) (lf 6375596059)) (node (lf 118211393167559) (lf 1125988427864424474) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523472943) (lf 9224119719063502241818) (lf 8523472943) (lf 8523472943)) (lf 3277175)) (node (node (lf 89464347826477860678582280) (lf 9150548926545760272430) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027432081) (lf 1126015366369067090) (lf 14027432081) (lf 14027432081)) (node (lf 136905775554793) (lf 9002902911963730853926) (lf 136905775554793) (lf 136905775554793)) (lf 1080973869248479299)))) (node (node (node (node (lf 11074117765) (lf 6862900443329807499280) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034123400) (lf 9372026952319524274228) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1744981) (lf 630578719186059272) (lf 1744981) (lf 1744981)) (node (lf 13946297033705294348346) (lf 1126008766681628740) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 7527046286980976582788) (lf 7896026202248525037592) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 450599) (lf 9372026965513663807564) (lf 450599) (lf 450599)) (node (lf 14698569883) (lf 9224011624975863758860) (lf 14698569883) (lf 14698569883)) (lf 3293455)) (node (node (lf 118759605141657) (lf 6420223629252828135454) (lf 118759605141657) (lf 118759605141657)) (node (lf 8523341855) (lf 1157552656979132428) (lf 8523341855) (lf 8523341855)) (node (lf 15638241445) (lf 8560036925811680657422) (lf 15638241445) (lf 15638241445)) (lf 3211591)) (node (node (lf 1351717) (lf 7600896320263237877800) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 1157540564095877158) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104664576213) (lf 9224470999834437779482) (lf 139104664576213) (lf 139104664576213)) (lf 3383707))) (node (node (node (lf 1188989886728962057) (lf 7896026197850478526480) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1433647) (lf 9371873831031705026614) (lf 1433647) (lf 1433647)) (node (lf 6376054867) (lf 7305604282303086018568) (lf 6376054867) (lf 6376054867)) (node (lf 1153060609606975708) (lf 8560235114981610897478) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 96216999387271) (lf 6862900449926877265948) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825639449) (lf 9372062998708729348180) (lf 3825639449) (lf 3825639449)) (node (lf 14832804045) (lf 747674508521160716) (lf 14832804045) (lf 14832804045)) (lf 3244315)) (node (node (lf 10404369013426366930954) (lf 7896017198347805163550) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1564849) (lf 945844441963970574) (lf 1564849) (lf 1564849)) (node (lf 1621361843598065704) (lf 9224263827654508593166) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3408225)) (node (node (lf 1026919682631073957) (lf 9371909852132142661672) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1786062) (lf 141302814277700) (lf 1786062) (lf 1786062)) (node (lf 69827109511255) (lf 1125990074983940132) (lf 69827109511255) (lf 69827109511255)) (lf 783713201077731358))) (node (node (node (lf 7379454317793297612932) (lf 5829873772398985314328) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879702701) (lf 8855337977568157040698) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568621101254) (lf 91268592222216) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1056893) (lf 135254024044626) (lf 1056893) (lf 1056893))) (node (node (lf 82209907429036952849072140) (lf 6715425576528734748700) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8254873627) (lf 141300532297761) (lf 8254873627) (lf 8254873627)) (node (lf 14967038159) (lf 9002902897670079692812) (lf 14967038159) (lf 14967038159)) (lf 3211559)) (node (node (lf 1946378253) (lf 8855274911780210950174) (lf 1946378253) (lf 1946378253)) (node (lf 680003) (lf 891801247240732698) (lf 680003) (lf 680003)) (node (lf 9150666052579047833768) (lf 738675005847797786) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3260783)) (node (node (lf 819750800968704134) (lf 8043618181331607306286) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5436465169) (lf 1107994370789785670) (lf 5436465169) (lf 5436465169)) (node (lf 135805189939383) (lf 137449960325156) (lf 135805189939383) (lf 135805189939383)) (lf 819750794189783086))) (node (node (node (lf 9887797112474236461066) (lf 8043492068447412797464) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 499765) (lf 9372080998813587701818) (lf 499765) (lf 499765)) (node (lf 16711885001) (lf 127552476479496) (lf 16711885001) (lf 16711885001)) (lf 3326211)) (node (node (lf 151738242007064) (lf 9371783744745506291740) (lf 151738242007064) (lf 151738242007064)) (node (lf 12685107373) (lf 17248092168) (lf 12685107373) (lf 12685107373)) (node (lf 1810649) (lf 7748326143371455447054) (lf 1810649) (lf 1810649)) (lf 3391803)) (node (node (lf 6375858207) (lf 9298140884738121613342) (lf 6375858207) (lf 6375858207)) (node (lf 118210990497927) (lf 891802896977936420) (lf 118210990497927) (lf 118210990497927)) (node (lf 140753663295664) (lf 1098962979258925082) (lf 140753663295664) (lf 140753663295664)) (lf 3408249)) (node (node (lf 92919941079177) (lf 9298276001523035996206) (lf 92919941079177) (lf 92919941079177)) (node (lf 12470404365078758056002) (lf 1157559260223012968) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 136904835801273) (lf 115459861659686) (lf 136904835801273) (lf 136904835801273)) (lf 1117010363385823299)))) (node (node (node (node (lf 13355786375) (lf 9371657637358869921808) (lf 13355786375) (lf 13355786375)) (node (lf 1523884) (lf 8855274924974350483510) (lf 1523884) (lf 1523884)) (node (lf 7852433477) (lf 5682236760618164142088) (lf 7852433477) (lf 7852433477)) (node (lf 1144052860663513306) (lf 1108000964973576260) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 43431850270731) (lf 7822320290746845429784) (lf 43431850270731) (lf 43431850270731)) (node (lf 7986405415) (lf 8855401038958056620110) (lf 7986405415) (lf 7986405415)) (node (lf 6241869909) (lf 7305604284502109274124) (lf 6241869909) (lf 6241869909)) (lf 3457297)) (node (node (lf 17044376608779) (lf 7822176178857304195102) (lf 17044376608779) (lf 17044376608779)) (node (lf 17114325179) (lf 1107974028415385612) (lf 17114325179) (lf 17114325179)) (node (lf 15638257863) (lf 9224119712466432475150) (lf 15638257863) (lf 15638257863)) (lf 3490121)) (node (node (lf 160532187643941) (lf 7600959370658021179432) (lf 160532187643941) (lf 160532187643941)) (node (lf 128107668906183) (lf 17248337958) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905641074869) (lf 7748380198661611896868) (lf 136905641074869) (lf 136905641074869)) (lf 1080943082922860560))) (node (node (node (lf 92918464454789) (lf 7822320286348798918672) (lf 92918464454789) (lf 92918464454789)) (node (lf 12819226791) (lf 8855401025763917086774) (lf 12819226791) (lf 12819226791)) (node (lf 6376054855) (lf 9002704737087451774984) (lf 6376054855) (lf 6376054855)) (node (lf 8523833463) (lf 9003056051943247773766) (lf 8523833463) (lf 8523833463))) (node (node (lf 113811198697607) (lf 8043492070646436053020) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416639157) (lf 9150666042126304673878) (lf 12416639157) (lf 12416639157)) (node (lf 14832738461) (lf 9002758782482003574796) (lf 14832738461) (lf 14832738461)) (lf 3440925)) (node (node (lf 120407060603027) (lf 7600878300367170224158) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548465) (lf 10805690382) (lf 1548465) (lf 1548465)) (node (lf 132506789388489) (lf 9076743918260092289038) (lf 132506789388489) (lf 132506789388489)) (lf 3514795)) (node (node (lf 1368103) (lf 9372080988917983051816) (lf 1368103) (lf 1368103)) (node (lf 14832738445) (lf 141303619682372) (lf 14832738445) (lf 14832738445)) (node (lf 1684415537923154006) (lf 9002902910864219226148) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 954849988058832926))) (node (node (node (lf 1812045835) (lf 6862891440528599253016) (lf 1812045835) (lf 1812045835)) (node (lf 11879686313) (lf 9150512904345811009594) (lf 11879686313) (lf 11879686313)) (node (lf 8120901717) (lf 1044909887320522760) (lf 8120901717) (lf 8120901717)) (node (lf 2105597) (lf 135255500439656) (lf 2105597) (lf 2105597))) (node (node (lf 114908697059465) (lf 6863008536317934354460) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819325083) (lf 1157503178686709768) (lf 12819325083) (lf 12819325083)) (node (lf 14966972575) (lf 115458116829196) (lf 14966972575) (lf 14966972575)) (lf 3326247)) (node (node (lf 85837127663781805736280076) (lf 7600959365160463040542) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459212463588810818) (lf 1044923634571608090) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 7584178255) (lf 90170288537626) (lf 7584178255) (lf 7584178255)) (lf 3482023)) (node (node (lf 1035927981531652230) (lf 8855337970971087274030) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436416017) (lf 1044950573076250706) (lf 5436416017) (lf 5436416017)) (node (lf 9150697582724241866934) (lf 945847186716393510) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1116988373153112110))) (node (node (node (lf 112709673787525) (lf 7379454317788934766616) (lf 112709673787525) (lf 112709673787525)) (node (lf 7852171301) (lf 9298086864632337252424) (lf 7852171301) (lf 7852171301)) (node (lf 1794139) (lf 135249057988616) (lf 1794139) (lf 1794139)) (lf 3482023)) (node (node (lf 5838725145) (lf 9371864809538799108124) (lf 5838725145) (lf 5838725145)) (node (lf 12685058205) (lf 1125988426656464904) (lf 12685058205) (lf 12685058205)) (node (lf 1777873) (lf 9224065669270903930894) (lf 1777873) (lf 1777873)) (lf 3408193)) (node (node (lf 999903581619609754) (lf 7379481348182792060968) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 127008023044231) (lf 11007172644) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443662547) (lf 108861986488346) (lf 16443662547) (lf 16443662547)) (lf 3506553)) (node (node (lf 101716168335497) (lf 7896026217641687826484) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410953392339) (lf 16510099574) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445854496202495295672) (lf 127554489745446) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 1144050653250650179))))) (node (node (node (node (node (lf 17314627594) (lf 5829873768000938803216) (lf 17314627594) (lf 17314627594)) (node (lf 101716168319113) (lf 7822347327737772490804) (lf 101716168319113) (lf 101716168319113)) (node (lf 133605092909203) (lf 1157560360539963508) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727732002907) (lf 9224471006431507546150) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 112711552835717) (lf 7822203197156533583896) (lf 112711552835717) (lf 112711552835717)) (node (lf 134152768102564) (lf 9371909869724328706120) (lf 134152768102564) (lf 134152768102564)) (node (lf 16846135515) (lf 639588117464072204) (lf 16846135515) (lf 16846135515)) (lf 3260681)) (node (node (lf 152837888065560) (lf 8855419025868775440412) (lf 152837888065560) (lf 152837888065560)) (node (lf 1564735) (lf 747686058225090572) (lf 1564735) (lf 1564735)) (node (lf 9445732885817342951584) (lf 8560027918612425900046) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3547567)) (node (node (lf 270365) (lf 9371729708147047514152) (lf 270365) (lf 270365)) (node (lf 1035945575865442438) (lf 1157560355171254308) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2007157) (lf 127553684439066) (lf 2007157) (lf 2007157)) (lf 3277179))) (node (node (node (lf 22541666230281) (lf 7822203192758487072784) (lf 22541666230281) (lf 22541666230281)) (node (lf 11068316686594672459788) (lf 9150485880549023481910) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 120960776315090) (lf 8559928836122088685576) (lf 120960776315090) (lf 120960776315090)) (node (lf 2072701) (lf 1126027458379579460) (lf 2072701) (lf 2072701))) (node (node (lf 43432789794827) (lf 9371900836136794882072) (lf 43432789794827) (lf 43432789794827)) (node (lf 135252682408119) (lf 9372026966613175435342) (lf 135252682408119) (lf 135252682408119)) (node (lf 8389369933) (lf 6125057699778824273932) (lf 8389369933) (lf 8389369933)) (lf 3293461)) (node (node (lf 50031738724379) (lf 7822203200455068467230) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 738678859104550926) (lf 17114325167) (lf 17114325167)) (node (lf 1108013067185733798) (lf 1098956382189158414) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3227987)) (node (node (lf 99517145063557) (lf 8855364989270316662824) (lf 99517145063557) (lf 99517145063557)) (node (lf 1044953874766045382) (lf 1125991177113255974) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9298276040563618513108) (lf 9224119724561060380708) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 900803493190197272))) (node (node (node (lf 92919001391241) (lf 9371864802941729341456) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288719405) (lf 9150666024534118629430) (lf 3288719405) (lf 3288719405)) (node (lf 122609976631495) (lf 7305649318299359805448) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153061709118619870) (lf 9076897071433748742214) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 927837191354318991) (lf 7379454319987958022172) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416622745) (lf 9372026973210245202010) (lf 12416622745) (lf 12416622745)) (node (lf 8523604055) (lf 9395798028) (lf 8523604055) (lf 8523604055)) (lf 3490079)) (node (node (lf 120409073868947) (lf 9371765731446508404766) (lf 120409073868947) (lf 120409073868947)) (node (lf 2105529) (lf 1157560353694859278) (lf 2105529) (lf 2105529)) (node (lf 136905372803241) (lf 134149948997646) (lf 136905372803241) (lf 136905372803241)) (lf 3260771)) (node (node (lf 161631833538599) (lf 9372026947921477763116) (lf 161631833538599) (lf 161631833538599)) (node (lf 14027448463) (lf 1157540566243360838) (lf 14027448463) (lf 14027448463)) (node (lf 140204444672183) (lf 9002956954059747770404) (lf 140204444672183) (lf 140204444672183)) (lf 1144001175226966046))) (node (node (node (lf 24740957888523) (lf 6641539518842936737816) (lf 24740957888523) (lf 24740957888523)) (node (lf 168229171806260) (lf 9371909862027747311674) (lf 168229171806260) (lf 168229171806260)) (node (lf 14564384981) (lf 8560181037701221892104) (lf 14564384981) (lf 14564384981)) (node (lf 3195139) (lf 137455463252086) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 9371765730346996776988) (lf 14161240211) (lf 14161240211)) (node (lf 4094124061) (lf 141296371531784) (lf 4094124061) (lf 4094124061)) (node (lf 729121) (lf 134149814779916) (lf 729121) (lf 729121)) (lf 3440941)) (node (node (lf 1302559) (lf 9371873817837565493278) (lf 1302559) (lf 1302559)) (node (lf 1468216364308684866) (lf 1107974029354909722) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 8523702351) (lf 7748380193164053757978) (lf 8523702351) (lf 8523702351)) (lf 3342709)) (node (node (lf 57727112241161) (lf 9298086850338686091310) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027448465) (lf 1157559258746617938) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445950812216) (lf 1125991174495567910) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1116992771199623222)))) (node (node (node (node (lf 9798992004) (lf 8043483056850111528976) (lf 9798992004) (lf 9798992004)) (node (lf 8560118009301034123428) (lf 9150539922645040398388) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1089988771796639890) (lf 1157562559697469558) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69827243630651) (lf 13288128580) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 918828891648401540) (lf 7896017195049270280216) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 466999) (lf 9372062992111659581512) (lf 466999) (lf 466999)) (node (lf 16846151899) (lf 78074720927756) (lf 16846151899) (lf 16846151899)) (lf 3244301)) (node (node (lf 729113) (lf 9372026939125384740892) (lf 729113) (lf 729113)) (node (lf 8523341883) (lf 945844441829752844) (lf 8523341883) (lf 8523341883)) (node (lf 1990887) (lf 9224110705267177717774) (lf 1990887) (lf 1990887)) (lf 3293509)) (node (node (lf 1319069) (lf 9150404808059149271080) (lf 1319069) (lf 1319069)) (node (lf 57729259987013) (lf 891803996489564198) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727329169461) (lf 135250265948186) (lf 68727329169461) (lf 68727329169461)) (lf 3506557))) (node (node (node (lf 1188972293469110281) (lf 7379517363785671557136) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11611185293) (lf 8855364996966898057270) (lf 11611185293) (lf 11611185293)) (node (lf 134155184308437) (lf 9224011622776840503304) (lf 134155184308437) (lf 134155184308437)) (node (lf 14020102025499227422780) (lf 1108019656671526980) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 9961593105863934074890) (lf 9372080980121890029592) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1515577) (lf 9150666041026793046100) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 8560027917512914272268) (lf 14832853197) (lf 14832853197)) (lf 3293463)) (node (node (lf 50031738707979) (lf 6862999530218191224862) (lf 50031738707979) (lf 50031738707979)) (node (lf 96718788214909369626001440) (lf 141296774184974) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 62129453998121) (lf 108861181181966) (lf 62129453998121) (lf 62129453998121)) (lf 3539285)) (node (node (lf 125906229502117) (lf 9371900844932887904296) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698537165) (lf 115459526115396) (lf 14698537165) (lf 14698537165)) (node (lf 9298262528114529304756) (lf 11006410788) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 711654507528044572))) (node (node (node (lf 6198790635083801870468) (lf 9298275985030361579536) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288670225) (lf 9372062982216054931510) (lf 3288670225) (lf 3288670225)) (node (lf 999917878962176198) (lf 747672309497905160) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1153061708849987774) (lf 9003056058540317540434) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 26939175854089) (lf 8043555121041219354652) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622809) (lf 9372081028500401651824) (lf 16711622809) (lf 16711622809)) (node (lf 14967070927) (lf 7748524300655548481548) (lf 14967070927) (lf 14967070927)) (lf 3309861)) (node (node (lf 981886983818403986) (lf 7822257243650597011486) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9445588753034933305504) (lf 747686059164614682) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9150666052579048063144) (lf 9224470993237368012814) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342697)) (node (node (lf 127004935774343) (lf 7600878309163263246382) (lf 127004935774343) (lf 127004935774343)) (node (lf 999913480378695822) (lf 17248600134) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 140204310323415) (lf 9076843009546522525732) (lf 140204310323415) (lf 140204310323415)) (lf 1116985074618228776))) (node (node (node (lf 42334217707533) (lf 7600770210677578252312) (lf 42334217707533) (lf 42334217707533)) (node (lf 1482805) (lf 9371927876426256826426) (lf 1482805) (lf 1482805)) (node (lf 14564368585) (lf 8560235080896750436360) (lf 14564368585) (lf 14564368585)) (lf 3285391)) (node (node (lf 5704687641) (lf 8855274910680699322396) (lf 5704687641) (lf 5704687641)) (node (lf 8389107757) (lf 1044923633363648520) (lf 8389107757) (lf 8389107757)) (node (lf 1827025) (lf 6051225688587089690638) (lf 1827025) (lf 1827025)) (lf 3309875)) (node (node (lf 52228882915343) (lf 9371909846634584522782) (lf 52228882915343) (lf 52228882915343)) (node (lf 127007486189767) (lf 1157562553523453978) (lf 127007486189767) (lf 127007486189767)) (node (lf 1648386739964330030) (lf 891797393312874522) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 3309943)) (node (node (lf 89464347826477860678565896) (lf 9371909855430677545006) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 16174948553) (lf 1157562557281550418) (lf 16174948553) (lf 16174948553)) (node (lf 136905775554777) (lf 9076689888258703278118) (lf 136905775554777) (lf 136905775554777)) (lf 1117002666804314179)))) (node (node (node (node (lf 90169349832837) (lf 7379409277394614468624) (lf 90169349832837) (lf 90169349832837)) (node (lf 8560118009301034107016) (lf 9372080995515052818484) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 64327135158341) (lf 8559919828922833928200) (lf 64327135158341) (lf 64327135158341)) (node (lf 13946306040904549089338) (lf 1044950569250865220) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1171471) (lf 9371765728147973521432) (lf 1171471) (lf 1171471)) (node (lf 7986405415) (lf 9298276018015710412876) (lf 7986405415) (lf 7986405415)) (node (lf 138003407855771) (lf 6051225687487578062860) (lf 138003407855771) (lf 138003407855771)) (lf 3375377)) (node (node (lf 972878685320454280) (lf 6715371534432717832222) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325111) (lf 10805673996) (lf 12819325111) (lf 12819325111)) (node (lf 16443547813) (lf 91268994875406) (lf 16443547813) (lf 16443547813)) (lf 3260743)) (node (node (lf 29140078370853) (lf 8043618178033072422952) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259970569) (lf 1044926383820439590) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104933028053) (lf 9224480007033692536858) (lf 139104933028053) (lf 139104933028053)) (lf 3506559))) (node (node (node (lf 92918464454791) (lf 9371765723749927010320) (lf 92918464454791) (lf 92918464454791)) (node (lf 3154436111) (lf 7896161326730020814902) (lf 3154436111) (lf 3154436111)) (node (lf 65426781003847) (lf 7748326140072920563720) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153060609606779068) (lf 115462009143366) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 113809185431687) (lf 7379409283991684235292) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825541145) (lf 9372081013107238862932) (lf 3825541145) (lf 3825541145)) (node (lf 16980353237) (lf 7748380185467472363532) (lf 16980353237) (lf 16980353237)) (lf 3277083)) (node (node (lf 10404369013426501148682) (lf 8043591150937750011934) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564833) (lf 1157540562485264398) (lf 1564833) (lf 1564833)) (node (lf 136904835915977) (lf 8560235084195285319694) (lf 136904835915977) (lf 136904835915977)) (lf 3440993)) (node (node (lf 1026915284316102788) (lf 9298239969427482083368) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1679437) (lf 1318980) (lf 1679437) (lf 1679437)) (node (lf 69827109511223) (lf 7748524313849688014884) (lf 69827109511223) (lf 69827109511223)) (lf 810734798842003486))) (node (node (node (lf 7379454317793767399558) (lf 6198808653873847435288) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879702697) (lf 9150485882748046737466) (lf 11879702697) (lf 11879702697)) (node (lf 1108007568553951430) (lf 9002758780282980319240) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056889) (lf 137453047332946) (lf 1056889) (lf 1056889))) (node (node (lf 82209907429036952849072136) (lf 7379508363183486566428) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11585104751533025091610) (lf 725156514947497992) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 17114587351) (lf 9076689873965052117004) (lf 17114587351) (lf 17114587351)) (lf 3227943)) (node (node (lf 4093878299) (lf 9150422816960100646942) (lf 4093878299) (lf 4093878299)) (node (lf 11953868503918762827842) (lf 1157533966220705818) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 9150666052578913616040) (lf 7305649328194964455450) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3285391)) (node (node (lf 1035927981531660455) (lf 9297996778346138517550) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 5436448841) (lf 1157560357452955718) (lf 5436448841) (lf 5436448841)) (node (lf 9372063017957968363734) (lf 9224471005331995918372) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 900815587818102830))) (node (node (node (lf 9887797121270329483274) (lf 9371657641756916432920) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 434213) (lf 9371864833728054919240) (lf 434213) (lf 434213)) (node (lf 14564270233) (lf 9076842994153359736840) (lf 14564270233) (lf 14564270233)) (lf 3350935)) (node (node (lf 151738242203672) (lf 7527172387765978988572) (lf 151738242203672) (lf 151738242203672)) (node (lf 12685107357) (lf 1098966828892192776) (lf 12685107357) (lf 12685107357)) (node (lf 1810641) (lf 84671925010446) (lf 1810641) (lf 1810641)) (lf 3506491)) (node (node (lf 86441664369572614550798350) (lf 9371927861033094037534) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 127008023109831) (lf 945846092506480676) (lf 127008023109831) (lf 127008023109831)) (node (lf 1153054011328954544) (lf 1107970178647883802) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3424633)) (node (node (lf 128104447402149) (lf 9372062977818008420398) (lf 128104447402149) (lf 128104447402149)) (node (lf 1522263958689046594) (lf 1157560359734657128) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9445854497302812360920) (lf 9002956955159259398182) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 1144031961552699459)))) (node (node (node (node (lf 11208351879) (lf 6420223621556246741008) (lf 11208351879) (lf 11208351879)) (node (lf 1523886) (lf 9297996782744185028662) (lf 1523886) (lf 1523886)) (node (lf 102762974726248130400632900) (lf 6051171642093026263048) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144052860663513274) (lf 1126015363751493700) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 25840603766799) (lf 7896107267041817853976) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669479) (lf 9150548944137946316878) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369947) (lf 7748326142271943819276) (lf 8389369947) (lf 8389369947)) (lf 3490065)) (node (node (lf 32437673631771) (lf 7895963155152276619294) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292335) (lf 1125988426924900364) (lf 12819292335) (lf 12819292335)) (node (lf 15638257831) (lf 891790796243107854) (lf 15638257831) (lf 15638257831)) (lf 3391821)) (node (node (lf 160532187676709) (lf 7896107275837910876200) (lf 160532187676709) (lf 160532187676709)) (node (lf 119310502125705) (lf 1098969579348983846) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104664461525) (lf 8560036937906308562980) (lf 139104664461525) (lf 139104664461525)) (lf 1143993478645571600))) (node (node (node (lf 110510650499205) (lf 7896107262643771342864) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745419407) (lf 9298122883533751631926) (lf 11745419407) (lf 11745419407)) (node (lf 7986667591) (lf 9076491713382424199176) (lf 7986667591) (lf 7986667591)) (node (lf 8523800671) (lf 9076843028238220197958) (lf 8523800671) (lf 8523800671))) (node (node (lf 113811198828687) (lf 8855148809891132719132) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639145) (lf 9372026971011221946454) (lf 12416639145) (lf 12416639145)) (node (lf 16980353181) (lf 9076545758776975998988) (lf 16980353181) (lf 16980353181)) (lf 3490077)) (node (node (lf 120409073885339) (lf 7822239229252087496734) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548449) (lf 17248141326) (lf 1548449) (lf 1548449)) (node (lf 136904835899593) (lf 127552879132686) (lf 136904835899593) (lf 136904835899593)) (lf 3539297)) (node (node (lf 30239724216359) (lf 7822230229749414133804) (lf 30239724216359) (lf 30239724216359)) (node (lf 120960239378572) (lf 135250735710276) (lf 120960239378572) (lf 120960239378572)) (node (lf 1684415537923153974) (lf 9076689887159191650340) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 981871586225709086))) (node (node (node (lf 1812062219) (lf 7379400274593406222360) (lf 1812062219) (lf 1812062219)) (node (lf 11879686289) (lf 8043735281518988918842) (lf 11879686289) (lf 11879686289)) (node (lf 5973385241) (lf 9127362568) (lf 5973385241) (lf 5973385241)) (node (lf 2105593) (lf 137454523727976) (lf 2105593) (lf 2105593))) (node (node (lf 114908697043081) (lf 7379517370382741323804) (lf 114908697043081) (lf 114908697043081)) (node (lf 16845889723) (lf 725164211529007112) (lf 16845889723) (lf 16845889723)) (node (lf 17114587295) (lf 9002956940865608237068) (lf 17114587295) (lf 17114587295)) (lf 3408169)) (node (node (lf 846764701413228684) (lf 7896107270340352737310) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1459212463857246274) (lf 1157552657918656538) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 7584178223) (lf 9002749782979330211866) (lf 7584178223) (lf 7584178223)) (lf 3506545)) (node (node (lf 1384489) (lf 9150485876150976970798) (lf 1384489) (lf 1384489)) (node (lf 7583965201) (lf 1157552661676752978) (lf 7583965201) (lf 7583965201)) (node (lf 9372063017957162926262) (lf 1044926379994939430) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 819754092724666420))) (node (node (node (lf 112710479126669) (lf 7822176175558769311768) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702591025317) (lf 9371873840927309676616) (lf 134702591025317) (lf 134702591025317)) (node (lf 67626072694811) (lf 137448081276936) (lf 67626072694811) (lf 67626072694811)) (lf 3514795)) (node (node (lf 5838921753) (lf 8043735265026314502172) (lf 5838921753) (lf 5838921753)) (node (lf 16980091061) (lf 725157614727577612) (lf 16980091061) (lf 16980091061)) (node (lf 2105561) (lf 6125057700878335901710) (lf 2105561) (lf 2105561)) (lf 3440961)) (node (node (lf 8191210140627843104910) (lf 7600842277067709333544) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1035945575865450695) (lf 17248321572) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16846348531) (lf 9076689881661633511450) (lf 16846348531) (lf 16846348531)) (lf 3539321)) (node (node (lf 128105521160359) (lf 7822257255745224917044) (lf 128105521160359) (lf 128105521160359)) (node (lf 118211795902611) (lf 17248993398) (lf 118211795902611) (lf 118211795902611)) (node (lf 2056315) (lf 9224416963235979001894) (lf 2056315) (lf 2056315)) (lf 5829855753602429288464))))) (node (node (node (node (node (lf 1106053) (lf 6715317483540607893520) (lf 1106053) (lf 1106053)) (node (lf 128105521160357) (lf 7896161325630509187124) (lf 128105521160357) (lf 128105521160357)) (node (lf 133605361344659) (lf 1126034058066739316) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727732002875) (lf 9224480013630762303526) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 112711552966797) (lf 6715425574329711493144) (lf 112711552966797) (lf 112711552966797)) (node (lf 134153036538020) (lf 9150666034429723279432) (lf 134153036538020) (lf 134153036538020)) (node (lf 14832853147) (lf 7305550241306580729868) (lf 14832853147) (lf 14832853147)) (lf 3293449)) (node (node (lf 152837888065566) (lf 9150566931048665137180) (lf 152837888065566) (lf 152837888065566)) (node (lf 4228341815) (lf 88520081833996) (lf 4228341815) (lf 4228341815)) (node (lf 23757406274) (lf 90169483231246) (lf 23757406274) (lf 23757406274)) (lf 3178821)) (node (node (lf 270361) (lf 7379517376979811090472) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 91264028819489) (lf 1646665) (lf 1646665)) (node (lf 68727597867093) (lf 9076843004048964386842) (lf 68727597867093) (lf 68727597867093)) (lf 3342715))) (node (node (node (lf 40133852274697) (lf 8855220860888101011472) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686309) (lf 9371846809433940754486) (lf 11879686309) (lf 11879686309)) (node (lf 1098999269854716114) (lf 78074452492296) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 14020102025499227619420) (lf 16375513156) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 43433863667727) (lf 8855401009271242670104) (lf 43433863667727) (lf 43433863667727)) (node (lf 135252279746726) (lf 9298276019115222040654) (lf 135252279746726) (lf 135252279746726)) (node (lf 6241755165) (lf 738667309266403340) (lf 6241755165) (lf 6241755165)) (lf 3326229)) (node (node (lf 32437673615371) (lf 8043564129339985739806) (lf 32437673615371) (lf 32437673615371)) (node (lf 17114325151) (lf 747686058359308302) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 1107963581578117134) (lf 1908841) (lf 1908841)) (lf 3277139)) (node (node (lf 125906229469349) (lf 9150512894450206359592) (lf 125906229469349) (lf 125906229469349)) (node (lf 972891882211819656) (lf 1157562554328760358) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 9298276040563618513076) (lf 891802890871013412) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 981868287690825752))) (node (node (node (lf 110511187435657) (lf 7896134284241535614992) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719377) (lf 9298239977124063477814) (lf 3288719377) (lf 3288719377)) (node (lf 135804653068499) (lf 7748371176069194350600) (lf 135804653068499) (lf 135804653068499)) (node (lf 1153061709118619838) (lf 9224471024023693590598) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 927837191354310790) (lf 7822176177757792567324) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16711622837) (lf 9372081016405773746266) (lf 16711622837) (lf 16711622837)) (node (lf 6375989279) (lf 1098955282677530636) (lf 6375989279) (lf 6375989279)) (lf 3178789)) (node (node (lf 837756402579759250) (lf 7379535385880762466334) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1450145) (lf 1125988427059118094) (lf 1450145) (lf 1450145)) (node (lf 132506789159081) (lf 135249460641806) (lf 132506789159081) (lf 132506789159081)) (lf 3309923)) (node (node (lf 100617059377319) (lf 9298276000423524368428) (lf 100617059377319) (lf 100617059377319)) (node (lf 14966972615) (lf 1044943976006484038) (lf 14966972615) (lf 14966972615)) (node (lf 136905775308983) (lf 9076743930354720194596) (lf 136905775308983) (lf 136905775308983)) (lf 900812289283219496))) (node (node (node (lf 42333143932939) (lf 6715326495137909162008) (lf 42333143932939) (lf 42333143932939)) (node (lf 20535754804) (lf 8855419042361449857082) (lf 20535754804) (lf 20535754804)) (node (lf 14564384969) (lf 108860778528776) (lf 14564384969) (lf 14564384969)) (node (lf 3219847) (lf 9224480056511715786868) (lf 3219847) (lf 3219847))) (node (node (lf 14094123155) (lf 7822257242551085383708) (lf 14094123155) (lf 14094123155)) (node (lf 8389107771) (lf 891801246032773128) (lf 8389107771) (lf 8389107771)) (node (lf 106390194915959185433296928) (lf 135249326424076) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3162419)) (node (node (lf 2080595983) (lf 8043735266125826129950) (lf 2080595983) (lf 2080595983)) (node (lf 1468220762355195970) (lf 1107970179386490906) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 8523702319) (lf 91269800181786) (lf 8523702319) (lf 8523702319)) (lf 3211639)) (node (node (lf 57727112224777) (lf 9371873826633658515502) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432137) (lf 1108000967859552338) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955258445145505848) (lf 7748524314949199642662) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1135007169977540662)))) (node (node (node (node (lf 9463472261) (lf 9371648630159615164432) (lf 9463472261) (lf 9463472261)) (node (lf 8560081976655523119240) (lf 9298113875234985246772) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1089990970819895442) (lf 6051162634893771505672) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 69827243499579) (lf 1098987168514752580) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 918828892453732493) (lf 7379517368183718068248) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 516151) (lf 9372081006510169096264) (lf 516151) (lf 516151)) (node (lf 14967070875) (lf 9002650696090946486284) (lf 14967070875) (lf 14967070875)) (lf 3211535)) (node (node (lf 101165808427144) (lf 9372062967922403770396) (lf 101165808427144) (lf 101165808427144)) (node (lf 4228309023) (lf 1157540562351046668) (lf 4228309023) (lf 4228309023)) (node (lf 16242229476) (lf 747675608032788494) (lf 16242229476) (lf 16242229476)) (lf 3342661)) (node (node (lf 1319065) (lf 9371765736944066543656) (lf 1319065) (lf 1319065)) (node (lf 40136939708425) (lf 1157533967026012198) (lf 40136939708425) (lf 40136939708425)) (node (lf 1675405039931916340) (lf 137449289236506) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3539325))) (node (node (node (lf 1188989885655154697) (lf 7527091316375616405520) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 12684992653) (lf 9150512902146787754038) (lf 12684992653) (lf 12684992653)) (node (lf 1761367) (lf 6051225685288554807304) (lf 1761367) (lf 1761367)) (node (lf 14020102025498824769596) (lf 1126034055449444420) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 9961593105864873598986) (lf 6641539521041959993372) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825655833) (lf 9298239993616737894484) (lf 3825655833) (lf 3825655833)) (node (lf 16980353243) (lf 90169349013516) (lf 16980353243) (lf 16980353243)) (lf 3326231)) (node (node (lf 10404224882845128286218) (lf 7379508364282998194206) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564861) (lf 891801246435426318) (lf 1564861) (lf 1564861)) (node (lf 66527500509225) (lf 9002902898769591320590) (lf 66527500509225) (lf 66527500509225)) (lf 3318163)) (node (node (lf 125905692565637) (lf 8855401018067335692328) (lf 125905692565637) (lf 125905692565637)) (node (lf 1687756) (lf 141301337702468) (lf 1687756) (lf 1687756)) (node (lf 9298276040562678857908) (lf 1098968476817063972) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 819740898585133084))) (node (node (node (lf 7379382255801213173892) (lf 9372062961325334003728) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7583703081) (lf 9372080996614564446262) (lf 7583703081) (lf 7583703081)) (node (lf 1108007568621101266) (lf 7748380183268449107976) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2105473) (lf 9076843034835289964626) (lf 2105473) (lf 2105473))) (node (node (lf 26939175837705) (lf 9371720694350722990108) (lf 26939175837705) (lf 26939175837705)) (node (lf 1531963) (lf 9372081032898448162936) (lf 1531963) (lf 1531963)) (node (lf 17114587355) (lf 8560181039900245147660) (lf 17114587355) (lf 17114587355)) (lf 3326245)) (node (node (lf 981886983952621714) (lf 7896044219945569435678) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 565315) (lf 1157516374034399258) (lf 565315) (lf 565315)) (node (lf 8855486620552901755048) (lf 9224480000436622770190) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3211631)) (node (node (lf 100617059360903) (lf 7896026214343152943150) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436465225) (lf 1098987171535028294) (lf 5436465225) (lf 5436465225)) (node (lf 140204310323383) (lf 134151425392676) (lf 140204310323383) (lf 140204310323383)) (lf 1144006672785104936))) (node (node (node (lf 42334217805837) (lf 7822131139562495524888) (lf 42334217805837) (lf 42334217805837)) (node (lf 466997) (lf 9150666026733141884986) (lf 466997) (lf 466997)) (node (lf 16711885013) (lf 115457848393736) (lf 16711885013) (lf 16711885013)) (lf 3293443)) (node (node (lf 5704687645) (lf 9150422815860589019164) (lf 5704687645) (lf 5704687645)) (node (lf 8389107741) (lf 1157552656710696968) (lf 8389107741) (lf 8389107741)) (node (lf 2105567) (lf 6125012664882062114830) (lf 2105567) (lf 2105567)) (lf 3326259)) (node (node (lf 52231030431771) (lf 8855419026968287068190) (lf 52231030431771) (lf 52231030431771)) (node (lf 113812943986823) (lf 747687708901818404) (lf 113812943986823) (lf 113812943986823)) (node (lf 13577380161131920359472) (lf 1044919782925172762) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3342711)) (node (node (lf 97318121824421) (lf 9150666020136072118318) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027399313) (lf 15570575464) (lf 14027399313) (lf 14027399313)) (node (lf 136905775554745) (lf 9224263840848648126502) (lf 136905775554745) (lf 136905775554745)) (lf 1144024264971190339)))) (node (node (node (node (lf 9597689991) (lf 7895918111459421437968) (lf 9597689991) (lf 9597689991)) (node (lf 12550791341) (lf 7896044233139708969014) (lf 12550791341) (lf 12550791341)) (node (lf 5704933445) (lf 76974940848136) (lf 5704933445) (lf 5704933445)) (node (lf 139105067032763) (lf 14093533252) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 17043571204107) (lf 7379535382582227583000) (lf 17043571204107) (lf 17043571204107)) (node (lf 974903) (lf 9372062994310682837068) (lf 974903) (lf 974903)) (node (lf 16846119067) (lf 6125012663782550487052) (lf 16846119067) (lf 16846119067)) (lf 3408145)) (node (node (lf 972878685320454280) (lf 6862945487022662680606) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325103) (lf 17248124940) (lf 12819325103) (lf 12819325103)) (node (lf 134155989721252) (lf 9002758783581515202574) (lf 134155989721252) (lf 134155989721252)) (lf 3293511)) (node (node (lf 1315079681447624741) (lf 8855274917277769089064) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 99135754491495030974873608) (lf 1157552658723962918) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 139104933028021) (lf 747687702660694052) (lf 139104933028021) (lf 139104933028021)) (lf 3539327))) (node (node (node (lf 110510650499207) (lf 8043618164838932889616) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879702695) (lf 9150539923744552026166) (lf 11879702695) (lf 11879702695)) (node (lf 5839151175) (lf 8559982879317617229832) (lf 5839151175) (lf 5839151175)) (node (lf 1153060609204125884) (lf 9002956972751445442630) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 96217938927759) (lf 7822131141761518780444) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639529) (lf 9298140915524447191126) (lf 8120639529) (lf 8120639529)) (node (lf 14832803997) (lf 8560036924712169029644) (lf 14832803997) (lf 14832803997)) (lf 3375389)) (node (node (lf 87421711769747) (lf 8855247890182446678046) (lf 87421711769747) (lf 87421711769747)) (node (lf 2105535) (lf 1044923633766301710) (lf 2105535) (lf 2105535)) (node (lf 136904835915945) (lf 115458251046926) (lf 136904835915945) (lf 136904835915945)) (lf 3473761)) (node (node (lf 1026919682362613892) (lf 9372026945722454507560) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1495245659191222284) (lf 2105412) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 66528440148023) (lf 8560181053094384680996) (lf 66528440148023) (lf 66528440148023)) (lf 837756396606275614))) (node (node (node (lf 7379454317793767399556) (lf 6641530511643681980440) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879702673) (lf 7896134307331279798330) (lf 11879702673) (lf 11879702673)) (node (lf 8120901719) (lf 9224119709167897591816) (lf 8120901719) (lf 8120901719)) (node (lf 1056881) (lf 9224471030620763357266) (lf 1056881) (lf 1056881))) (node (node (lf 82209907429036952849055752) (lf 7822230220953321111580) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685107355) (lf 1157502079175065608) (lf 12685107355) (lf 12685107355)) (node (lf 14967038111) (lf 9224263826554996965388) (lf 14967038111) (lf 14967038111)) (lf 3260711)) (node (node (lf 6241361947) (lf 9297996769550045495326) (lf 6241361947) (lf 6241361947)) (node (lf 11953868503918762827842) (lf 945844442769276954) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1007723) (lf 7748371185964799000602) (lf 1007723) (lf 1007723)) (lf 3408241)) (node (node (lf 1035923583082487942) (lf 9371783754641110941742) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7583965261) (lf 1126008769299300422) (lf 7583965261) (lf 7583965261)) (node (lf 9372063017957968363702) (lf 9224480012531250675748) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 963865983540813870))) (node (node (node (lf 9887797121271134789642) (lf 6641584554839210524696) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 7852171301) (lf 8855365006862502707272) (lf 7852171301) (lf 7852171301)) (node (lf 16711884953) (lf 9224416946743304585224) (lf 16711884953) (lf 16711884953)) (lf 3416479)) (node (node (lf 151738242203676) (lf 7896107269240841109532) (lf 151738242203676) (lf 151738242203676)) (node (lf 16980091067) (lf 1157559253780561928) (lf 16980091067) (lf 16980091067)) (node (lf 2105565) (lf 9002704740385986658318) (lf 2105565) (lf 2105565)) (lf 3350935)) (node (node (lf 855771900802187406) (lf 9372026940224896368670) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 118211393151111) (lf 1044925284308811812) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577896691) (lf 1125984577425801242) (lf 16577896691) (lf 16577896691)) (lf 3449251)) (node (node (lf 97318121824393) (lf 9372080992216517935150) (lf 97318121824393) (lf 97318121824393)) (node (lf 1522266157712302146) (lf 1157562558757945448) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9445854497302812229816) (lf 9076743931454231822374) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1117024657037197379)))) (node (node (node (node (lf 13355835527) (lf 7822176171160722800656) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 9371783759039157452854) (lf 1417261) (lf 1417261)) (node (lf 134704738771155) (lf 639585918440816648) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144052860663316666) (lf 15570108484) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 43432789811215) (lf 8043681219631762702360) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802505322663) (lf 9298122896727891165262) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241869853) (lf 8559982881516640485388) (lf 6241869853) (lf 6241869853)) (lf 3178773)) (node (node (lf 50029859676187) (lf 8043537107742221467678) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292319) (lf 1157562552583929868) (lf 12819292319) (lf 12819292319)) (node (lf 16577781959) (lf 945833992576860174) (lf 16577781959) (lf 16577781959)) (lf 3539277)) (node (node (lf 99517413531813) (lf 9371846801737359360040) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147913) (lf 1157559255793827878) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104664461493) (lf 91270471270436) (lf 139104664461493) (lf 139104664461493)) (lf 756688304778575896))) (node (node (node (lf 92919001325701) (lf 8043681215233716191248) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819226767) (lf 9371909859828724056118) (lf 12819226767) (lf 12819226767)) (node (lf 119311441748167) (lf 9224065665972369047560) (lf 119311441748167) (lf 119311441748167)) (node (lf 115457138711704186634616894) (lf 134153707094086) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 783713206245908614) (lf 9150296715071022415900) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416639129) (lf 9298276023513268551766) (lf 12416639129) (lf 12416639129)) (node (lf 6376087639) (lf 9224119711366920847372) (lf 6376087639) (lf 6376087639)) (lf 3522845)) (node (node (lf 102815008776339) (lf 7896026205547059920926) (lf 102815008776339) (lf 102815008776339)) (node (lf 2105533) (lf 1098966829294845966) (lf 2105533) (lf 2105533)) (node (lf 136904835899561) (lf 9003056021156922195982) (lf 136904835899561) (lf 136904835899561)) (lf 3162467)) (node (node (lf 1324087980348211239) (lf 9371765739143089799212) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1695823) (lf 141303753916484) (lf 1695823) (lf 1695823)) (node (lf 1684412239320891446) (lf 9224263839749136498724) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 1080950779504255006))) (node (node (node (lf 1155085) (lf 7895909108658213191704) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 9298113878533520130106) (lf 16174686381) (lf 16174686381)) (node (lf 8120901705) (lf 1098953083654275080) (lf 8120901705) (lf 8120901705)) (node (lf 2105585) (lf 9224480049914646020200) (lf 2105585) (lf 2105585))) (node (node (lf 7674638256168252850316) (lf 7896026204447548293148) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16845856923) (lf 738678858701897736) (lf 16845856923) (lf 16845856923)) (node (lf 778329) (lf 9076743917160580661260) (lf 778329) (lf 778329)) (lf 3424553)) (node (node (lf 990895282853224602) (lf 8043681222930297585694) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1630279) (lf 10805788698) (lf 1630279) (lf 1630279)) (node (lf 8523751503) (lf 9076536759274302636058) (lf 8523751503) (lf 8523751503)) (lf 3178869)) (node (node (lf 26940786663461) (lf 7896134300734210031662) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448525) (lf 14094180434) (lf 14027448525) (lf 14027448525)) (node (lf 9372058511608756486326) (lf 11140628518) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 927841584031490102))) (node (node (node (lf 112711552868493) (lf 7895963151853741735960) (lf 112711552868493) (lf 112711552868493)) (node (lf 103366442524836) (lf 8855392028460266979400) (lf 103366442524836) (lf 103366442524836)) (node (lf 14832853203) (lf 9224479997138087886856) (lf 14832853203) (lf 14832853203)) (lf 3547567)) (node (node (lf 5838921759) (lf 8855392004271011168284) (lf 5838921759) (lf 5838921759)) (node (lf 12684992669) (lf 725164211797442572) (lf 12684992669) (lf 12684992669)) (node (lf 1777825) (lf 738668408778031118) (lf 1777825) (lf 1777825)) (lf 3473729)) (node (node (lf 999903581619609742) (lf 7822203205952626606120) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 963883583378350214) (lf 1098968479837356068) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16577880275) (lf 8560235090792355086362) (lf 16577880275) (lf 16577880275)) (lf 3187075)) (node (node (lf 128104447402121) (lf 8043618184630142189620) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410819158163) (lf 16778535034) (lf 120410819158163) (lf 120410819158163)) (node (lf 69827377979499) (lf 134151559610406) (lf 69827377979499) (lf 69827377979499)) (lf 6641512492847125954576))))) (node (node (node (node (node (lf 1204357) (lf 6862891436130552741904) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 8043735278220454035508) (lf 128104447385737) (lf 128104447385737)) (node (lf 1089990970954121427) (lf 1157562559563251828) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 68727731871803) (lf 945864778902454340) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 774704907479523460) (lf 7379508360984463310872) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1098981675520925860) (lf 9298239987019668127816) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14967070931) (lf 7748272099076415275020) (lf 14967070931) (lf 14967070931)) (lf 3326217)) (node (node (lf 1253401) (lf 9298140883638609985564) (lf 1253401) (lf 1253401)) (node (lf 4228341807) (lf 141296639967244) (lf 4228341807) (lf 4228341807)) (node (lf 1892581) (lf 9002749776382260445198) (lf 1892581) (lf 1892581)) (lf 3195205)) (node (node (lf 270353) (lf 7896026211044618059816) (lf 270353) (lf 270353)) (node (lf 44535120453701) (lf 91270270189606) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727597867061) (lf 9224416956638909235226) (lf 68727597867061) (lf 68727597867061)) (lf 3391869))) (node (node (node (lf 40134926016521) (lf 7379508356586416799760) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686285) (lf 9371864823832450269238) (lf 11879686285) (lf 11879686285)) (node (lf 134154915848402) (lf 9002650693891923230728) (lf 134154915848402) (lf 134154915848402)) (node (lf 14020102025499227619388) (lf 16509747268) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 9961448981879765196810) (lf 9371909843336049639448) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1107989974287311014) (lf 9372062995410194464846) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8389369885) (lf 7305649320498383061004) (lf 8389369885) (lf 8389369885)) (lf 3211543)) (node (node (lf 50029859659787) (lf 8855220868584682405918) (lf 50029859659787) (lf 50029859659787)) (node (lf 516153) (lf 1157516373229092878) (lf 516153) (lf 516153)) (node (lf 66528037642313) (lf 1125977980356034574) (lf 66528037642313) (lf 66528037642313)) (lf 3293523)) (node (node (lf 125905424130181) (lf 9298086847040151207976) (lf 125905424130181) (lf 125905424130181)) (node (lf 8560262142083443769480) (lf 108862456250436) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9298276040563618382004) (lf 945846087204765732) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 1134990677303123992))) (node (node (node (lf 110512261177481) (lf 9371900831738748370960) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288702993) (lf 9372026953419035902006) (lf 3288702993) (lf 3288702993)) (node (lf 135804116164807) (lf 90169080578056) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445881521099733975230) (lf 9224480031222948347974) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1187857) (lf 9371702679952213475356) (lf 1187857) (lf 1187857)) (node (lf 12416524441) (lf 9298276037806919712880) (lf 12416524441) (lf 12416524441)) (node (lf 8523603999) (lf 1107962482066489356) (lf 8523603999) (lf 8523603999)) (lf 3195173)) (node (node (lf 981871590655615122) (lf 7527109338470707314718) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2105521) (lf 1157562552718147598) (lf 2105521) (lf 2105521)) (node (lf 136904835670185) (lf 137448483930126) (lf 136904835670185) (lf 136904835670185)) (lf 3342691)) (node (node (lf 96218610196615) (lf 9372080991117006307372) (lf 96218610196615) (lf 96218610196615)) (node (lf 13893165199) (lf 1157552660871446598) (lf 13893165199) (lf 13893165199)) (node (lf 140204310421719) (lf 9224317882944665042980) (lf 140204310421719) (lf 140204310421719)) (lf 963862685005930536))) (node (node (node (lf 24740957921293) (lf 6862900447727854010392) (lf 24740957921293) (lf 24740957921293)) (node (lf 20535787572) (lf 9150566947541339553850) (lf 20535787572) (lf 20535787572)) (node (lf 16711885015) (lf 9002902895471056437256) (lf 16711885015) (lf 16711885015)) (lf 3227907)) (node (node (lf 3557007385) (lf 7896044218846057807900) (lf 3557007385) (lf 3557007385)) (node (lf 4094074909) (lf 1157533965012746248) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 137448349712396) (lf 1827037) (lf 1827037)) (lf 3195187)) (node (node (lf 4228112411) (lf 8043744273325080887326) (lf 4228112411) (lf 4228112411)) (node (lf 1468220762757849154) (lf 1157560354500165658) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 7181295663) (lf 9076545766473557393434) (lf 7181295663) (lf 7181295663)) (lf 3252619)) (node (node (lf 57727649128457) (lf 8855401021365870575662) (lf 57727649128457) (lf 57727649128457)) (node (lf 16174948557) (lf 1157560358258262098) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955257345633878072) (lf 108862791794726) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1144014369366499382)))) (node (node (node (node (lf 11074084997) (lf 6715326490739862650896) (lf 11074084997) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 9371900851529957670964) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1089990970954113170) (lf 6124949611188743929864) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 67627146502203) (lf 1107994367903711300) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 918828892453707908) (lf 7822239225953552613400) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7986470967) (lf 9371900864724097204300) (lf 7986470967) (lf 7986470967)) (node (lf 16846119123) (lf 9076437672385918910476) (lf 16846119123) (lf 16846119123)) (lf 3244303)) (node (node (lf 118757994471560) (lf 9372080982320913285148) (lf 118757994471560) (lf 118757994471560)) (node (lf 4228243487) (lf 1044923633632083980) (lf 4228243487) (lf 4228243487)) (node (lf 16443580645) (lf 7748380186566983991310) (lf 16443580645) (lf 16443580645)) (lf 3162439)) (node (node (lf 1319057) (lf 7379535391378320605224) (lf 1319057) (lf 1319057)) (node (lf 48933166964745) (lf 945847192018108454) (lf 48933166964745) (lf 48933166964745)) (node (lf 1675407238955171892) (lf 9076897047244492931098) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3359103))) (node (node (node (lf 1188989886728896521) (lf 7600878292670588829712) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 846773498580074636) (lf 9298086854736732602422) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5973401671) (lf 693629113969360904) (lf 5973401671) (lf 5973401671)) (node (lf 139105067245789) (lf 1126035154961088580) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 87420906365063) (lf 6715326497336932417564) (lf 87420906365063) (lf 87420906365063)) (node (lf 3825639465) (lf 9372026969911710318676) (lf 3825639465) (lf 3825639465)) (node (lf 14832853149) (lf 9076536751577721241612) (lf 14832853149) (lf 14832853149)) (lf 3195163)) (node (node (lf 10404368998033204142090) (lf 7822230222052832739358) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1564857) (lf 1157533965415399438) (lf 1564857) (lf 1564857)) (node (lf 1621357445551554600) (lf 9076689875064563744782) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3375457)) (node (node (lf 810742502202318980) (lf 9150548923247225389096) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1786060) (lf 127554154201156) (lf 1786060) (lf 1786060)) (node (lf 2023543) (lf 1107975676206022692) (lf 2023543) (lf 2023543)) (lf 756691603313459230))) (node (node (node (lf 7379454313395251101828) (lf 9372080975723843518480) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7583703057) (lf 8043681238323460374586) (lf 7583703057) (lf 7583703057)) (node (lf 1108004270019068102) (lf 8560036922513145774088) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1056895) (lf 134154512400466) (lf 1056895) (lf 1056895))) (node (node (lf 82208726765350394861289480) (lf 7379481341585722294300) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094124059) (lf 88519813898248) (lf 4094124059) (lf 4094124059)) (node (lf 14967070879) (lf 108861046964236) (lf 14967070879) (lf 14967070879)) (lf 3162407)) (node (node (lf 1286173) (lf 8043618172535514284062) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 88521021358106) (lf 581699) (lf 581699)) (node (lf 9150634525732254580904) (lf 6125057707475405668378) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244399)) (node (node (lf 127005875364007) (lf 9150404811357684154414) (lf 127005875364007) (lf 127005875364007)) (node (lf 7583965263) (lf 1157559257941311558) (lf 7583965263) (lf 7583965263)) (node (lf 140204310192311) (lf 135250937036836) (lf 140204310192311) (lf 140204310192311)) (lf 1144008871808360492))) (node (node (node (lf 9887652997286160605194) (lf 7895918115857467949080) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 4094074917) (lf 9372026955618059157562) (lf 4094074917) (lf 4094074917)) (node (lf 14564368537) (lf 9002956938666584981512) (lf 14564368537) (lf 14564368537)) (lf 3318163)) (node (node (lf 151736094523416) (lf 9297996768450533867548) (lf 151736094523416) (lf 151736094523416)) (node (lf 12685107381) (lf 10805641224) (lf 12685107381) (lf 12685107381)) (node (lf 1826977) (lf 693632412504244238) (lf 1826977) (lf 1826977)) (lf 3359035)) (node (node (lf 6375596047) (lf 9150566932148176764958) (lf 6375596047) (lf 6375596047)) (node (lf 127008023060679) (lf 90170758561828) (lf 127008023060679) (lf 127008023060679)) (node (lf 140753663492304) (lf 10335322138) (lf 140753663492304) (lf 140753663492304)) (lf 3375481)) (node (node (lf 101716168335525) (lf 9372026949020989390894) (lf 101716168335525) (lf 101716168335525)) (node (lf 1728595) (lf 17248878696) (lf 1728595) (lf 1728595)) (node (lf 136905775456473) (lf 8560235097389424853030) (lf 136905775456473) (lf 136905775456473)) (lf 963883575726948419)))) (node (node (node (node (lf 11208302727) (lf 8043492064049366286352) (lf 11208302727) (lf 11208302727)) (node (lf 1425580) (lf 8043618185729653817398) (lf 1425580) (lf 1425580)) (node (lf 7852433491) (lf 9076428662987640897544) (lf 7852433491) (lf 7852433491)) (node (lf 138005018534075) (lf 1098993765584617540) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 25839664226315) (lf 8043618169236979400728) (lf 25839664226315) (lf 25839664226315)) (node (lf 4228309031) (lf 9372081008709192351820) (lf 4228309031) (lf 4228309031)) (node (lf 9224371956933029675162) (lf 693631312992616460) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440913)) (node (node (lf 1269787) (lf 7379454321087469649950) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 1098966829160628236) (lf 12819325087) (lf 12819325087)) (node (lf 16577798375) (lf 9076545759876487626766) (lf 16577798375) (lf 16577798375)) (lf 3342663)) (node (node (lf 160531650773029) (lf 9150422822457658785832) (lf 160531650773029) (lf 160531650773029)) (node (lf 128107132035271) (lf 11141390374) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905641205973) (lf 7305658340891777351716) (lf 136905641205973) (lf 136905641205973)) (lf 927820693310562320))) (node (node (node (lf 110512261111943) (lf 7527172381168909221904) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879702671) (lf 9371900852629469298742) (lf 11879702671) (lf 11879702671)) (node (lf 7986667603) (lf 84671522357256) (lf 7986667603) (lf 7986667603)) (node (lf 2089087) (lf 127556637229126) (lf 2089087) (lf 2089087))) (node (node (lf 113811198713999) (lf 7895918118056491204636) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639513) (lf 9371927891819419615318) (lf 8120639513) (lf 8120639513)) (node (lf 16980353229) (lf 91268860657676) (lf 16980353229) (lf 16980353229)) (lf 3391773)) (node (node (lf 102814874558611) (lf 7379517371482252951582) (lf 102814874558611) (lf 102814874558611)) (node (lf 1548473) (lf 1157552657113350158) (lf 1548473) (lf 1548473)) (node (lf 128108608430249) (lf 9002956941965119864846) (lf 128108608430249) (lf 128108608430249)) (lf 3490145)) (node (node (lf 1026919682631049348) (lf 9372062974519473537064) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14027432077) (lf 134151224066116) (lf 14027432077) (lf 14027432077)) (node (lf 69826975031351) (lf 108862657576996) (lf 69826975031351) (lf 69826975031351)) (lf 927828389891956766))) (node (node (node (lf 1006739467) (lf 6715317487938654404632) (lf 1006739467) (lf 1006739467)) (node (lf 16174686383) (lf 8043708259921224646714) (lf 16174686383) (lf 16174686383)) (node (lf 5973401625) (lf 945830694041976840) (lf 5973401625) (lf 5973401625)) (node (lf 2105599) (lf 134155988795496) (lf 2105599) (lf 2105599))) (node (node (lf 79724190736521) (lf 8043591149838238384156) (lf 79724190736521) (lf 79724190736521)) (node (lf 16845873339) (lf 725157614459142152) (lf 16845873339) (lf 16845873339)) (node (lf 17114587343) (lf 8560235083095773691916) (lf 17114587343) (lf 17114587343)) (lf 3309863)) (node (node (lf 6241361933) (lf 9371783745845017919518) (lf 6241361933) (lf 6241361933)) (node (lf 1459208065542299714) (lf 1157540563290570778) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 8523751531) (lf 8560027925209495666714) (lf 8523751531) (lf 8523751531)) (lf 3441009)) (node (node (lf 1035927981128999046) (lf 7600959373956556062766) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7583965257) (lf 1157562556476244038) (lf 7583965257) (lf 7583965257)) (node (lf 9372063017957968232630) (lf 891803990382641190) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 1080959575597277230))) (node (node (node (lf 95117487743109) (lf 6715371531134182948888) (lf 95117487743109) (lf 95117487743109)) (node (lf 958517) (lf 9150512912042392404040) (lf 958517) (lf 958517)) (node (lf 9150562459341049888920) (lf 134149546344456) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3449251)) (node (node (lf 3691241497) (lf 9371846795140289593372) (lf 3691241497) (lf 3691241497)) (node (lf 12685058221) (lf 1107974028146950152) (lf 12685058221) (lf 12685058221)) (node (lf 1810593) (lf 9076491716680959082510) (lf 1810593) (lf 1810593)) (lf 3375425)) (node (node (lf 999887088878043278) (lf 9372080983420424912926) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 127007486173319) (lf 1157552658589745188) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846332147) (lf 8560181047596826542106) (lf 16846332147) (lf 16846332147)) (lf 3473785)) (node (node (lf 128104984289447) (lf 7822239241346715402292) (lf 128104984289447) (lf 128104984289447)) (node (lf 1522266157846519874) (lf 17248977012) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9445854497302006923448) (lf 9224317884044176670758) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 1144046255204073539)))) (node (node (node (node (lf 13356032135) (lf 7895963147455695224848) (lf 13356032135) (lf 13356032135)) (node (lf 11068316686594672459788) (lf 7896107283534492270646) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 134705007206611) (lf 7305550239107557474312) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135045111048782010) (lf 1099005860212703300) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 43433863553039) (lf 9371864807339775852568) (lf 43433863553039) (lf 43433863553039)) (node (lf 104465954168998) (lf 9371909873022863589454) (lf 104465954168998) (lf 104465954168998)) (node (lf 6241820749) (lf 84671790792716) (lf 6241820749) (lf 6241820749)) (lf 3195157)) (node (node (lf 32437539397643) (lf 6862972508620426952734) (lf 32437539397643) (lf 32437539397643)) (node (lf 17114325175) (lf 725164211931660302) (lf 17114325175) (lf 17114325175)) (node (lf 16577781927) (lf 1044913185855406094) (lf 16577781927) (lf 16577781927)) (lf 3162451)) (node (node (lf 95119098552453) (lf 9371864816135868874792) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035209) (lf 1107976778603741222) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104664330421) (lf 9002758795676143108132) (lf 139104664330421) (lf 139104664330421)) (lf 810731500307120152))) (node (node (node (lf 110511187370117) (lf 9150485859658302554128) (lf 110511187370117) (lf 110511187370117)) (node (lf 105015105872015) (lf 9298140897932261146678) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804250415315) (lf 6125057697579801018376) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204578889951) (lf 135253218738246) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 927828394321764486) (lf 9297870667660967264284) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16711622839) (lf 9372062999808240975958) (lf 16711622839) (lf 16711622839)) (node (lf 8523604059) (lf 891789696731480076) (lf 8523604059) (lf 8523604059)) (lf 3359007)) (node (node (lf 120407194820755) (lf 8043600158137004769310) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515697) (lf 1157559254183215118) (lf 1515697) (lf 1515697)) (node (lf 128108474212521) (lf 9076842997451894620174) (lf 128108474212521) (lf 128108474212521)) (lf 3195235)) (node (node (lf 161631296618535) (lf 9371864818334892130348) (lf 161631296618535) (lf 161631296618535)) (node (lf 5302181903) (lf 137449758998596) (lf 5302181903) (lf 5302181903)) (node (lf 1684415537855774774) (lf 8560235096289913225252) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 1116979577060089886))) (node (node (node (lf 15944059559947) (lf 8043483061248158040088) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879653521) (lf 8043744288718243676218) (lf 11879653521) (lf 11879653521)) (node (lf 5973286937) (lf 1107960283043233800) (lf 5973286937) (lf 5973286937)) (node (lf 3162371) (lf 135256305746036) (lf 3162371) (lf 3162371))) (node (node (lf 7674638256168252850312) (lf 8043600157037493141532) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1126004373065261210) (lf 747686057956655112) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 761945) (lf 127552744914956) (lf 761945) (lf 761945)) (lf 3457321)) (node (node (lf 8117414157133615939724) (lf 7896134291938117009438) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 47834058006599) (lf 17248239642) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523751471) (lf 9224110711864247484442) (lf 8523751471) (lf 8523751471)) (lf 3277173)) (node (node (lf 22542605918217) (lf 8855364992568851546158) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448521) (lf 17248698450) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 1098969576328691750) (lf 2039929) (lf 2039929)) (lf 954863182198366262))) (node (node (node (lf 95118293049477) (lf 6641602569237720039448) (lf 95118293049477) (lf 95118293049477)) (node (lf 1098981675520925860) (lf 8855401035659521736776) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 138003542139091) (lf 6051171644292049518604) (lf 138003542139091) (lf 138003542139091)) (lf 3178761)) (node (node (lf 152835740385304) (lf 9150539909450900865052) (lf 152835740385304) (lf 152835740385304)) (node (lf 16980091053) (lf 738678858970333196) (lf 16980091053) (lf 16980091053)) (node (lf 2105553) (lf 7305649321597894688782) (lf 2105553) (lf 2105553)) (lf 3506497)) (node (node (lf 1318945) (lf 8855220874082240544808) (lf 1318945) (lf 1318945)) (node (lf 1035941177416278150) (lf 1157559255659610148) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16846315731) (lf 115459056353306) (lf 16846315731) (lf 16846315731)) (lf 3219847)) (node (node (lf 97318121808009) (lf 9297996781644673400884) (lf 97318121808009) (lf 97318121808009)) (node (lf 133605361377491) (lf 17249026170) (lf 133605361377491) (lf 133605361377491)) (node (lf 69827377979483) (lf 135251071254566) (lf 69827377979483) (lf 69827377979483)) (lf 7379382255796850196496))))))
set_option maxRecDepth 524288 in
private def p31647 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x292c32684fb09ea179c2c1842a879f195c32e8a470c9a13fc27a84ed0ada0f541e783db144e28c441983bb01ae0f2a7a0c24d049e263402388329e7f093c1ed80d49e7b093c1ed856c8ee31dc479dc7890f0d3ce627f8349068e01f4070435386a61c34366819a9e6f1b2c385c72d0e153cd60428f269e67067413e4f318082002a771cee30ee13cbe1ab8f2d8a0a1c14795c77d0e793ca627d834906860442793c4f506920cf40b04f25867a0cd42ad82de9d9b15fc7664f2387ee19a600187250ea619a2790c4ff09f600341d44f1f8d9e19fe3be867e9e3b3b040e14ecd8cb2195c30c84930ab51b6636c8ecd06c93c6e1488ec89e33038c0054f1784f2066a78ac65709ae140a520c3e5074928762da85b111c628740918a409e270cd4276817a9e2304dc0054f0f83160572397c4e50c7a1e3c3974573831612bc2b94f0d83160bcc189834a9e1715dc28645738996140a1f5c65d07d615ca583cb05160e0d2a784c4ed09de0d2a783c57b05453c1632e85728df31be41954f038412084c780c51b03b13bfe2ba85d48e770db400545d78bae142c2ed467d8cfa1cea75dc1c5053d1a9e75d86a69dfb19dc3b94efb8f121b8239bc18b097202140af467b8cf61cdc272478f8f221e3a77cc77f0d4d3bde09987238e461ac63b386b09deb13c41d44ef387de0392580c5470bf12bfe5808aff06953bc62bd850c9ddf067417b827e821b06340864175831205d2776c4b70c693bae0c4818d10c1044e0c681129dd3062418b81749dcf02b4369c6d31dcb1d9c34746ef8f221bba771c7890d6d3b863c487548f031c8c3b387809dbf08ac0434edd8a261432538cec1037d265e39f8504932b111c2ec46a98ea61aa2307c4ed06920cd409f81788c1713fc1a4834700fa03722fec6590cae17f4302860b0c1e2b124c7c65d0cb6265c4c78527132918262be8eb68bfb196432b85fd14d6180c53845fd8c1217f453446e98dd20d8a76dc72d0e2919ce36c83f70ce61ca276cc015017d3b5e75086ce9dab199c3584e7b8cba196c73d4ed38ce61b62768c6d91d9f0d9c766c6730e2d3b2e1a88aa48d5f059409980ad0d5e1a363bf868c9d933ad40e14ead85263ab475346e98e2a1cb436b466b8dd219ac749c66900053a2e32e865b0a5614b45214ab186a22ac273dc52b0a5a2ae2558c433154b0d9c1fb866f8e221dfc390455b8cb2195c2ad861d0c3215dc2bd857f0cdd28d61ad86618e0a198432fc65f000519be27a84fb08420cd40dc834305420b345ef8bf717f60d4432d86571d4e0a4c375866f0e4e2ed420983f3146a16c451b46cd8ce61b321fac35107e92a4e743871e80eb016403a4a2b86860cf4140469d800639ec0cd45898efa1a722adc48f08f2196432b855b0a16186c16685890cca2f7a098c05902a204c24f8c5690abe28aa332c50b0a0e196c32c8343067a0d444f883f707ea10b420885a3152609a437386e90cca19ac36887430aca2cfc552851717e207040ed8e8b03c62bd4007828103692a961a881b90cba195c1a183350542300c2198bcf078e3b1c2d88a47146215642824a938cb6195c14482930bae300a4f8c3510a16141c32d86590cae1c8439386650cde1c44375826904ce0a24149826b0b4a300c28e85170bae2f3c5f8842d06ca0e2c5dc49c588663af2425c3510b0e161413387e107e9185e39687268b132f7c1a884790b121bac337872707ea104c5da4589866a0b3423c81b90cba196c32c8657068e099c74e8617156216245638acd0abe15744f88aa5042a090405b83ab138a212c549806b162a3a4c5bd458986a216245564aab95561412558c3510b162ab628283f515571d0c524c7530e49185e2c1865b0cb2195c30b8a49159a162c7598ab09493160c32c865709f613d42c48587084a2aca30bc5830cba196427d84f50aae185c2c48587084a2ab230bc5830cba196c32c8ac70b163acc555455b891e156c2bb857b0c2e29245ef4ec78cba196c32b8a4b148615745164a4994922fda762c55d1451292614881b9066a0d0c1508479149219ac36a821b1d8708c40e14a4986a2196c32c86e90e4a099452483f49d831414368877f0e7d156e24786590cae186c166855a9d7f17545fd4ebd86a20fdc13487e18e4e1cb437545658466070a2adc1b90cb6195c27d84ed06860cd414f85d5052211343f08e9904d21b9c33286d10cba195c0e185650ab6291a3f0c65b0cae0d443f187e70fc216c45f34ebb8efe1b9a75cc2931d33141474c82689d6f196c32b8343066a0a7c2ea4a498b12162c5244eb58da2199437382689d6713ec27a842a9d63054407a4eaf84c63ab60e18eab9cd21b9a754c6650da20702753c29304d13a963a185049d471b94750c77d0d893a4e27a8349067a00441158e929d3f3a7474c85049d3b09d413346898efa1a2274dc2770a0a099c74cc7431d2f1d4c37446678ece199a74ac0d7002a0302749c15d011d3a462db89f29d1f16d45534e8d803a002a745cb7f03c22fc2744c66700053a1e3be87049d0b196c32b84470ba53a0e0e18e739ce61b42740c5050e8a39fe337866d000539f60018e7b8d8a1df432f407582a201d273cc015001539de1b38e758e2239ce33286638cc6000a738c50506ce39be39f8e6d8efe1c423a0c7410a0939ae3b387409cd31dfc36843f186a20fc2733c3690745) (ReplayFast.packedGroup 6 0x17432c8acb0456270c1758247043e035437087890d290dc639d86570cba212479488a906e23d7c54480251ec22b64573865d0cae13fc27683cb077e2a8a7b0c0090cba196c1a3834300361adc1048f550a22145c2a44f5f8cae197479488a906e23d7627d84ff07493d461a38335038e09021b8c65d0cae13b41a48335003a05f44ba837101f22aea39dc6570cba212400480051e5222a40c2805d136a008c1258f5d14623d7c33b869701aa033c1e8809315461cec7a84f5f8496008c32b865b0cba2b2415b84610c9a13fc27d86dd0ee63d7c1d3852503d217940dc85af1ea93d7e00480050cba195c2768349066a1cec00e8aa315b205f404e89749ebb195c32e8f29115213b41a48343066a00547adc0171eb305f44ba8f5781ee0a7c0b84f558cba195c27d84ed06860cd422882a71ea72aec07d817086e3197432b84ff06920d1c1ba801906e22a8c06f8a891092009404e8ad89ea3195c32e84ff068e0d2406f884909f60f641d28a88975313ec1a48343001a0452547caf5071a2ee2525c52b149528de00d800a8b5b28dc2d68ba907222ec2111cb9d06860cd414f8222933b197432b899d0a4e2a3a4cec65d0cae26745444f4f8f221afa7a6c5bf1e971b9c3b2c77f0ec93d261688e989e8f1f841324f4386860cd41518bfb1e830a540b84f278cb6195c28e85d49dc3144c2d24bf186860cd414f4a378b5a0e4c51b4ae389da13ec224865715062a565e58a9197be10cc5fd48e397f60d0c19a88e2951f14b44da4a738a2606d2513c9b90a4e289a4cec5291339292e0138aec948f196432b865b159a197456584ff09f60ea45468527004a2bb21c4c6590cae13b419a834902fa25dc32d8acd0c9a13fc27d83a3166e2ec45e38a8d02de0e2427285e71dfa1cca059c0b1016627d42b08aa8946f0e345e34a318cba196c2a98657159222a44da8a890a5a289e0148aec9403197432d84ff09f60d1c1a18209074a146c2a449bf86860cd415149bd85be086a4cfc343067a09f24c6c35b11f33cdc0cc489f8cba196c28d884383fa152a111c29102e1011632b833d008a2dec1a1827d04e62802022c6570cb62a5432e8a91008a0044111899f0a52210c0d9851117dd210e115804488ab39bc2824223808a01740c886570cb62a5432c8a970cba2a44326845514e60f5c2938223137e06740d08a010b0e18b45f8898d0a9118b632d865909f613d42d285a70af2108a111c24905d6088c2b68ee10dc1115632b862d008e1154421462d8692195c27d834315e20454084889e88ab031c022801108a9011632d8657152a197454884fb09ea0d241a1833d008a149c2948a73133e18b40ce8a0102c223e451381151379289e02489bd81ce227a316c6570cb62a5432e8a91008a149c5398529133e024442184f506920cf44df8b1500ce18b2048c4ff06920d1c02380e0808b195c27a8349067a0114048862d82c223e2022c62d0cae196c54a8659152e13ec27a80450b0a10ac54747578cb2195c1498c0b0db7186c33cc2dd0ab501165f7865d0cb6195c54a899f056a154c0c880448c5b2fbc32b81910cb62a5432e84f506920cf42c1816111f202444cf8553056a011632b8659152e0cf427a834902c223e417684a709f60d0c02288430c5a00843ab462d8cba195c548824d0cb22a5c32681eb0db619d43c3862c808b197432b8a91049a196c54a864d09fe0d241a380e1004201140f5889f0dbe118433c87770bcd024632b89bd14022fbc27f8349068e06740d18207137e03840488842944b144432e865b0a3607cc2a549bd97de144432d8657152a196454b865d06860cd4135858717ee169428585750a962fec0f988e391c62e624c6c343066a146c28b8b9d1806238e1508893852605c2419c73d0a091d5e0118115113d06a61a3833d001606a439ac00d045d02460a7821d00ce024458a45538aa6141c2a845ad95ce2b8c1c58aec8b4f16b428485a68dfb004400546b7868e0d0c105821108b3003c73c417189f613d422c817108551a660c8828682e3195c32e8a470cb6292c0b88a250a4e11741eb864d09f60d241a185830d3226f4124856d0eae19dc3b985e7056e044444946998d32143c32d86590cba05c42a4850b0b4a154c1a1833d1e65116632c8657149a196c5258a370b0a05c434c845917ed1a6632b865d148e05c4512865b1496149c5f744598cba196c32c850f0b46142c2a444558456022a0b8c1710042195c27d8349068604540848892879f15e4286417195e2195c32e8a470cb6292c1e78529131a19645268f410092011c4498833030a0f6c0b88a270946115402e80d50d2a19d438d83b488ab195c58a806908a905c632b865d148e196c52583cf0a52263402388330092224c7a18f4109fe13d40b883ba88ab3c9c47141718cae197452383db0cb6292c23081850cb2293402e80d50d2a1a6433a86790d6e1b8437e873502e2238c04289bd05d608820b8c6590cae293432684ed06920cd425382ed09ca05641958171022e05e44a143cf8cae196c525865d148e1964526864d15e22fbc1ce8f41079e1d5c33b87731e86115451b858508b2179a22ac6570cb6292c5788f4317de0e745da8bcb070a1f9c2088a3108aa0d941ac8f459d0e1c3a7a1c2b5056e2634024889294632bc45f7839d0cae19745238f41079e1d5c33b87730cb6)) (q (ReplayFast.packedGroup 6 0xdc42d08a130cb62b3401b88cd151a149c5bb819301ce26e402188aa919b144c28786590cae196c5668037008e0dc44dc85a10a52284c426c19316ed0a1e10e808e80db196432b834909ea0cf4426828702c2271c54b8b1500da243a463c6590cae196c5668037068e0d0c7908ba9001a2a344558213144d0dc619e83430a26196432d83709183144c32c865b09f613d41a1833d08460dc2454cbb1082a2f6a35dc6bb149920362ba850f0f0f145c28645378a6e143237dc6590cae13ec2768343066a11341518ac101fa05c21b8c27d0b4d01ae19e84f5069205841b8806b050e0d2419e84f502c2011458a8bdf0cae13ec27a8423176a1054480806d138101ae03584ed06920cd40718491028e1cec0be46bb8cb2195c07d8ac08cef1e2c39c86ba8ceb3af45f3462587060df428c83a887ab197432d83d486e30dc45f8867711c50f5628c854a86e321342908f4302bf15d4286406b867a0cd41b882df050e15dc2fd8583115200dc02283d509ea0cf41a4815f0cb6196432b864d0df62c54486890f119a01ac2518625049220343c386750eaa15b42948527118e024447b4849909a1432370c6e1121223c409488c086e321241b8890a8dc31b844ab811d14d5242e27a833d0692057c37d86590cae243c48488f10c0e2ffa454c84d0a1a147429088e2909b0d1c19e8513045d212632c86570aee186a1b8c4f509da125c2bc821904360dc427f83ba90432c440a88b5a86e30d1c19a8371075a144c1e3850d0ee31484120473b878e0ec237dcb5f02a22c52370c123023625ca33bc5751e4d0dc61a3833d045d0c3e035880d00da2082035c06900d62332111cb9505262fca10fc0370cb6195c545884d149626da01bc65d0cae13d41a4833d006e087c0b0890a843f195c32e84fb06920d0c10f86570cba088c1878ac3092213ec27a8422861f11e41d78037050f13fc27a83ba848b0d0c19a829f0a3e0a8a111c65d0cb2195c276834906860cd40bc8975048a2b0c08e8f29115203dc0b8822316d63c1c30c42238cb2195c32e8acb067a0cd42fd86070445091632b865d09f60d241a182870cae197412280e9155d0a1e08888a8848b195c32e833509da0d240bc89750cb22b2c32d8ac90c9a13ec27a8461056e03e455d83f9089a125c2d785fb048a160c210424585da129c31487710bc5087e557811101d222a2057c3f9084500de32b865d015e284412280371e5222a4073890b050e002c071821e850f13d41a4833d02b902be057824506860cf4515827d0a2608ac0d940af86860cf413e8281033a160c05742438cb6195c77f40af8cb2195c32e8acb13860bac1438975015e196c5648f2911520adc23081850c9a0d0c19a8371038a27bc187824306561bec33b87730bc616bc15143718cae197414389751e5222a407b8170848b195c32e8f2911520d1c1a1833d0022003412283710426143c34ac27d0c59091632b865d09f613d41a1833d04890dc60068f290cba196c27f84fb14623c841d285190a1e152a143c343066a0a1c15180af006e195c32e8f2911521964565865b159213fc27d8343067a147c1b8800b0022003413e8a110b0e087c2be8e85074a2a2451885ad1402143c5478bce843f196c32c84fb09ea087c21185a686e3195c32e833509da0d240bc81170b5e196c5648f2911520adc230818500ba1964565864d026a038c485821f094e0bb42c181591dc6178a143c0af0cae197479488a90cb60a1c28f85d50aea15f410fc6570cba13ec27a8343067a0a04212821e850f05c405780370cae196c32e8ac91e5222a432c8acb06860cf41b8800b00220034143827d0b6a284455d858709f613b41a4834706860cd40be84510a42075c0ec821301760dfc29f862d02122bd21b8c6570cba3ca445484fb09da0dc4071844d0d290dc62768349066a05e209ac4f506920cf409a815c850f197432b8343067a004413e8b8304e62842111c2df14dd02be14380370cae197479488a906860cf400580af04460a0432e865b0cb2195c27d84ed06860cd428986e1053e168c0b880fb15760fec2258f270899088e32e865b0cb2195c50882230a261b842d242238cb2195c32e8acb0cb62b242c38222815f195c32e86591596196c564899f1422161c1118f290cae197445480af006e0a1c005899f06e2196c564865909f613d41a4834706860cf419a85a70dc21694283850f0416108c02583fd01c60fec75b80d70c32057416f8abb053e2c8450e8b4286e3196432b865d1596196c5648a110b0e22a427f84fb068e0d0c10489b514620dc437085a50a1e0ea2370c65d0cae13ec2768343066a15d42bc82a7089a3d4a34ac0fb15750dc65ce8b7f03be2bd2143c6570cba3ca4454865b09fe13ec27a834706860cf4008800d041228c479083a50a32152c287824588560a1c10fcaaf01d62842057c6570cba3ca445484ed06920d0c19a80931eb100de32b865d006e3ca4454821f015e25d400d8343066a3d5a10fc6570cba13fc2768349068e0d0c19a8f5b01bd00de32b865d068e0cd4424873b06e2008400a8019002e00dc54483d9043e1494122824113dd091632b865d0cb62b2479488a9056e11840c2805d0c9a091406a86971eaa19dc2d787730bc9087e32b865d10921cec1b8803715120f6400b8021068e0d0c10581910cae197479488a9030a) (ReplayFast.packedGroup 6 0x277c29389d68ee318e47a04759953e157c54c445d88ba1d642d985b113991d6632b865b08ba05c42da89ea8e9b1dfc3a647479da2070a37dc527135d1b6655a8601156d1afe3a385048d77003c00546b5958e26cc2968a868d370a445cc46938cb205c450b85ff14351a3e30686070065199e2ae8825013a249a326c5690ac200da316c65d0cae258c4b0855f124118ae2828e6f06c516464eb8a7b0abe29d202ac165015a000c333868e80a7015400280528adb16442cd850c849b1954126852b0ad9168612d80dc899b1334325445d939e3a444f44329829a103c26a817c81a305cc35f87910d261ad4068832902b10fe61f284ab0a050f561f680dc8713196416285950be905860c58160856b0bb431542438af61e1a0d4c2bd022905be23284d107be140a0abc33f065e1dc209ac0031daa04b208ac4690221034e36c81c0816708ec10d403f8a3a00fa036c57d0711019e15a81ea807f15f4742403380662fdc5da80330cb2195c27d84f5083200fa020cbf704f22dea01fc42b156500f63ad80358e721a6a019c6590cae196c56680370c9a160c0208525007a3ca44558185056e11842f387730eea1a5c01f805d00ce00cc427824f07b603540128023151a26e401a8aa91ea201b201ac4ff09da0db41e540338cba196c1a484ff068e037c01a80330aa5019e01f805d0cb2195c32d8acd0b0600f479488ab056e0104292864d08c2179c3b987750d2e061401b8093008602cc4274043849e0f6c068403f8cb2195c32d8acd0b0600f479488ab056e0104292864d08c2179c3b987750d2e061401b834909f613d419e8161121e00fc427824f07b6010c0338093003a03440698069004a2a5c5208a8c80cf195c32c8f2911560424033406d8ac227d2033c6570cb200f401f884f008600dc1ed833d09ea0d240b0890f0cb62b342c18f2911560adc02085250c9a11842f387730eea1ccc0c284ed066a2b6456a815709ca05f40b78976808700dc127864d0cb2195c32d8acd0b0600f479488ab056e010429284610bce1dcc3ba83db0d2e06141a484ff09da0d1c19a80210032005c00a80d302fa0f2c1208977155202944fa403f869213fc1a380e1002a037201ec0410a4a010c2c186590cae196c566865d0c9a0d2427d84f509da0d0c19e8335022a227c01e806d073a00fc0b0890f1e5222ac15b84610bce1dcc3ba869700ce02442a5851708a20a9c35d40678306008401b86590cae0d1c19e884f0096093c1ed8207026900fe32c8657069213ec1a185a100ba045401080410a4a160c32c86570cb62b3401b864d030a0adc23085e70ee61dd434b803f1e7e213a01fc6590cae196c08a804100da0e74021865d069213ec276833501ae011c0be854b12ee145c07c8451158100f608a80210082149402185830cb2195c32d8acd006e1974326834909ea0cf4003800d0c5a05844878183007e2a342a983d708ba00f401c88ab109e0adc12785e70ee61dd434b80d500ce06a44e3403f8cb2195c19e84f5069200340b0890f0306003c01080410a4a160c32d8acd006e19341a3803f007622ac42782b708c2093c1ed85e70ee61dd434b813581aa019c11789c6822b010402183f907aa146408a80430c5a010427d84ed06860cf419a827d03e60a7c12183cf0899045602083f90a32195c32c8349068613ec08a88ab0cb604d21fccf5d00d90e2632d86570a2e174a09ac1350aea174a09ac6590cae0d0c19a88cc80db196c02080430cba152428b851b11c5010632c86570cb62b3401b834909f60d0c0208115115601b427d804109fe0ea2020c389067a13d41a4804102c2057402186590cae196c27d800d0016038c09a89770df615d421185a287130d2432c865709da0d0c19a8f2911560e2400b801502fa25dc07b829f14990dc621a8bda80830dc432c86570cb62b340208f29115600244878037069213b419a8019002a05f44bb86df151a149c59b80e901f205944268ab315822d6c1fc81468dbf13fc27d83a286e3195c32c837100810e2632b865906e33ca445586590cae0d2427f84fb068e0ea45238a8d109e16b400e80de8083195c32c865b159a00dc1a484ff09f60d0c0208115075222ac036ca8d0a4e0dc2020c6570cb201b4509865b159a00dc27f84fb0712149c2948a8d13720e8c020804700d60d0c19e8f33010d0e2632c86571152243c1a484ed066a21340748ab30712003400580e307fa05e45ad8ac5023a25da1c4c6df0cb2195c32d8acd11520adc48781830b0621345d8806d142613fc27d8343067a01ac4108b1107462f1c0718157151a0e1c1c486b703e209f236fc6590cae196c566858311520adc230864d0bce1ddc3ac86df004201b4509803706860cf44dc824d03d6064413e48c1801a002a454c6590cae0d2427d83430b41213632c865709f613d421188a91565168608888aa86e30424576406d808609ac31640438cb2195c460806d06e216845098043138e2134463890e919b0a8c35d48c78cb2195c79480e7115521361a484f5067a02140ae819389220eba021c6570cb20dc42d08a130a26143c03688c71182196c566834909fe13ec27a834706860cf4426804302ba038c0058019002e0e8c1058192909b196432b865b159a13fc27d83470686084c1d4819393722674426404380da144c28788c7043a021c32c8657121e))) (q (q (ReplayFast.packedGroup 6 0x13ec27686650a3e112427f809101260f2c10b8759075a0ec43058141014b25e404fc09f014a205238acf251731199638a866492af196c4ab496381260cd41a3824109da13fc1e5865d0cb62e544c0859110422134449c55f1125213632e865b109919960488093066a0d1c12084ed09fe0f2c1a182a109f6112432d86590cae086c16689630cda270c48786fb077e08cc22e89e513c2278c3328be692c702440498335068e090410d82dd12c63c944c049c381260cd41a3824109da13fc1e584fb089219b41df8758934f125430c49918d6a196c32c89a70c0226442948a588df72f5c37d8c0a921f243c5d049638a16196432b861905ba11e47928b8d12c62e824c0c3bf171925e632e865713ba25864f3855d13d5255e4ab89611302149c4bc490f971a10cc5c845ad8cb616b4487496395622e42393c52917dd1bee2198bea8b5b196c4b18e7b0df5024628586590cae270c30c848f1386195c28586590c3616b4048851f16861484597834f0c3211e416685070cb62ccc21983f70e4e1cb4375826704d6169413b8b3e8b5b270c32b850b0cb2186424780910a3e0d0c19a82a30b59271e1a783628b5b024428f8bfb012208ec00d81d10a42147c27684fb0892146c32e865b09fe11744e381f1074e16b4571855f12e616c454249c78122195c28586591386186c16e84ed0a360d241a38343066a084c0bc80910476085c00d8347067a02f406b822e93870cd4048851f06860a8c0488b3b0476085c4e1801b0016146c19e83470686074439ac19f0e6a084a4e1c00901220d1c19e83350476085c10d82df028604f412280bd03a20ebc03e8f3903e208ba487c963150214a44cd460f81060eea2e8c19b0a0a3cac36240918a16196432b89c30ba21474048860f121d267e19a834305421a6c4cf884f1219183e28c86b70a3a0cd41a182a10cba19641e3860f138e302c5d0869b13161804522855d145d271e28e833506860a8428c865d0c722e945fa8293109e3b1c1b785b11d8a28e2307c51d11c50d4e31c817110420a4c5ca40918ba2147428585070cb619641a1833d066a001c00482a1121e1cec30783c7075a02fc1d989c701c610041fe82df0d360df42d1821902e20e14140821d00fa02440da8ec706a616c4762897286a72ef46018b83069a0d4a4e3c3ad09fe13d427684970286086403e83ba86a7106413b83528d271a4c347865902e21a4c3008a3e8ba3142c32c86570ba2270e30d89b985ba156c5cc49a7934e14ac53c49b78abe15743a349b580ee08ba3a3c34f0e8d164632e86570b211ba61a786e903851b6632c86570db21a3c53185ff14c126ce3b3874e936305c42ae8a38935f39a438349ad8c72184a4ccc0c7017d224e2968aa08db3196432b86d914bd17464cc88930ba21c524c7c5550a0925fe1de83b08e2b196c32b84fb09da25fa2e8c5170ba22e345e3871501c6091435b86df131d1c565eb8b8d067a0cd416f8b5304360b441188f1a8ba3145c32d86570ba2038c35b86df048a175c34d871492af197432d89568e2b10b41a7884f172a1c541668ec904d219344d2cecf0dd9267e5d28bf5131f0a4442745d18cb6195c2e882450bad24861688b5a8ba30cf419a82df0a2e142c283865b0cb2195c1a484f509da0d0c2e8817912420a445d28b95169a0b444c7840107f605742d186e1173a0a0413b89ff0bfe27f24c7c65b0d6e1b7c4c786b50a5614a45294921867a0cd416f834f0e2a2e945a688e18aaa3d2238ac171085a086c118834f0cba19640e186d70e5a1c541b38365077a15741c28a19148a18045fa884f0762100435b48938cba196427d84ed06860cd4150866d069e224c224869b152205c451d8a3911c218e42ae855f0e8e2e92470c33506860a840b88c0b17422f9c47081710cba196c32c82310abe086c5228a43059a19962ff8664912713ec2768921112523863008ec89127267c118833506860a84449869b02e218e45ff48938d36268a336c33506860a845eb8bd311262e3203fc34f066a0d0c150865d02e2268c31c8ba516d6070c45586d70e5a1c5433683670006157402c811f163a01fc47049a398162e845b382d11d91267e19a84fb09da0cf410d82df1243038c2288920933313fc2768347066a2c9c12083cb1331242648485d6931719744c5499984360b341228998933b157c55047598cba195c3ac89dc93331974148898b9d9227c40b8490f921e2d1a4c4c2311d9125fe122844b0bad25de32d8657006e2afc2938a8292eb28a42d98a9a92e7197432d8ab90b6628e24b1c65d12c51ad6410865d0cb61ad4300898f14da14b452846b58cba196c32c86b492c726b473d8a7e9043196c32b8037133a20842958a8a8f03184c3c083f692c314a429589da92af27b44bf852d13b124862858491081d243e19a834305422c9c5a188938c72224a486c77117e5242e32d8657006e2afc29489b09097302c5eb865d09f613b4228843b052a28e2332c84b0cc924261448e98920310b447bc34f1ced23c621988cd95560fda427c65d0cb6213c7458a210a52288a463c34f18162fac14984330ce6070a455cead181522a65ca82231d91213e32e865b1312262c2938984909b268c4d285271331208632d8657133a26da3c8c6390ad51dde5eb84fb09da114421d82951451117632d865708b91dce32e865b13c2) (ReplayFast.packedGroup 6 0x13fc2768ecd12c20f2c35b86df133d072e79281b90ab619b419a8343054217f4048865d0cb614342bc821b0462072c36085551816301c14985e102e2155c52146c1869e06e4282873f0efe1b4434d81c28bfb13ec2768449037219641a38343066a213415085fd022e086c118824101261a6c54a81710386285451d86d706161804172872d05a61aac37887890d82182c5e98ad10c7605cc082460b83721a6c19a8343054213ec2768449152a197430545fd83720cd41a182a109f613b4224809f09ea0cf42ad84970cda086c11881cb043217f45b58c0b11561bec46383af0526048c39b88dc8bfb13b427a855b092e06e419a83430542197432d85fd0d260a4c5b38be705a211ec5338a650a5229c2305c9b10c1521360dc8f2505ba19b419a834305420b34426869b131521360dc833506860a8427d84ed089219741de869b152a182c422c1710abe28e239ac6590cae12542bd86188e2b269413447119cda1b9a2edc0910cb6195c27d84ed06860cd414f844b0bb51a4627d84ed0a121a4235dcba1171a0d3c32c865709f613b42248b91121e0d9c388877f0dce1c841fb83f308f21aec13382cd0d1e18745d246bb8822196c32c826b0b4e2e742f0858b15791a46228840e8ccf3b9c0e146658cb2195c16e82230c39182e34d8a950e8d0d8e73a836286df09d40ca41cb86de2fd20e4c72d0d21029621d8366813f0d3c1a88bc28123027c0e483430a4202941a3851904220064105800f0016038c19a80910126090438a821a8393182c05281c90396146c04f834706860cf410b821b108a038c39a800a8c1702440498335068e090410d84ed09fe0f2c04f8b9912c23c922d9c93d013a20c22d6c0190d75117632d865708ba3a3c0b8445d8b6216dc5164245869213fc1a380df001a0372052c09f0122024c27f84ed014a146c29083cb08ba2f1c4e7824504622584048834f16b6015602d8054848b029428d845d0a3e2fcc10d884505ba2fd4122877088bb029429084ed09fe024404983cb0a3e16b45e983bf08ba0d4a2d6c0a50a4213b427f809101260f2c2d6882106a6224c1df863917ad16b6052845d8a42146c36f40a58122024c1a38335048202921b7c92111510dae2f085bc86a7197442683530a5a14a453a43538cba196c550852b14ed029604f80910126197432d86570692085c1a9836f0a3214745d08bf30466255c1b58665075a25843058f130cce02921b7c3530122024c27f84ed06de25e45d08517079626043328b9486df0d4c10d8091121a2e345d0834f0a2e26044b1838512150d4e04f85ad0b6614644bd845d06a60dbc7668957172925ee2d78343066a0a821a9c51908ba0dbc4ab835317e916ce2d685af0122024c27f84ed06860cd44bc83cb13020a842d949798436027c048809309fe13b479283cb12c312441d845b39396196c32b89e50b6627822d6c21b0122197432d85ad0a32154c1c2890d171a26041a7890b86c61c443bf873f108a0b744c78ba4908b0cf419a889305bd19e627f84f50c5b08ac1dd45ad8b5e086c04880930692242c486864d0b5a19e416e8f13169a059431645ad86d621142d6490d84660242485c5af0a45224e04f850b0cb2195c427c48f0c311da63a987688f071d4c3c146658cba196c4bd89e10a52277a052c03713e614a44c1409f8122024c04f8521066a0d1c120851909fe13d41a182170cca0294105822b07760eb2052c0910126027c2908335068e090410d89b9013e147419a852106860a84332809101260d1c120821b059a029421685190cf211745d0869b1d9119e632d86570c9a08cc5ca8ba1174a18e401b8aa70a5226a2332c0910126027c2908335068e090410b8519069213fc1a1836b06ee199410582110456067c06e86788ccb0244049809f0a420cd41a38241014a10b428e85190686211411989570cca2fca422c343066a2e545d088210b6e0a844274591869213b419a817c844712542ad40a58122024c04f8521066a0d1c120851d0a320d2427f84fb09da0d0c10b821b0b22088c10582110456067c00c80dd0016211422683bd014921161a484ed066a04f40bd42238b220ef40488093013e148419a83470482086c166851d0a3221141b7864d12ae2f6c1d8847904463af2422c5910122024c04f8521066a0d1c120865d0cae19344b045918122024c04f8521066a0d1c120851d09f613b42c88845089a1d62422c09101260d1c1a484ff0a420cd412082170a320d0c105822b01ba084400c800f06d619e6794804c8b230244049809f0a420cd41a382410436147428c86570b5a1d641b78591172a2fcc11989e50c7219e45fa45918b22197432d8845104116b604880930a420cd41a382410a3a14641a1836b06e616b45ca8bf304661996150845c813f13ec27686650a3e112404880930a16196432b8349121a186c16e8f13152a027a422c84d11261dca04fc4ed09fe024404983cb075a147c28d809f039e07244e689cf12160efc2ae897317a5027e0488093042e25e4305809f12be026c422490d8cca147c54a890c8d6b1ad4410855d1321243633289c3043607240e784fb09da147c224851b1219273e1df8bc692eb25d454f49c38cca147c54a84fb09da199428f84490a36270c0e781c9121b1b7c5ff85ad1219273632d8657153e2a6c51485b317f5270e19e833505be)) (q (ReplayFast.packedGroup 6 0x25841d683b105be0eec200821b0432073430541cb89f613d419e833501660b7c071849103950a861df80548447027c03f80910c1101fe04f807f02bb195c32c872480ff2f2c1a18335054600e403f809f09da13fc0ae83cb144a0cf419a896105be0864111850f043a11740ed82a10de1117601c80910cba196c27f84fb0aa2075c00b83a485430d3c2aa85050e7a1df436282a106e318e47a142a197060dbc6014223944a024432e865b0dbd05c62aa879082bb1b6c03fc66d013e13fc2768347067a0cd403f83cb048225844de407f89f613b4228809f00fe258419e833505be086c118869b066a0d0c15081711d8e268c2d8845d0aba25ca03fc335013e00e419e822309220eac16f821b043208c405c80b702ba002c34d807f0876268a0aec091069213d41a3833d000e10140ae850d011214441174223813e0ebc01c80910cba196c27d833d066a088c16f80e30d2215242a58a41002a3cc2111c33506860a8434d86930cca2e92069c34f01a5072e215840c813f024432d865709f613b42ed83711796027c27f84ed0da20f2c1d8847904460efc0e58b3311e22d0a111c5db09da13fc36883cb076211e401c822309f611243828bdf152a0a24048865d0cb6196432b8ebd0eb20b340e2861b0a12152a382c6d109da13fc1e583b108f213ec224809f08ba2f9c54a8aa48df707f40eb46d18bb600e411180910476006c2fe80b303aa0a2416686d108f22fec4e28bde8da307f451286590cae1b4430c46759cda1b1a111c5db0446156c5c642238bb60cd41a182a109f613b4224809f0cba2a5434d8171147219d423c822317422e442ae8ab08ceb196432b861d059a155c74c45db979619d42ed8039144a024432e865b0cae13ec276844b0ba6142436fc54b113e2802368c5091401176e2ed867589fe13b41a183350da20f2c33a82a30dbe1bc66058b47077e1dda36fc4ed09fe0f2c27d844906860cd41518a950de220841df877116851b4636d867589f613b4224865d06860cd41508675174a302c37d829302e226dc51c4675866a0d0c15084fb09da112432c869b152a05c451d86390c0217fc33a46bb859a1ad610e82188397158c2ac803680732f2c0e586bb0cae15f432c884f00710d4e11d801b018900e604886bb039615f432d86570ba610b41a7860900720d4c5fa8b370aaa0efc738435389da13fc0e586bb0afa024430480390796196c32b85d5067a0cd44b082df0dbe086c0e286b50e860d4a01cc0910a1a13ec27a834706860cf419a823b003602cc10b81d505be06840718213001600e400680bd109210ac0a0840c83971aec048865b0cae13ec27681cb06e315ec22585d2839713ec276844b039613b427f86d107961aec32d86570bae1c141b88b37077e1c9a382c1cb09da13fc36883cb069e0ec423c871517d62d1c21a87048e2b1aec32d865709da13fc1e585d705120d3c27d85551d320b3410d81c507461ad20e5c4ed09fe1b441e586bb069e072c1a38335174a2e441208b270aaa0efc10d82cd0e2a10b4552847907611c5632d865712111b46048833d066a1b4411d801b0bfa086c16682df0e6a0ef438a473587620504062471585120d3c39a8beb086a1c5239ac289069e155474c46d18bb61aee32c86570d761b44392c57f109d1b4635d86d1039613fc27d84ed067a0cd46058bf5174a1d5c5b582df043608ec1e58b47077e016c1d189010e691aee3b983b108f21aec3928bf317b62cdc39bc3bf15611c963b983b108f21aec27d84ed08920d3c39b83bf16662d0c21987248e6f1dcc27684fb08921cdc5fd4743877e2d1a35dc6db0ee60ec423c84fb09da11241a781cb172a243c5c886bb0e4b0fdc39287530e861b7c282856312ed1dce27684ff07960ef436d86bb83961aec5ca473786860cd4151845c8e6b117432e865b06a6212c0e287590ee616c44ce47278cba196c54d87591532071439389a088bb117432d865712e91b4627f84ed067a0cd42fd87350da21d5c16f821b04760f2c27684fb08a213fc1d186570e6e21341df8b431656211431c838b15051cde5f9863908761cda426c4ed066a0d240bd884b0c722d0c5b38bbd02ca0e2c4ac484b8cb6195c01b8aa70a4e29ea422c43b1685208632c8657153a29543008a9e8eaf13fc27689610db60f2a39fc213007202f239aca950da213ec2768449069e13fc37886d9043611e411d83cb0e6a1cde32b8a9f077e2cea378c4fb09da11241a784ff059a1b6c1e583b108f21bc439ac63917ce2d0c382c3bf15491bc62aa834f0cae2a7c1df878116651b6e0488343066a0a8c2fe46d183962e84360c63911c51936117860b8106002a2fec23b003607620e5c6590cae072c284864d0bfa1b6c5eb45fd8c1619342fe8bfe8c1719340e5850903720d0c19a82a10c163b343ab866582e2302c425843b136d156e332855a8c1713ec276844903720cd41a182a10cba1a6c54a88450c151ade16e821a8c9b2f2c0e585090122196c32b864d0d6e086c11885550d811ade792884d01c6124435b464d8baa174c2168289069e1554368864d06cd1b462aa834f08a91ade1a781cb0a1206e427f84ed07620ebc206840f077a0f2c1d986df082210b435b83670e1e1df4382835b17622ef431c88208c9b193478e45fd8e6a156a0e5c1cb012206e430485da839717f40e580e30372) (ReplayFast.packedGroup 6 0x3d0c1518e990aae1b6a466c0910cb6195c21684370ba62fea357c0910cb6195c14482951d7d193621b88cc86530d3c740403f82ba2ffc3268039078e0ca401f8b3b09da0cd40be86570aaa2fec5af863900b605943e18e8086530ca40c94679802e002a1a4c05b0d5d0ca627f84f50a1219341d580e30776103c1a484ed066a05f4194814701023c441ba80388c9b057419e833512c20b7c04880390432086c1d6867914e60e0c1a3833d076208641d684010c992a66025853f00990d862168360952f007c1c04a95845600440d94a9181221432381c2950e052a3e00b800f03e20142544c00f15112a362bf850c8b7318e42dc4a8b83c206fa544c1f103652a1e13c819894ab29545dc8419082e2eb2525ca4b04cd2a160f081971dae06fa4ecc1db13b12a0e00c88c095033a1c1ac466f8cde0d9a53fc383085a22ae45583b094f705940564a798aaa3cba53bc38307fe0ec253acedb138d29ce1a38335003a007c1204a6f87660d5a536c5551d0129ae11981be94c7016c73f49a5934a0d621f8c41307e12986796835894bf3cec332403d8c9600f40214a598ce6070a4ffc35113fd295620c841517c5294e1488e9894a3104c1aa870d0d5a09a2039c05700e51a561a1833d0d2929362ab850494971f841fa4a47832e3aa43634a459ce60702521c1f11483005c0ea4a3f886a1c92518c38b12ed28be7a289c692ef271c4bb870e945b0e2c7974a2b84360eb405d8112944f07ec0eb425784ae15c20bdc01f03b1044e190817a809301241638112944711ac231837a94432ca45958502943b15fc24980e30819286e12a80e09433185c1fb474384621d0a50ac43306cd284e15c82a29423041c0284a0183e626f40eb81b505720c6c15149ff886e20824fac6291e761be24f9c43707e527c614481d693631444103839d136206cc1bf825d12b127be14c81c093db10b4208840a93d70ce419f828093d30a5413449e782f203124f2c2f704a20d2a4f1c26b13b927865868b0b0695277e5ab8b5506952776149826493b709742b849d984d606d24ebc1c112e7076c4b949cf8ed21b524b9c973036926f628d89bc939b33bc1c68c1893970e3461a4901886e24024e2c43306c9270e1f0837e937b07cc0ea49b984f629ca4dbc47907e916861f485a093631444103839d0a9926a61f989a5870a10b41c049a3885a0d9a4d0c23100a9267e310861905ea18d24cec1c50aa526460068050931f0afc2fa42a986ae3cdc0cb42a585520cbc152498b87160d5a4c1c1e30381122623f84890a05260630f8635065a190a4bdcea111e125e62bf840e92ef3a1c1ab49758cc20d5a4b9c26b04c9258e1f3857092b30f842b849579db60d92490c5f50aa5243e20b83f2921b15dc485c50f0a19242614a88a892030a6408248f183be065a471c29903851bde77c81048de71bdc3b546b38d661bca463c45506c922ae23c83f6915309d4132489f8e66186a449c39106c9213e14481db03ad21361c98c30909707c40d748498bc21632422c6f70a0919be33783f2904304243c8c1030d523a4a3c4ce7f0f031bac132477f85760a8a3bec27b03de29ca3bbc26501d60fca3bac27704c91dce1f480de8ee33a1c1aa47678ce21b923afc26b035d1d7635682648eb310443abc26b0b511d4e1c683648e9f10546d64749882a0d6a3a2c1e5032d1d0e14481d88e7b076c0cb4739885a0ef41c147358c2e1b2a399c2ff0c691cc613987188e5b105c13b8f4707e51c9e0ed80508e4b105437a407381923a2434080728e3709d438cc2650e2b3a8c0cd470584e61a72381c9970eca16f2380c5e1082e163237fc35100051bde30b83f28deb0fcc378ca9306b51bb62bb8edc8dbf0994353c6a7020519ce1a8867281a3060c068432981c60ca236ec3510f011b6e4b98036856b194415a46d185763aea362c65b16010d6e1a6835a8bcf194c2f345e58ca617920acc18302b118f6327863c819f061c0674355869a0d521acc34d06b10d5e1a683568bc7194c2f146278ca2189a1b0c34f06c10d961a7836481ab061c06a46298ca218a235ec7030d791b0e39c87188d671ce436140038dea000a356c6f50dd91aae37a86ac8d4b1bd435246878dea1a1a351c72d0d551a8639686a28d0b1cb4342469b8f121c6a349c7530ebd1a463a986b28d171d4c35046818ece1a2a33ec77f0d0119c63be875c8cdb1df43a445058e8a1412272c73309c9199639884e486571bfc19540038ce2000a1f9c35107e50fde1a883f682e706040b94367869e0d9a126c3d70499133632b84cc8b43063c2d043d5831e0f5208ac18d0229010e0c380428c97195479e464980223b7a323c6591dd919161608eee81c3063c07040df831e037a06ec18f01b9056e0c5815a82fb06240be4179831205e22b8c65d0ae115be32e856e821f06340874111831a044231ac6590c6917e632d85f88c87195c32545f78cb617da2fac65b0be917ce32d85f282ef06240bb417b831205ea319c6570c9118c632b86468c13195c32245db8cae190a2d8c6590c65154632c8630835306340d445498eea1b7222ec32b09ca19f438042238dee0caa0e5c32b0e061c0204fc01d070501fe06b808a80db1414735874e8073196432b809f00fe15f4427865b00fe024432b809f0afa175401c806d09fe13d4276833d066a203411181cb0796)))) (q (q (q (ReplayFast.packedGroup 6 0x1c1c1ac4b2f801e080c0d9476187ea1d844244b2b801e080c0da4b2787260d5a590c22b00222a5416081b6963b00244bc840d08c61142362c01f0d892c56064802e9623003c0f88b0d83660bdc0da4b0183e6146c0d98af5800a075a578c01f07050bd617a821895db0bbc10c4ae7951207c4571c50703ad212e007884a95b31924008808f035e0fa40f880de95ab0e341ab4ad189ae190a566c01703f207420bdc52102f52b2e1c88ac9821200c2024c47300912b1e28d890c958b123c4bc4ac384360bc410b425d846a097410b4ac189ae18ca551c2fd04311cce39984bb02912a460fe8a4094ff18e42df4a7788ca0a12399c2dd0c3a188410c85770e6529ce16b821894a3148400f8a5094ab085c18982bb13e929460ea82bb04360c4c512ca250435291618e84d589aa05f2512c21713eb0964178803e93cb10641ac49d583a2274e189821a9383089410b49bf803625fa4dac18f031a005c00781f1009526ae0c7818912fd228e451835a92ff08ec05e497b87660d6a451ca9307e9211e1c280528eab10d4765474d83be06fc4bd86ce8e7306240c68e6d1cd20d9c0e080fb01fa2182362c52106fd1b0626a81768d2b04141b3868f8d561c5a32ec4630cb313440484657862e133c0a081788c97096c4da4567869e1c1c3858e6d1cd214144e38567037d17261488a4480ff035c006807f0b23022417e8f0e8ae7038412a82168ab717144c7453788ce17da271c4df09c2138c300830b13e9140e16486c489ff134c18f85cf0c6113ee10d821705e2096c11744f585fe16c223ac475022113b629f8536891314440d84425891e0eba1fcc217062a08621b8c4f309e2139c00280090036007c228844b0afa0d2c1a384af096a10321a5c4ab096210321a3c08f0112096c06f43438d1a3be4056873902090cf60fd829b03ad00ce01989e4866b00cc244428580660fe20b7c03302dd0a0e019857282bb00cc78640918066140a01fc033069500e61428337050500ce019815d17be024401f80330a1a00e42bd8bfa861f19841ac40398066024401f850d0aee2fdc20b86590066195c18782cd0c3a11e401c821b14e6086410e80910ab60fd438f87291d4219c43568b9904ee0994424828917de075c51281db06de2dea187c3510066024401f850d0aee057432e865709f613d41a1833d084a0a0413b8267082e3a5c5078a090aae3a92175c47912fd09261d98245877a0eb2019c03317fe15545488b99049215f45ef83510522265c2828e690c2e15941228b3a84931b045fd4245807202441e3801d14fd04ee166821a80830a4455340338072007c048803303b22a4410d8041001626fc2e48381070a0cd419e82df02860ebc1d98575022e0a241668aa3176a29445fb40418066086c19a833d0072007c04882df059a085c0ea834713aa067c1d78193045e11e409d8a550082292c5ef421f94d225c209dc03f04561a52035c11d11dd00ce11d8039003e2a445ff8033001616440358bdf0afa0dc2035c3ef04622a445ff86590cae13ec27a8343067a0cd409d82cd042a0b7c0a1824507620ef410f806b04ce1b9c3a6817117f615d41408425141a17fc507421f807e09ac13981b716f504ee5488bff043204ec122806b04ee087a122ca9117fe105c10fc21f17ed01ae5488bff149601ac10fc57506e104ee5ff847908f60ebc5af8f35029101ae1f78bff09f613d41a1833d0d1e0fd439486ad02220a0421282651112011607b892e80672a445ff80330c722fec2ba857d17ee2f7c13b8045043227545da83af082611e45608601149501165fb827717be2ffc32c84fb09ea0d0c19e82cd0502109420b8a4b0bfe283201bc0571cfd00ce11d8245046201ac10a8033162a195c27f84f509da2ed41dd834d075e01144e9849702760c3a019c033006e195c27d84f5068e0d0c02e800d00222ea45788bb5069a274c5ef8423082a2704451884704920bac011822113563bec10987550a4a192a035c03904322ed41a689d300d600445bd8bdf176a195c27d84f506860cf413e8423082a09cc507406b806e195c27f84fb068e0cf4117806b144a003c0cf8eb314aa2fbc1d4821f0a5226aa4eac4ff09ea183a4e9c039003e2ffc2aa8a91012215f453b8bfb077a01b24e8c9d313aa17fc4e84ac18b1e0fd43b0c6170ec11cd60cd873507e92afe356826691f323e41ac472f898e0c443974abd9e5a0d6a42ec8b701ee217255dc8af01f2215a55cc42d0e59124e0718493028d2ade06b804c956b0b7410c4a91807e2a42559c1e3037d2abe30b83f495570a441324aa99cfa23c2553c2690dce39a42b24a6994d2046c4834a7b80b629ea552c68d01552a8e5af8f1917bd01fe006807e95433a840cc44e59dfa1392036c06d02e10dc61b88bfa953f104c1ac4a9d859a27a254dc01f03ad269e75288cd9d2e099236ec70b06b11abe1c5862a8cb708c410b461b9d82159201fc03f17be0d4428488cd0c362d7c32d8bff0aaa3a9452483f3082a2ed232dc5090cb2195c4d3461b8a1200fc5ef88cd0122196c32c86570d5e1754144861b0dba2ffc30c84791d791b765ef86d988f63af230dc5090cb2195c166861b05a22ffa357c1170a122f7c46686590cae13ec27a84ed089a1abc166861b092e1b645ff46af8a1223341a886ae8db718e436e46af97f614241a183350d5e) (ReplayFast.packedGroup 6 0xccc4f08415160902be1a083450426005c105409d89fa063c0c4818b09ee0634003809d0022003406788090ffe204c07480e71072209c21585990b3e160c41f8841056e118417684a705d202bc0a3883d023a05645a78adb16921ae447c8efd03ca179a174c18f0312204c0c687ff01f220ea14bc2ed0c51033e04e800d000a13f4277818f0312140427b818d019e21a414b809505d22c1c4bf8a2085d306340c480cf10d2062c42d809d052e046404a8011000e00141a0833b05d22d2459188950312062c0a3818d10d20d0419980af113603f444689ab053d0ba6067809d00220ba41ac870d0d4a09cc07942e9831a062c42d83410676220214bc005000e00440068297031a062c42d87a305d203b418742e986820cec0c682e89133146c4854297831a1e8c5708b6f052e0b3473f86eb0cbe19fc01881db03be07945c38baf0a36075c144827304c5225644c888181da0ba613e8886834713f4277818f0312140427b82310136068a14bc18d031221a40c5885b028a225408d8b4e819f027400680cf02122b820d1c0bd1441033e04e8005002200340d1888101ce227401180cf15be22cc0c78189119e0d040c4833b052d033e4408005013a004400681a301ce03a41ac870d0d9a066c17487071cd22274125802305660d040c4833b1166234c0678297812a09f449640cf959e05fc067803506560a5c0e148d3831e06241188097017a2b5a440c09d0022003444048cf92fe2b5a459c34d031e062c001865f12ea1c3475083b306b20234075821d033522760d188f91103062c0d18341067609f413988d28347042456e409d8682063c0c4818b06760d141998b05013a220440988b30f22245c07388f9125a068c57f4881813a2c141a680070682063c0c4818b06760d141998881059a2ccc0a2880917de2bf43c88ad3024a003c540865e91030274582818f0316233c404889d01d2220436e86ea919f0274582834106760d141998b170f22233c581898511b62fbc1448ad3037a003c3678a8195022bfa467c09d0f222c141a0818f06760d14199818d17e22b4c4da805315fe23e446781c511b52fc604e8b05069a2fbc44e888117e61baa335c66b04d12a067438ea106b203ac0cc488181ce098a3c8c18f031a076c011805315a50276582834d000e00140c78189031606343ff885b10d2261444e8b17111a22040e78bf70f2210b41c08b09086a2c2c2be840b08220274540870e813b271c002818f03120ef404e80bf15f51e465f8879097ef06340c5885b113a22345fac34106660a8a599c0070312062c166811b028a2bf244ec985000a13f4277818f03120634144889d03b6014c0eb8ad30a3e148458c8451161210ec2298023113522760c68879130a2c1444e81f103462b4c0848031110e19f40768b32913b06340c48985160a0d341a0818f06760d141998aff11f21ffc434889d01fa226c057889901da06643658bf39cfe2fc604a8bf115f523e607480e711f12fc600289aa90f306240c6891701ee21e258bc005031e06245fb4985831e06345f9805315a62c0c58284fd068213dc1998013052220ac4c2887903c62c3c28882a70a2e153c2f48b16815f13f427b80ae913b06340c48869000e062c0a3889d023a2bf24c2cbf3031e06340298bf09057063c0c68985111a008c4154b1788562c5c20c889897e72c0c14881db000a063c0c4818d17e61ffc4348bf517ef08c404d80bd15f52fd6582834106760d141998bf515a6003c57f81bd0dae1b3c3858ea106b203b40cc4bf580623c7c0de4bf383b62c141a0833b068a0ccc07480e711f22bfc0078bf182122b4a5f7c021160a0d040c7818b068a0634404885b0046230c467823111b60a240e282091606068c0de88d30dae03ac36e48db831a062c42d8189116603dc46d48cf83160624459818f1012001405e88cf01362bea583c34106760d14199818d160e2e1c570801116de08240ef810910f12fae0c7818b00c201944044be787260e2c5724b7b87c62dea160c2c10572075a5f1c34d1cfd2f7e23d83f6902b0514257816090030e7400c837e88a7205407b8800889f114c274844e97b70adc2f14bd789b605f25e9c47b07e92f3e235846307012a4e1f98a9306b1270e1e383ac87d70fac4e18f049797147c7784bc7886a0fca5e1c41906b203cc5dec6a50e192ee60eb831b057200ca571c017001e0f5416182bd15c606d25dac22b04310f5602583d5151d2ec61d48380975b12b42d84ba9863e18ca5d2c3e51dea0eea573c01710960ae45734977871a25da5d0c3bf14612e762d885aa968f08945a34489846a08542444b998432086c1148225172b08e401f4af58a3607cc28882c5057e2bd40da4b478452146c0f98511042a26f40e98005062606d415c803e891307cc288821704322c04244823905722d1a59dc22b16752e461f0856e971b14441214b8396ce18ca5bfc51302bd2cee10b821907f22cea17ac4b705e92dee12a80b701b92dde20988a296d7139c1dd4b6786460c6410d49d38636274a5afc32315a12d6e30e8b578c4215dc31a42f589ea0bd42d84b53875a0ec41bf838314ef132453b4b4d87f2090259dc01104562a545908b3b036d2d1e177803e94bf297c31449b18a32003c00c89b096770bbc59d4b4385ba052a59fc219042e0c5459dc253007d2cde25c81609667)) (q (ReplayFast.packedGroup 6 0x2241d18ba7001a2f9c04e40d1815e0eac4e183450666090429285011e0a0c3c1a0818f0312062c0c6847901a21ffe10d82cd00822bec3c8c29f05223af455d806500be20b23a6c74d00ae016c57e474d95f6016458f40d18a4a13f41a0818f0312062c280834500ba0224008800d098a084c1d48233013a0344295881b012a2442068c18f0312209404a8926815f02bc0c78189017e006c0618231108e236c1d683b3061e062c42d87ff01a21924413821d0e9a2f9c1ab87071cda10d41b240d18ffe216c27e830f07de02bc46d84ef031e062405f844b068a211c06883410036084428083a7118620ec41b879115bd20ee56d8791872210d43c84837815e063c0c480bf0ffe0c3c004818b08f220da3ffc85b015e063c0c480bf003600240618231108e236c1d683b301a2062c5c5883b11861ffc5a8483b91b62b940c7818b0c92209c5d38b71043a2f9c4204791831e062c0c6883b113623d44cd805f0f21216e057818f031202fc068801b1726211c57588db178a00241d683b3061e062c23c88a516b2230c3248827175e2dd410e885a914b06240c58837828a20be1668836815f0eb41d980d1061e02bc5d7882f0e9122760e1826910d708c409d482f8e12292418784790c5710541fa40af875a0ecc068830f07de11e4057862b00ae2c1441783570e12292406783f4905f0d040c78345031a0e141c5839316122b4c362801900a60134007820a8c570eb41d983ef09fa13bc28084f7144218ac174835a8c570fbc3848a4905d20fd22d9c2cd04cd02be0578b38898b13dc28084ef09fa288402e800d07522b5c224c393013902be02d818f0316192406883ad076600045d98b5d092a2ff40578a78879b155428240af97660e141c98aef031e063400680af0099034618783ef09fa13bc199800108f223cc224844d17ea034428d85190c8610dc1fb87211cda0f3426280a514520a645c544c58a020d142b884370aba06240c68a3912d203dc45243cd8312063451e896b01ee229a068c8f3113a2fd427e84ef061e0fbc22684790b66112427b8333121a18c424b811700ba06240c5843707ee1ca435680d117920e0c0048a9d0289034621b83f70e521ab43908e6d067613dc2d8818f0312062c7658365079a0a544f4862b106224f446e8a3d14760c2c26284a701a119ce21b8ebc88930fbc2248b4109fa13bc1a0818f03120ccc0c6844d054618ac41786730132114c07d87fa905f063c0c4818d012a03f422946738312063443580fb12bd18ae0c781890c5620bc04a89388c57063c0c480990146203a224cbbb07de13f42778341031e06242808333031a236c42380bf08920e945e88af7003610d41c682a7143e256c07b889a8b670c3c0c7818908f218ac18783ef09fa13bc1a0818f03120ccc3398057163211341518437052a16ca36dc5550db519ce1878afb16820fbc27e84ef0682063c0c58333089a0a8c21b8295116518ae4df88db108e030c1188917086a0ccc1a082a707de13f427784490ce60fdc3908e6d1cd224b45cf8b190c56070a496c365031e238c5818adf0c56009c418491786660d0415383ef09fa13bc224818f03162c245e88b8b086e0a64459467387de13f42778449122e2f445c584370ce606fa48bc33306820a9c0c7843507ee1c847368ef91cd206fc5818adf0c560d944188025020522761d683b3113923ce1d683b3101a22761878479113a2edc20a88a2913b0c3c23c8b7717650dbe5db836f16dd22565c58b7105221cc2315c18f0312062c0c6862a907f2c2402b8b2c907b10d4148872c906f10d41488ebc8c57217402f8452861f0c3c31583ad1027140427b83ba8c57204c41f88db061e0d0419d8345066600041de883713c22c24569848f16361554582838d0c5520de1d5883d00b2204c41f88db09fa14041d28837175520f602c8813107e236c27e850109220e945a78837907a20da409c83f11b6211c1d58812907f20fc02c8057113920fe1878afb00b620fa423c18f03123b62409c30f10260164589481390262254187883f00ae22740c78189002a02f411889bf075a0ef40c6800116aa2e3c24a8be90aaa14145388edb03b6211c4e3481390262f0241bc18f03162fac41b805f11e5242e485820b001e0e8c026490b89fa063c280818d0746014a461c05916062c2458784fd068206240c58501068a2b4c10883a703c60e444618119122d236e0c78189119f00741e380be916720c402f88dc913b2cc42488b1e8b6716cc51440af803213f40c78501031a0e8c0578052861f2f74187889500b62ce244ac49116b9204e2488b50861f063c0c5864903120c3c413823104760874409889d07660eac04180bf1cf200743a688b31716225457248b3843a2bbc5cb838d10822de244ec18f0316017427e85010112270c00683a5013a22743a6cae116de1d345c3489d95de0e345c588958e9a2dc2440cbc110b70e34420c1df0551204e0c781890316001c0048813011120fe1a0833b068a0ccc4f0849115f920f641c849117820e34574483996a20e3456d4827831e06240c58087011a0014409c3ab017d1c5638a826690130e3404e47ff828a0b3478d47a38682063c1a2818d001a012c02684ed04151ae62be850c861f063c0c4818b017a030c00283ab01110ba627e84ef0a0213dc51084151661033e1a0833b068a) (ReplayFast.packedGroup 6 0x3bf42a485e700ce160c34c43098566092c011832b006a0c22183c5f90566063c0c4811b102e092c01182e302fe14041a2864f06160cac0a8803501aa0f6c3bd42cf8312091c08d818f102e17e410f817f03160cec27b82cf060e0c9c15682b7056224fc4b789330a8625b41ed859f0dc20e242d785c512ce130c31e87930cf6217c2e1c5950c690e260c4818b0236167c370818f102e0f6c17184fd02fe0e244c7885f12e218742c18c090c521e2c31d867a8b3f13bc19985c30c850c1e123811b0312062c2cf8307060a0c2c492893f0dc222e4405c4ef0666202a45cc1c509de0d0419d84f7068a0ccc2d886350b0e082c32185cd0dd9202e321892d0c65167e123811b031e062440b8501068a167c127877b8ae225b2313c62912e1167e123811b03121dec49985f902fe0b3c17181cb0f1a0cec27b86270c6a167c07489648ef7091c07385f88c4f091c08d821f0312217c15a89708a8b14041a285451e090c260a880d4859f062432a865312da150c4b742478bf2062c19d84f7048e241c31a82cf0b2a164c46b80eb11f50b3e27b833b0316091c4838635031222e418485f90a020d1448286271e0a240c47682cf0316063c405824f08c20adc329858309de05fc19981cb0ef6249a476c18b048e241c27b833b0c632d5c2d8462789ee0cec2d886350aee18842c3c4ef0666203432142478312062c45c8309031e202c2fc850105ca18c448286270a4a091c23082b70ca2062c1a0817f0676072c3bd85e70b06161c14088d68c4f188c15b846111da1874328818b031e202c277817f0a020d141998f051206093c0e5877b0c4e248c2f246278f1a188c10f86270bc22fe4496c57b0c3d249e5ed89238b5e190a476c21f17f9232e28083450ae1091e123824f1196276c48146318c46087c31888df8c3a2ff2318c62309fa13bc1a0833311be18c42fa85770c3d237e0c4818b117217e42e180f711bd087e27783330bf618cc10f4871831e0624408824f12a1219e0c4818b12a60474476406b8312062c03548598312062c0c68859023a219a021c1510085217e08d84a712e117e60c4818b031a21c408d885e89cb194c15b846109ca17922a1c501068a150c782421f89ee0cec2fd85b10312062c370821f0bf214041a2857114ca157c4e884f7067617ec2d8821f0bf214041a2857114ca15742af84f7067617ec2d8821f0bf2295c2808189129e063444b84ef12460f2c11d80f71d922e5a491c3c702ca2ce210fc18903161834300821e8bf306240c585ff00d701ac4aa459783ae14342ea853d0b2e17e22a7c009000e07f428d81d700a2153c15e8474923300242478425080e12c448bcbcf01212446076835a91f31c1c3848e6d1492271c17583f491eb094411748f380120dfc1c18385085a2a4a3a7c4170e9d234e1a8834d1c25232643d8bb0918f1ac409748c3869e0e2c46348b38476075206ec0dd1322037a453c085166d229616285990bf1096e12d80e09107016c001487f87820ec243dc38107be0e0a42dc469107f11bc203483b97be11ec77b4837875e0f741d8482d9d261a2c74b80f50246099a413c41506b21c24524862a904b08f411b803e8c4b13a42758624904709cc40ec19b10371aec13347ff859a086232ec3dd0afe0d2c2bf89790cba10323c8c68b0d911ace0068e7886df0d3455e430f865a0b6c5b38b5a83470d4455640d186120b4c3598172819f07cc2a640af815e033c1de830f08f21d52067c30f01a2068c1b7874d08f20fbc06783f50c2e12543c8805716711e4600083cd1635033e1748057019d1cd60c5818d10fe03a4464436f831e06244df41a381a202bc1d5818f0316022400289ab031e062c18783ef015e0eac0448011011a087423c81a305d20dbc59141a381a2140427780af0796016c1d5818b031e02240068011000e0014046821d061e062423c81a3042a05145a78b49082a0dbe1398734834714841a0834502f607540ed821302760a241a0833304d21bac37286171d420a8c1fa880d082a0dba068c0af07560c3c0c7818b068a0ccc23c80d1138609040d18b2500ae2c0c324821b170e2db41668273082a292a0d1c0af0756270c1a2833304820c3c1a0818f0312062c0c684790ffe0d14199824107de13f41a0818f031613dc0448005002200341048423031e06340d18b2316de2b74119841512fa220c01188228347063c0d18791103a208c0ef823315ad1e461f7818f05d210541198ae103be206a0d1c3ef0312068c17484150466025457081df1221068e0c4818b031a20940ef88c510f624644be879111f2068a412c18915ae234c04a89228f23063443d897d004a234a068c0af07560c3c0688b8b07de13f41a0818f0316140427b8345031a01740448ba7002200341048b7108462b941d281df082a027440e802510f503465c580d1178a02bc1d5830f0682063c0c4818b0666063423c8b0900b22d444128145059a1e42412c83f1716063c0c48009017a245c1188291101a070c5e686d7082e2aba068c0af07560c3c1a0818f0312062c199818d08f22e5c0688827104a01645a8882d001202f414f82310522070c36b86d50c2e3a5c1fb83f504ca03b455d48258a4a13f40c7818b0a022094584482d972e03440c4818b000212540a28bd5059a155452948278a4a13f40c7818b0a022cb441f8057104b))) (q (q (ReplayFast.packedGroup 6 0x117e219845e8b67123c212865d0761116e76d870b08b5167e25480908b3b00641ce83808b3708743ff82628b3309d4555442984ca077c55086e4884f10a427884268b2b0b743104593852222722c3c2cd0512098a2b9ced31d3221ac0e1455f9d423a5c40e455b8b6608622a4c58d085a0a242ef85d88a8f25ec1d744c38a12130c1d74545871a150e47c83588a83181c2c745038a12227c10c44f5845a29ca272c2d10db1138e1dc809089c30b4423d8a4a89bf29dc1d844dd891e1094261c3b9133d12fe1d684bd87620ecc23c88a2893b068c1b7849b88f20ecc1d74499883209e41a68ea50d7e0dbc34586cd07660a1e07a8f17029e0a1a23ac43508bf0fcc390871f1cda3a1c22dc35b04920d9a1eac1f107a9115e1158ad887b70d4442243d9869a25d21c4c01d163905fe258817e867b0614272432b83e22b8a193c34d1d110c361a6898c86170d3c001430984722752173c25b0ae505ee528817a85cb08d44e042cf801a2ada052c34f0149039e23080e6806b145c01a420f803622ca106c20f067e083215ec2bd02210b2e28b833c856f144458042b586361b42159c2fd114d0ac62908af0855b14644004297864a2f5a127c521152d092e233855a848f0b2c23a421f896e13d20f6c39306b107ae0eb81d903de07b45ca41e9858e04420bfc42302db13e41dd416b85fe12cc2d841678a4214320aac2730331054e1df82330e8d048e198833f053d047620b81a281d710ec1b240e7856e179206ac51f0a1902e630f861d0af62b4204ec231018501ae2be8447081d019e5a784fd0a0220e4021c3a5013900d628785e90a95008e0c4818b02922d740c4818b006a008c0948123031a214427783330086019c32185cb0b9a22dc07d88ae80cf087c19d84f716b62ff2021c21f067613dc021863511be13dc19d86351015010e021818b006a008c094818f0312048c40188cb11760f6c1278655031a214410f817f0b06019c45f849b05ca18a43c5867b08b6115c23088b5116e22f42cc8305115a1b8415884e280cf0cec27b85b10aee019c2ce850c80cf00d401181290246062c0c488ad031a21442b680eb1169010e01a80230252062c0c48123031a2144277833b09ee0ccc25e84bf116e1b8432186330b8e172c286861f0c6a166c2ce88b501d622b2011c18f031214041a280431022008c1ed857112a1008e28083450ae200d40c4818b008622c401186e102421ed44a88e7f1499008e01a88590046219c23082b701aa06240c580431162127410f84ef02fe0cec27b833300ce19ec3bc878b0c8616bc03585e280cf00d40c4804310b212f44a68189031622c4277833b09ee0ccc32186330b96171c30f850d0c6a167405c402381aa062402180350316054c0118067097a12fc4a683050dc103560c4804303160cec28084f7068a1954327865112a21b844aa8f050b0e18d2011c1890086062c458803510b2087c27e845b08ae117c4a5894d128a0c1437081550046229405cc0e71255008e08e8871031225441828153031e204419d84f7068a0ccc0c685250a8e245401182b301aa1a5c2a481e903d606e40c8855f0aba247c4a48241017208645ad83af045e2be4041804a82ab06240c78811031622c428084f700ba01a41dd8946823b14041a2811c82a706240c788110a020d141ed83d912a2251408ec5411e09019e01a81890316010c458849d02fe19ec3c580350312062c02188b1093a216410f833b09ee019c035c5830c6a0ad403540678312062c458833b09ee0a5c4aa86350b2603a44a54043808613dc19d86310086087c46f4043831600d408e8501068a010c2b888ea808700d408e84ef03160ccc32186330b5e15ec033886702a6010c2e585cd11ce03f446c4153806a216423082b7031e062c08e880707b61954260817f067613dc33d87790bc6160c31a861e80cf062c08e88590b3e03dc46c404383160cec27b849b093223bc472856d0c6900d60338501068a092c0c68067112e091c5338461056e0b9c0c588e9031e20d40c4894f02fe010c0a98034808706240b3894e806b00d41ed824f02aa117201ac24f02da05ac19580350085091e1738067031a225c0c588e9031e20d40c4894f043e13f41a0817f067613dc167824705660ab41588993142e27f42a1859f14ca1b841ed84c7061218d42fa850314d216bc52784a708be1cba184c18d112e062c4748189129e05fc2c185990b2a296c53484a108b6297a173c0670a020d1432a824b8ae22992123c06705ce0b3c123818d112e062c4748189129e087c0bf833b09ee1be479d80e914b6092c31a8a69060f129c15a42e78312253c0c58311061a1b842cf8a16859f062c03388e90312253c19d84f705ce0bb44fe85c314d1092e2c1859314d2129c3144247831e20d4125824f1326150c5324067843e063c0c4817f031617e4123811b05c6205c03384dd09c2137c22d845708be11844b2896712ba25bc16783050dc20c1c18481cb0496093c48e854512d90c2627e818905660ac448e89330b32140a183c4fd068206243ca878d0c7a16bc2fa85830b26189a182c4ef0666170432142cf8312062c182830b127e167c37040678312091c08d818f102e0b8c2fc834102fe062c19d82cf123a008c12582b3060e1b84465896d0caa0f6c1848305127e167c4b7852902a2035407386971266) (ReplayFast.packedGroup 6 0x343a32ec3c5049519660438773011d18f60048007073a0142300c18b031e021a2fcc38b1005173e34286ca8b2f13cc1e542f785ee2bb22c8c29108bd14e61a68a6089ff19d44e3445f84ca1c64373821d1cd23b0c10b40dd8fc20fca01ec03908be037401e44e384e6141c3bc44c78e2e0d921cfc38d07b1036e00681fd01b60e7c02744c1862600fa06ec6270a2a18a428380dd003e20e436c815d04960ebc1d6847d07820242125c3b709c505761e284430c49037632e851504e6037431384110a121034247847d0922102c264862902ba17e4125801708a213042328469071a0424443424b8c4e1044284840d091e102c216834d00160034260838d06ca39b432d899682bb10fc04883b7048e0eb400283df07c21ffc408824b1339037613986270c52104406e80e30012001c28485070ffe08d411c864102ba101c23e8247098e086416f84ad066e021c15186fb01bd131e0048507043a08b438c803f0512289a123c3b7075a0f8c2c8415d88020ec441b879281bb14240ae8407091e03720aec401087e0ebc1dc842a81bb00243ff8239046a001c408829b0512071401f8265045a1bac10c870b02ba023c04383b3076e0d5c2b883850aa6091c06e44c18832309a046c5090a0e0232256c2f31e1d023621e8bcf081500f622f878b011a145441a8d05007a2ce400f85090a0e2d4c0bd865b16be137201ec273069a3a9435f836f1d2e1b341d981550336076c01e444595821752215c3b1106e1962046c78b011a117a1cbc26501f603ca1b8c4e709d210aa18ec4f309f210aa15ec01703ad0ab600b81f903ad0a0e386835883ef27e449480f9110906a6267817681cf0ab449880f7111502360468d0504e6190432d836f07660eb40c983af09960f2c23e817709f210ac49780e701fa2812073c2730352039c4fb41a98a1206a415e8283063a07da156c0fd01f6218a141c0e302ea07de13981f701ce222407c892e83ef09cc695845b0f0106a6205885f081d039e318842a811b1454284808d09e210fc232846308d23414139888903ee103407381a913ed07de00380090d321e320d4c4910351039e284840d04e62914497848f092213fc2568a0f141a274c151833705be3c3c4fd88d50c02046c67c408d811a3414139845109ce13ac26984d10856283c501855d0ad2282412b89c8811b1454292808d1a0a09cc0738283085612c425a84f309ee07dc00b837083ef142428382cb03ae07642cb81f703fa0c8c4034283888a0ab44fb8283125e005c07b8311821e2222156c5090a0e05f414b83210baa14f40e9428393ee0b2c4088115143a22240d4c6c10089039e13984450b5e14241448a450352092c2e780e709e60d2c1e583ac81cf0d34215892f1112282c50780e7098e0c443b7878f0c7a15544d34173864205f2046c5150a4a0d3400480e308020fec16586c1022a34141398a07125e222404680f713ed023626085af0496173c5058a0f01ce0c443b7878f1e9e18f40b98555024e3a0201ec21d04e6007c28381d5107220d4284803d0562167443d8283011a095406f42838506101c25a842a807b087441c8507003e075c4c781d506361494151833f10ce1b141568539072e211406f808d096a282401e882890cf0da44ac855290bf12a421548598756101a422c44301222d044848b3c907310f41cc824e906b14242838447049e0ac429d83990bb2174c14e8ac1084a0ee4247842b080d205e0cc88cd0d912046284850703ae076429e85d90baa1114405c3230c65201e06f803f045a0232256c4ad0aa1200e1c68c2290030f8c1e547ff8a0e086c10b81d503b207ec4e989f48f2713441e5478b88be1e2c69a8d431a0a145413a801f0a0e1e4c38687b58d9a1ab43a3479384f2007c1ac8385049e10b41f9871f0b121e4c079800d03fa28423cac2750e8d1e4e2c4827901e61e360848c248f1734d423a8d2a8ef71c2c30b849b86b6126c1fa47678ece163a3bcc6cb0dd61d1e0cc81db13e20992397c71f0e523a84370c6ad10451b662ce86d1873a0ab40fe83c11482075c12b824b0aa51a660fe80508d2f0d3428285478e16151c08e445f88be10646a1467b8aaa352a31fc6bf0d9a18fa32ec4191a0d18fe0ef88f10b8229c2281ce970b31117e22f8d050c7e140c2aa85090a0e2ce46a384dd091e10941d888370cba0ee41e28f15087a2462281c63f069a141c752850506de1a2c38583b306b20ebc1d6838508fa121c1e08503167a024421e8381000a00641a38c27029e042407845038c7e0dbc1d9834d1d4a3a5c28a8b390a0624246a2463f8c7e190432dc5551a8d190628484dd091e0ec441b84d7079518fe1b783b3075e0eb424383cb07c60dbc1d983af08fa0d34282870b06b2064c695838d184a00342c8c5910115140e22385090a0e0ebc1d6842508fa121c1e080910bde174c5d485d88987120c1d7445f9a26341422f8d351a86141c28a84c307e60fd421684790b3a0ebc61283b303be09d418644c38e521ab42cc445f9a5634d424e85551a86117c6a382750a060ec441b84c30c7e0f2a281c4790906292c16685030436086432082510481151e23c85468c6312a425883ae8c53106459e46278832105469b45f9883234b22fac479075d179e30b85e586ce171e1de88aa8b8b28bc1ac445f88be35122e1c1df11e206fc2e0c21d0cb5)) (q (ReplayFast.packedGroup 6 0x2ed4300821707f2050c16a8137076220dc32480b704aa037c1208ae7007d0a1e1c38286894715cc35f445b84ea20721c3c19102de1454292891f1c9e106413c86e1103a1c343b186a108b60d6c1ac858f0b1a03cc21c843b070e128c19e485f84ea1e423d1c2750b21091e24a83b082df091c2898dab0a261e8c04583b301c6091c1ae885f174222ec492816f13161c1c73485131b3a311c148898290bf144c400c50f1b911e8e2898247050f247c6e042478a2624fc123808b86ba0ebc1d682870116121c0498800848f091c49f80e30f46252c492816f1bba316c48e868510bd252e123893f0a260d741a380e3069e0efc6b782731293016c4a5449992462072123c93f01c6247c1ae8949075e0eb424c848708fa091a4a4c7a30766262c385891d0e0e19f449f80e30a260d745d088bb124a05bc42f8c50927f1e8c48f8e15117f1b8449948718a12141c2f585d28f471e8c49f442984e60a44214416f90e205ba3d1c50f125a22fa0b7c3b107920ee4289850900121e8c125841d080e11a40b7493f927e25224a5c69d0b8201524a4c51306ba0d1c2878d83128f248c482494580b63a02123c007048d24fe287891f01c6392249cc3b3048a271a40ec6cb0dd62072499c38b0e2e1c34498c9c70492262a496c29108bf09cc22f492b883a101a42dc425091e0ecc42d49278c3e176471744af9a4624946ef408f800e0ee41d784af011d2496004888492470d3c531491f923e11d42f386eb176a0b34289826704ee389248fc4750bce24146d5491d83c21b2c36b81970b822a2a48ac8f911ad2426139850700121de2483cbaf0a1e2eda482c6eb0d96208a3afc6ad03b61d7c13348e983c223a2481c1d9057607522f3c4351db6179a47dce1d0a1e389237bc6f70dcd20ee168883a91f30d3c44148ed8a26144472b45f5946a1ca41d985f50c5523ae394862a91d30a440e048e7820e040a472c34f11b1237e14d81d88e8700243468ef90e85236600188d78e2e1ca42f24743815a1d0c08248cd877e271a442c9ab110922fe5f68df9110b141c11d85fd041e295405948278d9a1ab440e430d945e2b52143c8bb075a0ef4143830d0a1e1264442808b018e316c41383911c39126628783ad077a221404580c709320e344134499875a0ef4638838b138e0d3c73688cd132d0c36143834f007a126418688be904f271c387867f104d0c367128e1501c610946b78e290aaa0c3245fc4991b55228e2aa8dd0893322fc45188cd093231da466c55518da109463d4499800e126245fcc4711470e341d683bd138e1c3c33f808b018e209e084802c8e5f0424451428791760eb41de82870a1e209c4428dab117e38743978c5a917f38741c88c5a904f0a1c45d850f110a0ebc23c88bf071a209a465c23b042d22fe638838b104d221606b808a850f00f4143472f83ca271c1398884850f1cbc6d582871c491cbe1d78479117e0ebc23c872f0c5522fe3a783f50e3e3a1c1ac838d188d22ee1a38d2a916f0134025838503b60aa23c6c4150e5e18ac23c83af07661e341ad48978e423af43c5cef90d8f04940824347916e143c3c58d05068e138e68f8c1d07c709cc0f28199112e1b1a1a3c4e3116d04e614a8f4c80f7001c1d783ad01160f8c06f8347067204e403d45878432161c0eb478b8f163482442caa10e1d1e2e01e84e389c61e2c682485b87620ef451847919d4a157c419478b87661e2c4c5878d8e1a1b8636686e08f17143c69d45039d4a20cc7508e971045138e1d683af09962004045c00709c6022c04482fd0f150c361688e9e807b0024003885b01c600f406b84e30766145445a8107031a1e341d883c904960e84234804f03b607f4281830d1b6638d444f8e06861b36dc3c88e0d082a0c32281c427110a3704727889f150e376428186c8910b00e444287911176105471248bd84e6269a45dc43504e62812186c27306191e4613c84170f2122163a78039110a28fc6d6488584ee10d4502478d80120eac09f80be89c7001c1d78139011100f602e84e3007a346a271c85b01c6002402e88b9007a1e346918417086a2f1c39686170522138c686485b916e142406b88850a2a039445a818d10e20ec41e4885b049521c61d588709173017401e8d1c916f017401e8d20848f091c1e547858d5a1e12416c003105a1ca41fa48b58012001c54c488581ae001c1d7888500fd22ce24583ca8f2303cc3c88a8691630e344f248af882a0d622a1c38d0826150a456c38d115710542a141e981ae002400381e8914f0e344e348a58832393a451c38d178507a616781e9009d227e13c841901e62ef41ad48978cfa217a438c00910e1222e1c68c6a910b12bc04446478c8e187a438c0d7100e133c05f486788f615540d1416f82de0b3a403c009100d217e1c8884583ca2b2241ac43506cd0a1e20b83af08f20fd438f85891d42001c13c82869023048407a466f886a19ba3f0c009135600243f046618cc207b2403c0d71d2a200e05f832102f112fe20a84be8fc308ec3ff47938cd22f1a3c7c4150716150a3c6c05d007a33f23c5cf0f010a1e2a23ac41508e901ee787807b0f1712bc1d7410d821a0444239804e8f03021c04584b91e1d1dce11382188edf00fc78484fd08951c6621682b08da3007c36846fb849602441e083ac8d330ec41d684c90956125a33acd150826) (q (ReplayFast.packedGroup 6 0xec432e83ae948311041cd838088af178421b8702826f08ac5da83f9042e04dc22b4a3f851209ac4d34a3b91b6278251cc3c711b62d4a517c3ad09ee14040c5818f0c920eea0b7cb5302de05ea4d4c7290e1a26a2516c4150a0e00243858617135326a41ac4871878a0f044384a29886e0f6a513c2910ac928861d889fd075928761a68944942f049c1fb4a119b6a143c6dc4a0d8a5a065a4fbc507001227da505c6bb04d128162ec8a03863e2b024fec3ab0d8a29dc15849fb852a29fa4fcc39908820e024fbc631122d27c628380090c622f3c21149e193860f1c36284df056121c64ea8495090a18cc048844110e127561e283af049611044388ac1156a0b744e8c2b30291272620b83f493830c5c0bc49658a1225924dbc291133b39fc4a8499b9aae038c6df49938a12267a4c8cdab0a2238724c6c507095f002435f89a70d9a12ba4c2ce1501c635ba4bfc11701c925f675a88e892eb09d44134967822e3bca4b2c1a91dd20a5c310494988260f6a0c1c183030a03ba49fc59b01c622fa48fc13308f2101a476c96f01c622742898d88913b37040718d588f4723b43d1484f9bf2143c6fe46dd88321b72401c0f51003047c13347a3900237322cdc7a31c9116461a78a2c895f213c0aa40458d961bac2cd819a807b12bc02280e3007a16446b7805919851646257804501c600f42c885110a262274401805900b6337c645893304ee24943568aab196d200e01e804501c612bc2c88511193e360c02b89331006248a44ecce300b23622401c2910b2516462578591007a200c02c8cac9007011407185911ab1164e76986ad113912be022834f095e39fc375865f0b12164c071803d04ee09946618d6f02a2200c07744af8b26011448f8513007a33140718d7102a20d3c73f828712a612ba48fc5930b2236aa401c34f1d261a4407d80f711ee0bac0974593808a0d3c32f858912fa164c28880e3123e200c20c82771d62360a401c59312fa23b22c9c04512fa164c1a7865f0b12038c2c88dc91ab2143c6e68419127d164e2c889488acf200c060428782ca3a4c09a8691059a04bc10d8479050d01160228964870f05941c3404592ce25fc02b89750ace1bac36b80450b2625b24bfc97512fb0d3c001893292eb01144ba897b8a2239224bac591008a37024b8c05b193525be72785131b812076139834f103925b66f8896b924a34d24afc4d902f1253673f845a8b2325344af859101c60d3c6b780591cfe24124b4c8e903c21b3e3678ea102a925362c8894c92cf011401e8cd892cb011470a495f808a164470a492399e624946b248bf9b06143c6c447a38a1e393a13cc279117516463d1859108b609d41a786a10e1639fc45dc4190fff03d4032835a8f47011401e87ff0b2200f41a7845b1cfe327c49187a30322160c01c870b0d4209d420c80f506b6046408f83b30e2a0ebc10e83fd0432195c49747a3808a00f464389250f4632ca3ffc0e319b1164645f85910ffe16441a788bb04e6257c6c448bb808a038c72747ff808a0d3c3ff80e304e622ec4afc059103b39fc40e48bb8a1e360a3ffc50f1c911646022803d069e22ec48f850f19b6038c6508273011616443ff48bb8ace1b5c01e88e9117501161f7804492bb015c675494b80b2000a3c9c34f0f25179e2c486e482b7056c1798aa2827f144c2848495156a0b741d782290c8d011623a894b129a2554289842701ca144c21a88b10bce015c37584af082e09dc396866f178e099c1de871f059a0ec42c48219027e03cc0d58044929b00f4661494b88ea252c4a689558bce254e14889518dae1bac44e494d8e5e22c402b894c929f0114079494d9b2a249467e494b8e5e252601e8cac905b016c416493f84ee3ac2498c70f08f23a1c53783ae923f00f466f483b82ca20ea48eca3500060ecc39489b7075d239610b81a103a922ee4848cb6916310d447247ff9972249464647e180b239fa36ec6dd08b51cbe2f389048e0f20dc1dd46959d560992320c6eb04cd15ce24783b08acf0e2c76d870b12610d1e21d82950d290a1e1d8816f84620ef402a403d82de0a1c071803d04562ed405b821707f2023e04784ad08ad022e4a4805b02ca0ef4744869d07621ac410e847904320b34099403d82de022c1ae8347117600f449285671bba1e8c6d545679b5a377c2148c5c868f022c14380e302de0d740498641068e09dc6b789230dd6116c13382d11b610d1e143816f068d022e143816f011608ac04780e3176a12b410b83f908ae02de1158217011e038c5da84ad0c9209541fc8511000e249406b80b70762123c16f833705ee126610881ae81170a1c0b7808b0a290a8611980548117022c1d980e3069e0a8420c827706b61c3474386a50d5a1b8407980f504ce041c166821900fa22d424c811f0cbd12663978c2c85430a844968dcc868f038c1a38dcc8543022c1d980e306ba001c1508273093222ec01e892518a60e340848ad50e0e1c3433e86a50d9a00b4077819b018e053c10e80868933038c1a382a196fa356c1508d9e868f09cc24c8d8885430d741a780090fc21ffc1a3823105410e1e21d8104850f247c70a828704560e1c0478bb5095a192410b816f123e393c1fc851108ae249406b8e491be231b41c588b103c6159a22bc64904aa08ac00382410cb2115c57382f705010e1e00382870456) (ReplayFast.packedGroup 6 0x37140718d5c876b104c54042879422144c2888e3884f31b94338884882d3087455a4121882a07b437f870c82170c8c56040b79a0a144c6a14065859a09a2024cd9f0a1e366a022c0490216144c0228065007a0a4471e8e3301c6254c6bc86a10242106413b8eb11a5602dc667410b88b601160248169008a0194148810b11da29940908d0482d305a402441a585221e220b4c513008a0194148810b11da29940908d428217141c004834d083209dc3ba86e70dd61b9477c86a10e1639fc33880f501e6060c1ad83591176163c252810b070a0f4c32882ed076a0e0438e869b085a1af4332810502d20562099c22b0de62ed2090c34d00b6059453c8e93050e1aa407480fe821b1554729408f852219aa03dc39307b1012603d80e3007a012404785131bfa379c6b2841914ca29e4689408f809201ec0718045069a00f428485070012365c6a78b6d14ca2d4c67d83bd078a0f0453c805b02ca01544fb8e890cc60a1c11886b11df203a410d8101059a10b448f404980f6038c34b80490266248c289851101c60d342838009000e29940908b391a76350c1e283c102f627dc1728277083208e4047815b19162dec02c81510cc2235461281a5058204341ea41338266106413c82390126144c071834d14f2023c64f8057146a3a041d98555084a3632047c0e3011d04ce0228065026623b2024c69700f601144928d0500921064071804514f23562024c045124a038c032834d0a0e0024476805b02ca2a6454e8a79050e198c07680e91df229540808863085a01241c0469780f6038c01e845b0a2638f46bc841914f227c222dc045007a36da13cc50700122392047c22b011e2ed2099c34d0a0e016c0b2866314aa068402d8e930d22059410c8217059a08c409982eb00a904de13b89a682431444283800907060dfc1d68a2108ca0f944da83a880f709e4090804500ca01ec6cc851314ca343c02b805b196604dc6b1407b84f20484022806512de25b402b807b0b062494072813719b101ee2c189250a0e00245b9803900f62d4c0bd8021078a0f0411c823501be109c20c827702fa20a404a892e80f7141c004807b188909e60328df104f20484032896d069a197c74385891cfe1bac3318507001210641ac838507020dfc21683bd0e8609dc13280f701e509e6032804512dd0486032894e80f71b6428a4045808a09d434b804500f625ac22d86a104ea160c0c88507001209e401c893f0dba10641c280f50702048420083fb140d09e61a6804500f621c413c407b808a09d434b896b008a25d43868507001201ec13c86dd08320e141ad8381076610041d74279808a116c35089750e1a09d42c1819100ca0d3400480070dba10641c280f3020e04244a68279117224946268ab7196501ee1a68093129a015c52780e300f63592527c45b0d4209d42c181910a2a160c0328507001237c436c841912d231b24b5c04504ea25ac34b834d10e227c24b5c065007a253c0718d7892d30424079493f869a253245cc8b9190d21c602d894c80f706442c1851512ea1c342838009193e1b6403d83b308320d6a34bc2910e36087410c8217059a08c4757408b87262b22022c697011621c4022805b12d22994551404585220d3473f8273008921c601e896912fd022e34b8a67011621c45328d1290e31a5c49f8a6701160d34492887100b22ce4645896b0cb6293c48c4aa39a76143c6a14aa181220cd420f8406908b0e4c4224a9d8a0e002454b4a99831205d411c817a952f0bdc160827c94ab00240eb81d505122952543c4470705299e34b808b13e300f46f389251a55022e1a68273011525fe71b850f1c7924fe4bf86978d2e01944b4893e931b39a451349198012141c1c1887b0a120f1448c496b84e6263234bc69712d627560718d6492d701946f846978d2e0194292893e8d2f25ac4ea89f1069a1a5c02b834d0a12141c004827301ca327c5ae8b53131a0f041e285551b1a2464527c43d14c127c65328cf293ab00f46bc496b80ca038c438896b00ca024c02b89f101c60644032834d0a0e002428a8273131a15545ee8cd902f6394c5a9823914c213d416e8495078a05f42788b5b13aa2d7a4f8c0e3129f00f4719490985121cc2438c34d0d2f39fc484406590e21a5c20a894f149e1a9403283ef13e20392516c495075d27c65328513069a04fc09b8ce7145a0f324a7c697082a2994289834d1a86299c48e8d8900ae04dc6714697807a144c71e803d08260fbc0728277072e1a5c1d98555075e12547204871950e21c44a749a587b61c2c4d2494f94ca1e346824065869a09dc1cb80f500ca2472438ca870f1a0fbc1a689f100122de42838b53078a1054049850901ca24745278a2d00ae1a9476986ad195a289c6ce817b047205f44a785250a2a141443888a30b2b2d7c2ca494f8f46160c13b8039129e09922cac4950b2901b62aa806c950f00f43c68db695031dec22d4a79869a016c0b28e93146a1a441d983af075a11e41de813314df21ac02a4a69882a17d2533c34d1106293a532c50714c7002451c45f580b60d3444185f494c3291424584830df50a5e14b81488da31b442ce4a5f80b60f6252dc13301fa09a252bc69102652956118834294a30ef405643978e4a0d6c38686a50d5a0e5a379c217059a26221b5c437052a1bcc1b54a4f8a0e293600489a8948b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145c29280f2813f0f1c04f40f38b5e1c7428685f50d9a1ab42ba84bf10462a24148894b01e610c44da8d4a951334641e38dec8a07068c2818e98912f3b4c3568897136a28e46d18a271a1528e61a68827110609d46a549b5803a28e244bcded1b7a1664722477b89122e62392c75d18fd1bde76d89388b2710cc149859311ad1b76394870d0826126a1e9cb11136a07c4544822515a50e5e23a83d30dba0fbc20a84bf01ca1dec24a83af07660e5c39284370dee390c2bb85948def01145e589531bcd049e21a82950252225c09581270dee27a244bc435112e0fda3c5c78b0e412b3e2d585a304d6177c1328f4b0b7919c66f5851b1c7512966f48e43086e0a5406e89f1059a02cc69644319b722f3459d8cd087a711d419e8ace847f0a7411f81d8830306040c280fe867b155452740f3882a09dc39683970eea10c437586e50d421c2c33880f501e60d642c684a507a60cf2569c309007d2b46386872909352b3e36e8e409577045c35688831a622934059851f059a27a472346db88661b6a4a5c34d1295247e28d891e8ca32cec669461188223a9474b878304ce19443084ab7940e34ba06ac57501a9293611d8ac314992a662fe820f13a61dfa531c9ad1b7519ce14a8672949b02cc2fe831305bd28be14a843713e1285e2aa8e40941f10542d244cd96ce13324fbc5551c8d1b761f786dc93c316943ae805b191d16562ca86b6923b15546c6484993c239fa3aec0590b4b0d3448e425f84be037a0b4c4d30bb500d607284af05221b7401a834d0b4a09cc3ae81688b4b1b7407284af052201146e0884913ee34d42d2810d078e091a4fbc05713ed26ee149845e8de71bcc10c47318f0a184a257c6dd1376039401a86dd069a12bc1398a0f145e209c39886bf043a155455a8df6941f09cc0728a0502d3394414a86bf0e6205a408644af8dba37c407286dd095e37024ddc5211be11cd639a89ba850710641414a09869a1f82500c2311d5927de5ee8dc116763362424c045069a001c4248e928dbb232436e46b58d9a1ad24f0c4370d46185c50b49bd80b60b4404746dd8f1a1b7238ec7290e1a290a36ec71d0dba3672479c82713511c7601a86dd0a422a64072871d1b9e105421b83f30e521ab44f482cd043608e410c829504ca09ac38f8e87008a143400488f30dea0d645af83b3070a0e04268844d02fa2f3c23383af0e6616042d382ff175904a621b82951d263c8c3548e97020a04a44f4464d852a3a0474c812b0c9926b614a843709c926762aa89ac8aaf28242ab8a0e92e715544f046dd8dba23264a9870b0c2e290a36ec0450dba148401a834d1bfe10dc20a84bd07e62324334493f80ae2672391c723026112f620a83c7097a270a36ec035008a0d3400480071472105449f80e51da612bc00188c90dba289c6a248c9972e344c59d8ab6895f002451c8035008a14344de83c5000e249417284af119205ec11c8b5f02fa1ccc2c0877d17320b5401f48c989de13f422688c892db0a4c2b2496b9ce6159249fc41514990d0e0b2834290933a5c4b985c88dbb10dc1f9829113ed19ae08481028a0704ac74044af8012001c5004035808a1474778893f021a24fc28e834d006a12bc2818848895f00d449f86dc806b147449f8035069a12bc6e040358a3a24fc0038009008a24941a68c6d006a39241c98505157619aa49fc0450a3a3bc40048a63127e253c28686cd0d5a15d44b688230aaa25aa4b6c96d157b15547004ab780ae32da531c0450a3a3bc449f8a630012253c54c8045069a196c00180570aaa2ada257c273095d1b761a68045000e1b7255dc68503b62b224b5cdd312d6368a188c02102120c4254cc009153124fe28e893e8dbb1b746f84ab797fa374459d8ce694b70d341938e931e461ac474b8a5a955f155467c4aad8aaa3642555c4131351239628e88e48f2315543c84a9d904e1ca254cc273140a253a270c273082a138253cc4130345299e13b84e094af1c2c0f64a558a3a3bc2527c415093918ce26986329487105424d4a3f8dc2253a330c2950cc11cce16e84950e6602e2517c291052a37d250bca17120127c602d816513e23a4a35ac6b5032d284623d82d1140f016c0b28a571d25281635686cd00121d1a501ca050ba527de39087291cd21ab40e089d913b91d5e2ef875693e31aa408249e19d4a275e3b48a7e937b28bc5a949a588260daa032c28900c9037621b80dd13d124964da8924872f10541cb40358012001c01a496f8aea25ba479c41511e525be2f485a889bf236c1e384df138525b60228009000e0a444a78ed30d5a275a4b5c0090522253c3568774929f10544d4494d845606da1cbc277072d24fe20a800912470d344d285048b4b0114491416b8b5205ac2d2492f8b521694317842290933b04424403583e6247c0eb81b503662c34199850106820a044ed8035054524965888a4303e22a240eb81b504a20c6c160803e9247001c1a686dc923f26f40f981b5177206ca476c2c1006523962ec85d314060e0a36ecec10db922ee30f861911730c643214871896e0eea424c0091b32289c51c8d008e872cec11586008e3b00244d589e08dbb0a444d389d903811b6614989508d7b16ac2d182c50a6d1a6e31884068d2f100c286466b836a28fc0eb466585a2294a330c2911acd1946311826b0b55116e1488e8287ab) (ReplayFast.packedGroup 6 0x29a43c684a50bea142c28382bb0af60d342d28d2f165a33fc59d812900b232122d2c397003628dc11d80b31586085c16686110b4a10dc14a80dd0ce6104423c8acf075e20dc317860e8b4b36ec0088cd300b2283a252c2bb0af601242d284a5072e28dc05982cd0c4e105406e46279c8636ec20980110eba334a308c1170e4a0b7c0cf8308894b15ec15d83b5094917d615d857b069a1e342fa8a990d8e33fc3768d308beb0aec2bd8049153216966978d29134a34b215dc57b0bea0d342d2801f0a3e0aea2d2c01f0f1a28ec28f84890b0602dc06a4489872e002c2d280590912104c4d486a50d5a09dc40145a587de189c2d240f18d1603c22fac57b0246283c02d8d2a8247147c00d823b1356237c091457b8af617d425e878a8beb379c2bdc57b00920e5c1a685030bea0d3428182910cca141c4da8611136e19d43794665869a140c1cb86110cca1b941668219136e19d602d80591a1208ac6474665852200744e1800b136e1bcc02c808319c918461a68503052201241cb8665136e1bcc02d821d0c2234fa332c2910cca01644db4665803a270c00586f301060874670861183c2291a2fac34d052226dc379805b00b234bc6698665045636ea2bdc6110a3a19d44da877b0af636742898d130bea104c6fe46758ef6184428e8117069a26d42868ef10aea19d420987710bea219c544477b8c2215ec148851d069a26d44db86f300b60164682822b191518466f382910af60d344db86f300b236dc1158cce8af715ec3bd86110a0e26d43c5ca0f00b6344a308c2910a0e01241a689b5136e016c69d88e903c21b545238e97141515ee308857b0cf61dee6f38049072e0d344db805b00b234ac332c2910ef609a41668219043608741188a47150a077c332477b85221b9c0de8e6911d2199666686b318c5184633285750c2219ee28e850c8c2319942ba834d0cf637b423d82d10aaa1844433467b869a0a444708e408ccb1dec28e834d076a26d433a8665136e016c33d4665869a199451c86be8ccb0d34332477b80920ed46f48e451c720a44168897c8da300443a146c788f60b443398ab68ceb380c5088d148ce3006c44246518dc2235a326c34d08e91726124835688eb10d414888d70d561ab400186c704d1012623a8048850f252c46b41c18a22247a024c049086e0a541a689f103820a1c28d8a3b0b92143c785865b0c9917260e082871476012428d84e1869a10dc14a89f1003e0e5c005812900b2122420980dd13520494355810489130fbc64680111a0e189c13988f282df146c36840498092070428d8287147612242878f0b003e0e5c1a6800b09362844604816e8937353423d82d114b60164647801109c23422244c2870382007c28d8049069a12242fa8413180205ba244c51b136a35245a08413047e05ec4f08d0909122ed215ec51b03fa0af2143c1c10092045c1a68287086e0a544f884e50b92146c486849a8b930d3421b82950252129420980dd0f160fca252c1b9069a1054252449b949a34c20e0c1c10092126c28c850f069a3c2c2e48437052a13944f88503136a34622e4c50f0a323c2c1a685c91c0a11ec1688a07136a345a2e4c2910a1e1464785834d136a1944216859d0ce219d420a85c88dcb0d34047877b00b62d046848b3b191d19d60de8269059a0b4410c8d4d043a016c55441bd83be1b9c3728e691d4206f42e088f08ce331f44de8c288ca313944f88d4c89370d3414385031bcd0a1e0248e3e83830a1c0e0841300920d343288437052a03741f989f10e423be424d8519136a344a328c413076a172628c85f5136a34245a085111676278224dc5c912010a1e24d804903820ed41f7844f08260a9408b834d050e10dc14a80dd0dea0b341d983af091628ac49e85c9824a04a2143c04917a236ec288875d0ca1070602481c10a320d344da8287086e0a544f88d150a07212436c443191c621ac4f4428794d235220e0c0490a4a0d347218de903820a1c09480590861070614a8437072e0d34094884913e2016436b8d2d19a2070435981df18cd126e281851907de01242c0849b0a22143224dc5030a3226d433a849a8a070124292834d0b92104c3da85030ce237b416880dc8a070a4428189f7086e1cb23dac0490b920ed4392851107de1604286472594c636f22e4ce43135a3912079c34d03be1722024c04901e517be103800f03690aee441894e847f007c20982750f6a26a2091c20f047608fc51240499076090c2888517136a0aec024801f13f210542f740498af6145c09182bb0a2e26d428785110a4a0d342f78413150201222f7c5f51646298439242bb8a2e26d42878415112d048e27c8441073217bc2ec812313a60a7c2b882bb0aa52a066a1898d80b6263433148978bea2a046a1483b8a4a090c288883b082625fa41dc97f150236da3b8c3ef07620eb434c847907660dec1fa83850e3f1dc438f477b869a016404740f3907603cc28785110a2e045c1f7849b1576225c00f8517069a1dec2098d4b180a05ba55dce4508261dea44bc3c70d32027a24dc8970e521c3424d84131cc120ee20a88668ceb0d34168855514a611ec1f78867157619d4216805b107503ce20a80f29577104c1f78de9013e19d402d8a5a81e7219c079877b8a2e045c1a6871d149a17d455d86cd0d5a208c6858b45003e05ec165877a81e7)) (q (ReplayFast.packedGroup 6 0x34c27e83410a020d1419982a104120a7c04a8add04fe2db414888db074a2dc41c6882a812b0d0419d827d06820ccc14f8397069a06240c5809515d22b7c071827305222b6c34e89290232234204ac34106660a7c1a2820909fa13bc0c4818d014e042444f82a901c60db45c98b9b012a09cc40688db08a2039a1b6c18b031a077c478885310ea1b2c385891085530e5c5c7803511010a860c78189137e09fc0c78189137e06e410e839709fa0d0419d8501031a0254071827d15d212bc5e0810904e60e941c68886812b0d341a0818903160cec0c6809515ae2c7c13e810904e61a74431811910a902561a68341031e062419d818d04fa0a8456d810904e61ff434e809510c50a861a6805b0e0909fe1cb834d068206240c5833b031a2b745b98b2301c609f45a4810911060594431870d12222142069c3970012001c0c78189031a01340258605070a2dcc0718b4901a626fc52f8b2281a7076c1c28341068a082c5b6839d09da0a445b882a101a500a628084f70c5a08741d98189031600a413f80230762051c10a82cd069a063c0c4836d000a003405e874d05521d341a0833b068a0ccc5918b4915fe05940a8813486db13bc280800b1cf200641e542bb869a106451a427f805208741d980af04fe0aa61a6818f031a0f6432f83851d421cf402942a1887610d45c0857d16e509fe28084f70c5a2de20cbc2990876054a014c50109ee18b419d8345005208ba053c39310060aa2014c27f075602bc28084f70c5a08741d9808300160a8400f801d0052029c56f8adb12c2232457440a78016007c1a680a71cfa1d144788b4b1726258428c82bb171d029e5b68b4912c223245b94029868a0d0410480af08f20d341b680291646281c0b282cd07b23a2410d8ee50462029c01280271dd500a61a6818f031206341ec865f1d4223c40cb8b25004e00a40b287fa86db02bc1a6883a854302bc1a6821d031e06241b689bf10760a84420834d155121061cf8b7090771c1456e43779cfe1a7436b826103850db60578479069a0db456b8ae506ee2b6c50382cd077e268410d437792c22ba421a854286db02bc1ec838d17910a861cf8b8a84ff06240c581470a0213dc316834d043a0ecc27783b11076020c005886704fe2b5c56d83cb077a007c1508ade84ff0ecc0c4818b028e219c1d88023067614041a2833310d615c416f83450682002c00f820906ea0ddc1b683bd07662b14442827f169601245c7427f8016007c1a683b304fe210421482a1164521065a48b590726210213fc34106660a7c406827f08522d2213fc341067609fc0c4818d01ce225c1398b22912f0d34150488586820ccc14f834d09fa225c442890d124122161a6888507262cd41508b58912f2c945a58b8f145e2e7a435c4ef0a020f2a433c3b1077a063c0c488db137e2bbc433886a910b21044158299170121ae4bb8b8a90cf219c4bb8b7090cf077c1488a469077140427b862d06760d14117480383ca078c5b647b587660f623c9cbe715d60e345e2470988f20b340114605831e063445b45ef8e1a1c2438586ad0d26141413386050b1d0b1e28885ee822b0b1c08a478b88de043a3c1c4b509591a3e34783648a6f17dc29b846d08151dfe0eb825303b11dee234846f081511962328e668ee306740d085aa8ea30a7c09182a28e6708940ff81b289c314842704725891e188220fc41f0cc9130615c84c08c27105c533417182e218e4309408b9306078c78f808a83ef146428640e781ce07da37dc9170795118e318846284af0f8412b46138c261e0c3a846ed801a19e2372c6c71bb2105c6ef46c7883210546f94675892e12ac1d64673817a257c060422385c2088a157c01b03a1088e15782228ccb15e4206465184ca1b9c73680ea8c9b11c42f946278a160ebc206840f0962118e231842a8b2b16541234611906e183e25c83ba8bfb14642fac51d1b9516f639982468b4b15fc55043d3802e0f4a2cec919158915ee1a78e7e8a870d447914363869e0d8a1c4c57f0711138600b892489bb15fc26e432b867e0caa262c5250989129628e8a40893714644fc40db802e036a167c015059d122628c859c809f003406b8015009d0aee1d883ad08f20ecc15d40b7816e123452242bb869a3c8c1ec842d070a0dea143c3990509049e1668163029902de52284850df5012605b878f05760a1c00d8017069a02dc093849b0092122402d8d3f1846147c2a18b7f1a7912261a680b7086a2362143c49b072e002c008834d016e049c15d843500920a1c53480b700921224644428782460a1c670449b85760d3405b8127086a012424d89150f1a340a24dc1230ca2372a15dc0b70f1e02dc32680490576126c21a84a5189e005448a8d10894b22b405b449b816e193402483970016004465a8489882a01643c942bb816e1e3c05b8435009219343288d9a841f17f410780b302460c4c3bf423f869a2632094c983135e07b205bc57b057604a41a680b71106007c290894e816f007c2908397136a002c11f84890b06126c25280b71e15129614a843709ca0e5c0058d0b00221c744a58c9089373424376849a847f148400f823f094a13842d28415052a10dc4d480dd07e62a4c36682cd0e4208643b2821d141a16f22d2c295086e139429089b5009235045518f0a89c314844da84e0894b14844da8d448253) (ReplayFast.packedGroup 6 0x227c5b08217074e124c1d4844916b1124e19d8333158e0b7a061c0af004a2ecc014834d0766016402d82a1037a180408c84c701862b5c26283b1042e04243588b35077a08c444f8b2d0a322cf4486880d0925030e057802306760ccc0614345976600941d981090d62227c5e642a189ee14041dd8025854200945168b4f068a2ca41d78425075a11e45d583bd06a218ea1a2c0250542236c1d683af084a2e9c1de84790eaa2eaa096ce930d2204b2012c2a1145a0ebc1d6802508f202bc24783bd068a2cc40248b1e868b0d3431d80030e520ccc19d8341068a18ac4ef463b94de281a096c165025a1c2418245339782046c5a844c796462b7446d86b116e1124e5a2806d1681114e0b286390f850e9e1a2833311b60902182c165118e3a22150c18903160a845d983a7059a008c1828144874f0a8408d8bb3075e02bc23c83a708430d34334862a874f2ecc1d78389815e0d340478b8f1cfe1bac4f4826717ca147c1b6c27704e62f845bf8b72860b02bc0718397054e2fa2170c63914790a860c7818906760ccc16f802308f20eb410d83bd04620a845a78bbf05a20d2459489bf1e362e1a150c33306760b7c011821b046202bc153834d075a0ef40c7818916d2015415042a7869a29b2150cb45137e116c5d14089831e062c04441bd801a06f439e429f80ae200a0dfc0590575022604481bd8052180208dc0e30922131a08cc18b031e1922061c02505bd02fe10e8714814f190c4cf4095812a0552034c341031e0d140c6821104160064007804c804b236c0348025002a063c0c489bf09fa0d042808345031a242a034c069004a005446d84fd09de15fc06180d10a2e001c2288ac480d30d040c78189137e0ccc14f8025002a236c42383bd09fa0cec1a2818d0ede029c283850b01a2003c13e811900a614d44978069017d0466012801511b6029c28580d106820cec007827d0a0e063c0c480bd0462211c1de89bf09fa0e14299892f017e017c148821d0dd22252068c18f031a0134276804a818700940c7818d084a2a3440988b50d65029e06180e5014d030e16e84950045029e46d890d031e06240128847077a26fc05380bf97162e1c363866f171d01a614880e700d223241b640a7804a1acc22c8345067608bc02f402591b6009204ec6cf1515017e14886f2804b017c0de80c3031e06244df8341068a02fc1c680a7170e2e341048b6f03be0e340c78189137e2e1c1a0833b068a0ccc04e86e701a21dbc5d584350049034628b838d07222a345c689070b322dba053c0a7017d02760c781891cd21ce40df83bd013900960c7818d103e009443e40bf817e06f4061818f031226fc1a0833301a2046414f827e823302fc27e84ef068206240c58333085a112c249829f06820d14108818f03160e9c43c87050c920a445a58b0300b20a82068c0bf01a209fc1a0805f09de13f42258b8d101a0d140c78189137e082428b8a8d085a02fc0de834f0a0213dc2b883650aa61c5c1828993015e000a068c18f031226fc1a08333053d02fe27e85010749017e0de818f031226fc27e84ef08a2017c36b86eb0ed602fc1488295173d02fe2fd818f031226fc1a08333054e024c0c58269059a086c11881c3173e10ec2df8265127a237431d82e10236034202fc18f031226fc0618edb071210841b38365077a02fc004834f0682063c0c4818b068a0634229885d004a009c437887d041239fc32480af00be04642638afc884310ec1488b9e87133b6c0c78189137e0d0419982a70712063c0c68831112200941b243899db6063c0c489bf06820ccc153834f09de062c0698493101e20144e383bd017e10841c4480f88762d8a402c34f0312062c0c6880510ae2194404c1191cfd20161a7818f0312062c0128e7f100a046440741bd8186063c0c489bf09de0d041998b8b053e0a444048023059a0b745a881bd17a227a476486eb046202f41c48bc106a221220decb8b052206f405383a69013030c05788090dae2f8c5d34809815e063c0c489bf17160a4427e84ef13062f140de845117a2238c21882310dd602f473f800906a22b145e041bd85222e3440481bd16e120265c6880d16e216645e640c39012123c0c78189137e2b7c148880900460b3413486e71cda39a40618ae5003a262405e40c3831e06240e18231017a030c00483bd134625e2404c18f031226fc56f8ae91012008c166829104d21ab446d8ae5086a235a404c47915d2063c0c489bf15be236c572882f11b62b9421a818f031226fc56f8479043608c41488a589007087434e47fd8cfe197a021c05d09fa140402145c191f21c5c4664361877a0d82055c0ab0b8201ba3a6c34f1ce606fa39ec18f0316003404447058e0a200c5c9470583be078c5ba46b189fa14041ae8704826304c43588e888e0b0e9440443a789fa0d042808345074e0844415460584e6205a263c1890316051a150c34f054112be1df88f6884302bc73f436d84e62dba034cbab09fa0d040c7818b067613dc0c68be108420a043ba827708321bac46a882911121c2c1ad835900d20e140128b0b15d2003402642a98a423c2a150c003098d09fe0c4818d04fe223443480fd113509fe13f8a1f01f224da13fc0fb01ee256a069c43508762f92053c0a70f262e9a053c793175e0e44570409597c61b2a014c3b30a0213dc3168029043a))) (q (q (ReplayFast.packedGroup 6 0x38c253450188d614022f4c51b1521129600c84a487db17a42ba850f0b460bec4b7425f8bb2134c2ea404787da011c12f4813852a378212ac2551699203e4078deb086a37d2407c43708763792402c4d31171200e24583b08ff72d9c32147b5911e228407e886c8f2712ac26480908eef1c5462c81e118951dbe2658483078202423b3c51d088e0dea3aac76704cd1d3e4ab8704853b0a7414d803e8e631cc44f4469b803a147454341718aaa05c21a1c05b0685130628e857d088e143412d8a0305e611f434d42f3888e0f141e0851d01221304236838100120bca3a1c3e713b51cf62be840e8e4711ec3918bd28def0d341c585910dee14120ffc1ff035d1ce61c88a750e091cd600f80350015022e148808a845b0cdc11685b283ab007c29081d489ab0c8426a40fb81f203ec49d4715988236a40f18d948e2327ac0d8470987162792021c35100851c161a78504811b142404646338bb2175418c86328263016409846fb8a0e142c2d4417389b202ec0b9469f8d0201c20c2c4910811060e0c28187030600b433e869e8dd312c404846cf8cc63be4080402383ae06d40ea802303651ac677c88e68ca30a5432841d38a3e07bc14d81d2816308ac3a18217008a002c55a84f50f0202c412a865901be13cc787442b80ae10aa33dc059069e04c2334c007000a14742238335881e102c1c1887b099612a45e7809085df0bbc19a466584e61d1a13cc27704f227722f3c2650bce25a232ec0a50e2227a2179c57d081a102c23e843f0121073e0a6814705e62cda011c1cd039e008a324c521153518ee149898289ff0e4427f87448b9f173c01746298c520e2c4e54629909a35da313c14709b6052a2d9c219042e0b6416a85b28c4b3b6c38585c98b92271a30dc495168518064c5835707263182253c5090922129c20745b3846a00fa046c08d081d129e2848491068a1032192c48f08190bb6052843b0e261da44fd4179864a05e20acc4a705da05622d2c4f908ce093c1e5459f85be0c5410b459d859200fa2a1c2f10a670b6c01f44db862e05f20bcc4db02f1140625883e5012102261f4808881ef140407b887d01fa21da07bc0f701f2261a280c91b10c203ec489431b85de0c5401f40238636008a096c225025a06ba27ec247092a0b7405c44f785ca00fc16c818c88ab0d3c22a89c489df0a6421d8102898f01644ae44c58176086c56182de827304e44f444c188e20f7c04844bb8e9e369c20c8dc28927124c20a88a48927385420b8e2488c70b44714444b89961892224c521056221ec2658090885705441824421807a14321c4c5550c3507e637387210eed07d60fa81f9007d0c0625d83011e1d0db61c58354818300240604023804623b21a2c02308c50d06011842a8677008c313433580461302199c0230df50a1e0118286816f008c05b41c180460702174c02313f90a860118a20850b008c2d2427f8046298212dc0230b39092e01185b283d7008c12541bd804619720c7c02303d506360118b988317008c4124189804629da0bdc023168d04b60118b3e8237008c4fa411980462d4a069c02302f500ce011803281a3008c19a40af80460a12048c023012100fe011803e811b008c2838383099621ec205808d0b3d022603e825a80d339fc37589e880cf15fc20340638a1a0de4005404388aa20d2014c57d0cf5009622382b08047009428580230236045c5d984fd09de0d04280833300d2001c0048397023214cc22580670a2e034415183a515d20e3413f4025804a010c03180af07560a840128bb300520ecc27e8501037a18041d4800507b20dfc3c9406780c602bc011811b022e2ecc01283b3072e0464299806717b1018e011811b022e2ecc01283b30312062c0a383b1072e04641de853314622f62021c06909de008c08d84fd0086112c08b8bb30682062c27b8333031a0e5c299842300c60a8c0698be5052a237444880e91465018e0118bb3072e046c0038089161613dc27e8423004a00a41d9834103160cec406836d05022f8439a82bb0832018c46a40698046046c5d981890316051c0a282cd071206240c58023028e02bc23c84211765010e01180250312062c08c8147075601a41c280250312062c0118147015e010a08cc023023600d45d940698046046c5d9818903160dfc1bd83b1001210b423c80af028a0b342a1838880871ed45d940238086008c0128bb3069a0ecc28084f7077606f451a806915b60aec20a807b16c22d545ac80c38a1e15e40fb4069976613dc2808025077600a4021802307660f641a686631df228d43008007000a030c03d838511b62ecc084806902ca04643144069870a063c0c4818d02021fec21680270702093c775851900d1046620888db004a0ba459a86650a320eac1bf40c3804a0ecc0118bb30052140427b83bb069a06f402188db146a10443318ef90c02001c56b82bb082a05940968af315d203a42bc8101085a102a021c023004a2ecc014834d076613f4277850109ee0eec02e81bd0c02046400380430f260d143588a350822105420c8ae901862bca1a2c00717660d3401283b309fa13bc5728b71068a28d4208841501862f021d3c1091d261a2c07740c3901a15e4228840a80cf0e2c1ec4023804a140427b83bb018602bc0118025176600a41d984fd0a0201740de860102322b6c0338b490212) (ReplayFast.packedGroup 6 0x1140cc83bd00b6059414b86e70d1a0b2405642978eea0a542608e2683c30c6c10c416f808a037470a411d81ba011408b898481bb037412f80450a12141c0b781e1082e0dac14b86ad0eea0bf408e42978a0e142402281e10256105c13b884106a2097c39487630d7e0fcc2c68555085a177c14b8a031c5d07860f0835104be0114284850704c609cc50286bf05fb155414b8e2882df259c0b742cb80ae3a4a164c23101a5072612f81990466011451386d71ade0724420805b02ca29420f0c25f03320114164809d91f6098c6ee823303c20272164c25f0332011416487750dce39a42b28ddc859301142848507023a0a2420b82770256011428485070012155416487290ec627241f9858f0b1a11e421686230bbe16d41c185d91c5e0f1445d42c987de160c213841704ee04ac12f80450d9a1ab413382cd10820f04411821b0432264412885251e0a0904196832f06460a042ab411d8512105c13b8351023a1afc75283db08f21ab4349842d04ce163c2c682cd0c46181c2ef85b5124d0a7e1398abe84c7211c6d5425f94ca04aa0ccc0451a4105be0228d6e81bf12b427980de81bb0374095c045007a382a06ec16f01ba0da442040dd808a23ec13180090a0e0e0c022812b01ba06640b7839d0a1214ec276825f0732043c288850f0072038c13a871b043a0a7c15280e709b2270410c429f8a0e1424022812b01ba05bc29d84ed04be066445486e707de075411880450a0e00244c28343041e3482131c0090a0e0e0c09580dd02de142429d85d90ba60c7c12d8ac084bf0a2414882950c9226546f0416f81ba04ac0cc85110a1e00e407180450a0e00241c0837f085a10f422383bd02de043c12f827504c60a2414a82611e0235cc62f823102121e7c10780551a49098e06e812b03320114287850700120e04216844702de097c45486e71df201143358c5a84bf31747158109052a09cc36f416f8256141c0048381088e03740cc850f008a05bc130825f0c650986148881284bf141c0048381085a22a42ee860483331444287803901c6011401e85070012001c6d28dad1aa209dc12f8d9505221dd437386eb1df239a41308381085a111c0cc81031b5e3104083872713dd09863508399073a310408781090f3e03fc40480ee84bf011428785111b5a09dc0718d51007a369401c85090a0e00240b788391882043c084879f03320e0c1c083bd09da0754118805514ca33f20ccc109085a111c6d782950d4e1dd2095c0dd0a1e1444022812b1b5a09dc022812b01ba144413080090522365401e8da5052a36bc24d850f02de31041318dad082e00e421383108257098c1308291051203742878045007a04ac15e8dd71bbe122413a842d153a1b941f9412b84c6098414a829105120374022803d11f6382c13a8351008a142428380090256312c62f86491e021dfc10782cb0a7a08e460e85d504be00fc40584f514e60a7c608412b84ea143c2888045001204ac6f0849b0072109c37283108257209c3948351008a142428380090c923c043bf820f03b614f429f81fb047206643628381007e1b2c364842d09aa39fc74b83f704ce11e409582cd04320bf417f81490c3e11146b94263808a3852130c0451c2a098c06e8045007a0b2413086338a1e011401e8e0d091209cc302842d04ca17760ed86e70d6218f2164c0450592098a1f5c2350cb10b2647d827318b6105c2f3426184c2382a131c0dd0a1e14440228da704c631046d684bb04ee179a131c0450a1e14446d6803d1b4a098655c8488832b3a4c345896881bb065406e82cd0436011401e8e090a12234c07188411ada13045af82d10e4a388a0cac0dd059a0864022803d1c12142428382631a3e0b246b68851032a1b2c3648e7f1d2e015c1328cc105120a5442083c5052e02dc7108b83088217720cac21d033636a41158cc100ae1e240d28ddb043a0a24130864903b606840ca8da88593098c08b804501ba0b4471189651a3e059402d8507007a382400482cd0436086412883eb04622144164893500aa156474042c9843a09ac0d5869d1b51098e022803d14ca382206ec045007a382442880dd1bb60a4413186e71cd2289c5328d1e81bb011406e8e13007a3824283820f01a6347c11887911c42130401240dd808a00f47048a651a3e21041de85090a0e259c6b680dd1c42214413386e71cd2289c6ed863301a60a5c164884890a309dc1398e1f0a2636a23c8c045007a3824283800901ba35b44f4829506861b9a06ec04501c6384c06e841711f518ce022803d1c12034c5328d1f10820ef46d485090982234c4298d6d052e388c1398790859308c411a821510a219242d982c90c65214e46989a090a30a6c14e85b305ae35b4711847b0691213614e818e909308640c681a10536192214bca2d092a0b7455a862105660a5a420c507001221041bf48478a263892420c50700120e0c1d8818907590d4e1d883530cae02ca41dc1e314d520c62cf8218895311f4048444989522f3c224436d87160db44f68364905f07940cc430580b60c1222bc35108ad169623885a481630044058482b882e09e2096c33f0259140e1a8850288eb0d3c23a482986a22842412c34f1d49112600f8448819f146c06743258afe0c92270c00f09c1207e1898a1288cb0f7c2324733801e1cca40bc50f12dd19a62be8668894f)) (q (ReplayFast.packedGroup 6 0x201430c437f8f7e16143e04301852a1f943ef858b0fb503a618080e906fe0dac2bf8443088e123c1eac99f100a26021bfc351069a0dfc2bf8e1486ff0c04241837f0c320d4430f831f069a38521bfc483096e0eba180c30106fe15fc1ea847f0c3212dc21243d586fe15fc18080e9133e123c1bf430186a20d3c719824b007a0c04546439d82a21eaa074c0e9007a092c1b540e98aee143407483018b96134c3fd40e98aee0d341a7836b073a123c12583af0c32188401e80e307f60ec41dc8301151a0d041b9846708d205bc70785a9052a207c3d087df01d21eb21e7c1090f410e761b5848f075e0dac24785770c3218bc383437f869e0d4471943778ace038450d833113cd0dae1a683511c290d9e28c890c86c30eb43b783ae867718e419d835486bf0d347178e2d1a4e17840b287be86b30eb41d783c104b90d561a68d711c5a114c691433b8a4a17842f987f8863f111c40243118f4e17fc3d44307938612ac39d40ff8a42102c07f840e83c3146443d81e107010c16248833a853f1c7c1fa41df83be1dda14bc6d71565077e38a81df03ca376a12fc3b104bb121c254412180b20482108c29913de273c2df41ff88261bc41f841df83be1c520fcc1e30a5d07861cc809082b30c1c33b8158837709642ce419b8c6211ac0484033846e08f401981e0825f016c640411d801e08940ff410180b60ca207fc01f089103ce2aa8ce68157155466440a9807a003c33c408d807a023204dc0e3049502561198a270da629ea046c447011901c601e8a8280a723ec029819b053d014e14b88fb069a00f428388bf01e6014c4bf89b500322a0c551811903f20ef40a8865f0cc61a2434680ab01360152029c8bf01e60a5c0cd870d0e2e23ec1a6803d0a12014c55186b3002a07e40a88e930cbe1a443448071077a0d9c21680950cf611e41d7840f07661d242cd40958ce2213c14b87a311f60d34166821b043208c410e837680e30ec41d68479076604bc03881631331014e45f811d11f6066c38687170b920e140798297069a025408086630d1a3a4c35481db02ca015405481bb018e03fc0838052820323ec1a682971d261aa40cd870d077a0d7c1d883ad08f20ecc1ad8165060a03a4080411d91f60d3414b87a301e6213c32f8ea11d263a5c00b85070cc9026e118809b04360b3409a40f383361c3447d821101e6213c12e859b023a097c4bf411d8ce20474551425d8ce22a8c14b819b0e1a1c5c47d825d007a14241c6839f06b20bf61d98411075a0d8420540f384221e8c14b80f311f5025614b87a3012a23ea14bc19b0e1a1c5c47d803d0a0e0bf445f805b00b22a8c0fc89b50d6625fc14b821085fb066c47d829f894e1c742cd4297871a0d5c12488a684bf0e34457425d92fe047600f819b11f6141c08e894f0b35047647d834d007a129c04688bf085a0472108cc770a1e31c20cdc7a30d9a084410e8273033508463d18219059a0a7a0fccce30a1e337a0e4cedb0e1624e41aa4199838e0dec00e85190032055c108419787d21e4a0bac07d0b41054e17f88f48257144c1e7412587262c52082c25d1e09040e1e4809081d703ac0818da90a363652081c0eb025636940928153069e040c075896d020a33f20a9c15301d636ba0a9c0eb02a5049607581251b5e054e28b8da8824b1b5414987690dae3b6c769834f087602942df85630d7d040e0758103024a038c6a8410381d635440758da901d6145c6d7812b086e146c28b81531b2e0a4c285859512a236f435189fb02061d940fc41538a3603ac2c98d94824b369c075c50b02560e5c092899b0a2e146c1ea80eb1b6636646aa844f08760a6415285951b8e0bb431c83bd147a13341d840eb8a2e146c0718d531a9e19844a880e3072e145c1ea851b1a9e065c675843b0012001c76d86a3014a03ac3a984ef077a0e14616810707620144026840107fa11f4243853501b211dc04841258256372428d81250a2e373a092c3971b820a541a6850b02a6365c21d89f119f605d4375876b04d229fc2df82cd024a368a0bac43b1db61a8c50480eb0ea6040c651838502ea30fa0a9c2950012001c6db843b02a606644a986f31db61a8c50480a501d61d4c2778c7f077a0e1460d8107075a01f40264199869a0412092c6370e49041621d82950012254c4db8edb0d46029408283bd02c6049450080c482eb041c167416f883a10fc203415586a602cc1de82cd0cb904ae09581551b92146401e816f151a038c2d780090a1a26d420284030af20ec41d7848907020f141d983850732176c08788a302ea35446d88c411b5a0b4431c81090f523a6a0bac89d14be34120aac12b0bfa05540b7c0351b4d055601e800901c614344da8405080615f468483af070236bc6ae83b3070a297a095c3971b55027620b809c823b059402d81090d9d03761a885090a0e09dc20b81370a92243a056c291052a368204ec351105901163fe8030807b011412f8199007a027406e825f033202b402d8045130902b608e8273015a09cc0c8812b01ba097c0cc80450a0e002470a80e31ade0594069823902ea2a5c3d9411d807a011413140ad8a0e002473f869d0d961bac10e815503b6161a01ec25f0332011401e80ad023a375c13b8a2705221a5208ec0dd008a261408b80ad008a07246ee40ad808a00f4705811d008a35bc0b7825f1082) (ReplayFast.packedGroup 6 0x8cc69040e980020eb2068c2cd04320acc0a540b581a2019a053c50b013e17dc19b82c51739027e28586fb014e168a013c01d06f9000604f8001004e0dac2b98961016a086c56182df062603a43ea87b101fa1f42074c0270002027c05a836b12c215cc10d8ac305be0c4c07487ef0f6e03f43ee40e980020dac2b98961013e086c56182df16ce085c3a185690ac21fda05ac09f0002086c32b83b0813f06840ba8001004e0dac2b9834d0762121c405809f09f20f941f383e9076e0dec1be87670a32007409381570bee0fcc62c8d1f19820324074409f86d6009c00083b1090e0ac40ba896104ba03e434d809f003a141c28c837d08e60ddc2b382a5016a009c1a686d103be083407b40f986d6009c000834d076209742b98487101605d44b0811301f20dec1be87670a1614640ab8009024e15bc3bd853707e635b462c8e231a3e388408481650c7221ca07cc001004e0ac41a6836b0762121c4b0811304ba15cc40584ab02ea08c4143847108e606f416682190c5a077c10687c70f5e03e43ce41bd869a06f47648ddc837b0d3414485d704c102d605a811282eb000401381750342066600c837c82eb00041b5834d069e0f94705839b04bd049e129819881d31e5c3cc855d0f35029e17d85b0801b103c204857906e100060d083ab06d6009c00085fb078a003407484f1014e14742be82f31405029e09384f102ea078441c8009081211b423780a682eb17ec2ed8127069a31647108639052a1f9c152824f08e604243d441278bf60d34244839b094a388412785db0c720a5415287e681d300341d5836b000217ec1e383c5069a0f740138091096e12c4204840701c615f42bc81770bb603a42448d1f1ada17cc0938e1e81d3043c0748109069a316a074c3110f4900361b583c507560f740138525001a03a404883a90962102420380090a160e02074c00d07560dac00083dd004e05d4074418984ee0a442f341758bf60f1c1e2818902ea11b423780a70a3a15f450140a78bf60d342ed82a5014e378462f8291079d029e31c80a70fe616d43f3417589e214942fd8409080e0024071850b0afa15e40bb83810bb60a94326855102ea0d542f080a6831313c42fd83c7078a148400f85a50666102420380e30afa15e40bb85db0aa205d431c83550bc21fe20bac34d1c5635cc093c16506fd03a61a683c71a4100361e3834d1a4203a411880d301d208c4013836b075600042fd83c7078a0f745c184c1042e086c0ba84db001a02442588409080e038c2bc85fb067608cc6ff400d803213c41cd83bb07020034285883f009903a6013836b075600041e383c5024e006429283dd172203a4278839b094a0eec1c082a5001a142c203846d08de0624026817504a903a61ee8091096203a2093c3ab06d6009c00083c7078a093c280839b01d3102420380e30afa15e42fd85db02ee0d3419d8e26814f1fe43f885b70fc500061e383c5069a0eac1ee83bd004e03a41b580a7037a349c0008de30a42007c41c85a5179e388c204840701c615f42bc8d7502ee0d7a000c34d000202541488d750cce3b240718126837b13c4033846b08da107412d8a8d0a3a15fc0b382a503ee15bc0c48b5f133d06261a687d30faa1f643e887d70a4e16d471040a789e20f1c1e283ab046206242bf825b00ce2a3420e851d04360b6c05341899a4e08c411980d31bc503a60de802707560f141ee8091097212c4074836a82d300f428640e9878e0f141a6840900ce038c6938cc91aea05dc1ce406387ca0e8a013c34d01d238a41a8834f1c1638542238e270c7205a40e287cf0e861fdc03187cd004e008410487ed03120da41d84209869a0d3c295824d07ae1d6c3618394804f07141a8834d069e382c0748e15088e05a47148e270c721f3c03187cd088610f40f58cc318b602243cd80c9004e348426f87ec838b0d341a8821d0342086410b83151c2a111c1518e26827318e409c41a1869a0d3c705419781c60c12031c34f069a382c1a88063069a111c70a406380c6065c1a6834f1c1e0f041a880e902d23864221843d06b208441f383e9034200742b341a1869a35cc69286c102ca1edc3e1855d0f79065e0748351069a0d3c0318e0f02d23864221843d1c5e024412e835904220bd418386c11ae634940b287bb0f8217fc3e1406381d20d341a8834f032e38440318e1a833b25644b183ac832f0d341a88e15038a018e221843d06b208440ce821b0432094c15a83ff05d2065c1d581a10a0e0de428c80630ace067c0ab820a8343094c08c89b50a1a006412081a1065e082215ac19d0432086c10880e9087a0d6417a873b06820ec41a286c106e60ad41fe841f0c8a0c021fec03d0d2d067610880e9087a0d6417a844303d627041fe82a3065a0cc4189859f045e06840cf819d00c60d041d8834506e61a5c180406387fe100403142a3887a0d64221821113820ff407482df06720cdc17b82a315850ff639d8197119d0a8e151821101d210f41ac82f504820ba41a08345060200f42018166860303a40b4841f06020d52108c43d06b2110c07184910e760d0425c8626838b03a40b481db069a0d3c21686390422375c0e282cd0271071610d81c5052a1f9a1bfc37f0f710e760b2839c87f71dac351866a87e70fcc3fa87eb0a561f2a1f9c3f30f8a149c3e443f38a5a14a43f443f18c3e)))) (q (q (q (ReplayFast.packedGroup 6 0x83618f84c90a42137413e803d0d72038c01e801f0a421434069811907fa15e42028231077a093c1d7805500da0e141d98d8f06ae1c2c10644dd863e1324290827d007a038c35c801f0a42034c08c8231077a01540368d72899309f407184c91abe135615084cd81a60ef421844c981c6363400f852100b60cb21c4c2990711130e1488388896b155420144818aaa0dc2192c55505a210aa18fc27f091e092c01e83b110fe109454684b303be019a12dc48f0afe148400f8167011a00f412d832507e215b418f447585a20b3a228c2330389011608480448897295c182443f9b46211462a44318462015220fc57d011a143210fc689069d03a610f80e8813f141c04f440d89d21692096c3390259101e264844a87a702a41e9436f807a153a1a3c57908a1033e28880ce865b09cc206420d84ea1de20f5c09101c6120420484b50c4d06fe208836e8057042401541a58866107a0bcc94b068105be20a8003135103de01e8a5481d73b4c3568430812b11e4035408b82ca0d1a03cc2751c4901364968079034a09fc12580e3009a02540df404d80f20694125892d007a2a340758525091e038c004800704fe15fc0dc81eb0a4610fc0b7840709ba013423781790b9a0834045848b01ed022e6d2808b1885025603c848f07620ef4125892d065a122c04a8cfc865b01e40d2827f125a0f5467f41a580f2123c496847504961cec07181a5037f354c2458d50834b01e42478475049600f454683af106e1cec0dc892d01d61494291832d076606fc2458ca51b5a016413b81a4837f329c6d281bf1b7111d62668079125a11d40718c9300f633aa259c4d106e60f2a245c57f10b6126a23ac24b00f324b403c8dc08293125451682470292054a13fc24b007a2a342bf8a55050a09fa03cc47500f228b412384950916052616e86b7156a02ec0428148891706e451683b9092a0b7435b830f0ee60902226ca2d0c36021455a407980f211346ac447582a601e46ac8153089b01e418cc78d1add054e24a82dd0d6e2ad40a984fd064618720b6c319133d01ee148837880f3130c03d81eb09d224b403c8475096501e608b83ef09a60f1c00e89c30ace01e474680350a0636ba03dc47507de130c49684b309a601ec39d848b09a60f1c4e1839b004e05b422644b38092369203dc92d09aa26d44e184a30766137c6d78caf189201ec25944df93860ecc251892d09be119c02c8cab181a1b643858b2689bf11a465244d5994e11a46dd44d38a3a26d21cdc39b015d09261248362899b24b425b83a2898724b426183d519f9130e4968a0f00b63412092c1e3024912de02c805b18fd12ce2fa8db4895b185c76d84330bc912a61c6862480f7016403d44a38a3226d224dc0eb0841013606b804c83d7126c1d683b1091607aa24dc3c901fa07ac2614489902227221b5c2870dd609d41b58e9c88ff016402d8c8888ef0a1c482447380b20e8a0b6c9c3060e05b21fac29107290fb61f683f488db016c233446b878a200a234c05908cd078602d81e088cf0a1c36c41df8c620eea07bc1df01ed09fe247827f09ba0ebc2748318850b142c2478451076220dc1b983c50509114621e892a865b142c0b783bb09ce18bc14285cb0c310c66321832d0632191a05ac17508a202d2221c29306f10c7e1928ac50afe123c0358443063d0f56119839d80b60e7218fc3d50966187c18f861888932a3401e824a85f70cec22482fa88c704dc6ad445b852604da229c31304e6157c19d44499d2e206a09dc3011cd204ea1b5c6bb06d507d611c81f4888b0a540f6442b852a0b3a20fca190e09103e2008d8e881b0a1c3bc440384e60cec1a08e970d9a1d1a151c295054510061a086cd06763a5c3ca43ff852204da1fdc2870c810fce18286170c550fb6524834480030004357404580020112165c0010595065600081948263000409843a780020e9a1e6c001079901a60008068871300041c443d7800210aa1e7c0010bdd0ede00087e0806f000401b43ab8002281a1d1c001136d0e76000845a834b00040d243958002128a1bfc00114a50de6000893e86ef00044b9408f8002023a1b8c001128904de000813686d7000434e43698002220a1afc0010e0501b6000806c86ab000441043518002198a1a7c0010cbd0d360008e88868b0004749434180021afa19dc0011d490c4e0008832862300043a0430580021412180c001132d000e000800280e7000403940558002015217dc0010ba104d6000813485e7000474d42cf80023a62162c00110bd0ad6000866111790a8e00088bc850f000473f413b80020a4c0e1823102763ae213ec01f0015095621b825484bf275c389425587f629fa0eac00103aa1924118828900da25cc1de8718849b10cc3a942118afa14443c3420b8a3e1082104c0010c7d07de2bc889883db00044d341e987da09f440b41e1800225aa0e2c1ed135e2aca0dec5130da106861d7883710e10136237846b009905d61ee86e882e30e441c98cbe82af00045384127902a053208ac4d70bb501fe2be840d068a1cf2027c0e303d2013c16784f109d20454237807f10b2201a07cc0011d0103a617f8bad075d00061b58001084a03a40d083bd0002064c1a680f91c5235bc1d784c108f2389c231817082270ce4120410385a2099a07ec3c3020503e60d08001138608c4069834d1bba) (ReplayFast.packedGroup 6 0x121c2b3804701b218b2046c03905260234048845f1145024609d803880d30a540f6875706bd00e614a8025011a28ec55e8038808f009400e83c712c2270c0ae80890acd00e601283c7136a258409b80391bf901062908a988073009400e83c70e760c1c1d68285090e159c1f4825d087a10741be8471013d00a61488474804b00e4014804101420094676808d018633e2014c041004a00a416883570186345a014c041004a00a40468d271a32353414986d902662824648402584b60094020825b003e14846a380a31a89010602080a1011a011c01c80691b26130c6b34069808201a4050808d008e00a414a80910aaa130c04b40a1805212440c980e3094e258441b86d1078a183c3134097811e08ac03c8c948123023401480910de62a9c11282cd043609041908d8d0922038c0a64091811a00a46b484910326038c25385ad12c20ecc3688c55078a32f431380570192053c34f832680d3011c0208039005201a46b98de1094e0a443688379198d01a6034804707123772034c047008200e404680291aea378c71784a705321b441bc8cc8808f010401c808d008e363400f85210146362a020c039008201a402d82a6811f085c10c83150226167a034c4d5054a023403483d51c0901a614a816500b6045c046808f0462015403483bd059a0ec41d68219090e06a43a18b83128215744a1408f84360b34034404189aa0a94046808f05a202440208de08123155431c82d1022e0594130873108f20ec41e2811502ee250a047cde308da38ba046c27f091e092c21283b110fe00f454683bb06e612c4033406d9c5201b471340258cd215f4223851d0052007c0e08025049e0234472887b09c210341d44047803e038c023407980ae03e2023c197008d01ae2908005099a0462023c49103260a8441b83c5012100a6014804700d6001c1258d0b018633ec29086691a12001c1258d0b0aaa001421582cd05a233ac0698119092205cc0a6406b808e00a43348007049601ac14883950aaa26ec6a6406b808e00a43348007049601ac68b8d4d0aaa1484047406b852a01ac2aa837703da0b3c216827505a201e4290819719d901e6003800507020e0c19a887b078a15e40cd818519e901ae003824b000a3464290811907820f1407385791a96196c2004047805201ac003824b008e0a444518394808f001c3348005015e373c2aa829500f20ddc21580f9085a0b3402b80471a9e328c10c860b0325011e31c824b0a42075412782b110f6011c1de83c5022a01b40cd80a1012e102440c8491035102be1258dd080d701ac014804d144e1b5474b859905221b5c35181810ed208cc1bc81e10cd2130c0578d9319d239942488168815f06e475682650de60b34137821d0436291c12881dd04820c0c16986ef0446193c32985ba8147034c08c8231077a01b2035c0290cd2001c002806b054a092c0518e050aaa03e402b805b1976359c05b8491032e10f45e7840881470a5405786390aaa0b3c07c82cd0432086c118825100da090405183210646250a057c00704963802048c62709720ccc048843d081101ae0148007000a148403580d10aaa02bc069811902e60f040df8491032603fc0a341bf800e0014290811907820f14073857901a608c41de80550cd2103a068c5210cd2001c00280d101a6046411883bd07820f1402a80e71b2615e424881931cca189c1b5808100ae33a20b4c347016d03462908007000a034408c83c1078a363424881930c4e03fe25c80810775039e07f843d06b20d2c04840d1852a1484002805b06a20b241a140af8aaa10ac0ea8341059a076c35a408f800a100a035c007049500e628e857d02d2023a014c20d063e00e40148cfb0186342a014c06b098602bc01e80e31a9e00a426e40af8aaa023c6d0829500f2353c0cb84a70a1a15e409b8d9e80f3016c168806880d736c46d1823300d6038c1ce8d5e80d7289c36a8e97047e357c248819300d6375406889e88073083418f8039007a038c03c8d47015e030e2aa83f4815f155467682d1085600a468b40798072083418f8079012b155422940799c02038c14881e11b1900e6106831f007201e42aa800b00320254189830106823a84734808f0b8603ac61440958aaa023c1518d1680f334640058019085230aa01cc20d018600e403c800b03260ecc248855507620dd40df840880f301e4047c51d088e15f403584c10816121c1d6837b144602ba03cc555143a0ad201cc08f00161244035820d054a129c0cb81930762143441b8375078a15e40f584090c4e11bc01c82b3042e05cc03c80e6811f030c106800b003215540478d61041230ba047c05b05a2023c03483ab012a3782061c20d063e0a0c06184910326065c253800b00d6006415283b10a1a0dd41e285790812189c3c5827300720acc07384db0431030e00580190186016c6b484291879030e00c834f06a20dac33f8e69144e380c061843f1bf50a0e6f18a270daa3a5c2cc8e2d0af20f546ba827d832e129c286420d8a420c7c10682831a1633f413e803d07fa059c1278579070a341c13b89e508320f3a141c31f041a09f41418555003e14842014283807a1484693827307fa059c1278579070a28141418d4a841b0c7c264820d0a4209f401e86b901c600f42aa84dd1aba0a540b3857908c5137602d82d100d2373a1abc5550855)) (q (ReplayFast.packedGroup 6 0x36ac01a894f03360da46ac40a3809a33ea040c027012228ec0f5804d09461cec4e18c3f1b3636540b4847907660e4c14f40798176073a038c0250019009e0218027004a36da01dc0250121009e0488081016e009c01d855500f201c41b88d0080e311ec05180fb0c260b446ca8dad046604c47648ca5052601c46d780c38a3a057a051c01919fa00d404688c118fd01e605b803b004e024404080190a42034c08c8231077a01e402a8d0080f30b4423d8349018500ee05b8dc7009236c2013c0b70122020403c83c70762134c51d869908f219d401384cf119e00ec73c80351b6236546d782d11d4e1e144ce4081810201e40518dc71a0212046aa40a3810201e405180ed016d03ee1b488ea81db20a4061c04919f902de03c8d588147357c68583690e3a36c2040c09100f200741e3873b080e19d203cc0810122374406185550146369c6808035150601e2051c08101223744061855501460cec1828a4901da02dc252816681db1c2c5218ca5006e33f2051c0a31b5600d454140a38aaa0a841de80d304620c444d9856b067629242908019014603b40d1862b0976077407f40ed86763a5c15083c101a608e429084790c1a17fc1d781a1059e099c1dd817f051212e432482ad0b66046c52e80ed11dd030e1e389c314761cec2698479091a0e6c0cc842d01f60fdc0618d988123010c6db408181023704085810f114605346ce84c30121059e1fa8169145236820a6cdb11192368a0a3c62b14920b2a087c9c3136a1cec26984a30a0e142c23c88a305ea0d0476986ad021e31146cc8dc50c7636fa087c1a3082212ec0b480ff13c616aa085c521003e28ec06982a1152e08c41de810f0542034c0858235047228ec00f8521016e08b4278840d179e00fc12b85b10b4e051c2c081670a2a0e640fd8552828f0a7422085d6821f004c39a8cfd03c23102048c3f519f5021641d80370dad02060218dbd1b66310c2aa8da5082a06a467f80811b2e08cc0e28db5010a11e43158a790e5236e407581be810b010c6cb8db31b4a0e5c1d783b1106e0f2c27384e909b2108c0a3814d039e021416682d9042e1bcc120829305e60cfc6dd81e91b7102060218db31b4a020423c809081f7185c1e64081808636cc6d28415072e0ebc1d8883707660f2c27384e909a213642118147039e021404082170016073437a810f01f61ed20d4c0431b66369462181a91192365a0dfc80d1b7506a66d98dbd024603446dd4169882a365207fc4151b5d035e1ae800c81170b441db86408087035c04580430916035c125804281af010c04580ff01ae228c0d4800101c6126c2be816883530ef41d683b1076610142c8849a81ff035c45180ff00860d740068301068239a46828369144e353a07fc8a301ae022c0d486ed01fe010c1ae800d06020d0473688a718360da461641a981ae06a445180f88353010c1ae800d041906061c686250799035e02188a301ae0fd46ce4101887627ea045c0430202026c6a8848f049601341d8803d1b2a0ef40c08daf02aa022c67e414981660b6411d8217067e09643a882ae8203010c0a4807f035236c467e8d510aaa04020d4c1490246010c451807f1ba23564168837f1b3901fe071849100fd05260a4835d008600340b4c16901fe0bb46e741699baa357c0df8d0a801b038c2488961106e0f2c268800c8293228c021814902d204ec6ea80291ab905a64b083bd02d105260a4804282730b4409c41499b3a035e00d80b30476083c10b8ac3032e146c16f832f06620c2418b8213045e02b606b89be808736ac02183971b81010e0218dc080f301e465440439b56010c0cd80491ab1010e0568dab114605240ff8042829323240d481490085088e18284130a8d083625b84c7192507fe1de83bf075a0ec41d984790b2229e4681880d1a0d05961d783b1106e2dac1e54149877a0efc1d683b11a1634241d984790aaa10cc2c881ff07ee1b6c6818d070e420b3428d850f1cda1d9410c824d0b721d0c60d85df108502b66e084351b56012446480ad0246353c0a48da30aaa230c4a4820c815b36ac024835d089e02b40cd816502aa3572056c0ad02aa0d4c6ea83bd0aaa010a106cd9b101a367a104c43b0532097c05241c3852a0e1a056c2a5015a10d446b8ed30d5a09a4166821b046208f40e186091b420b846d140c1801208ec05984fb017a030409e8317098907e61b48d4e83d701346cc41e1819232920eec58304c60352064c057019107562658597092d06fe1df808a8353368425688a30609066e2268152830b0f0c1734181809a2f2c6ca4139887604e20bbc38d060239b41b289ed0a7105a66d882ed1b5d05964648d4e81930324552835082630b44098415d877e28520a7c059068904ce02688a2826311ec0984115860a185c21a85c70085044e1828edb0e160db207fc3bf1a09039e02c80e681b30e3406c40e783c60e4418583630e9a1d2c2b081f881b3189418240d1852a0952061cdc505260dda057c18b043502860128df0813f148451f4097804a35fa048c55507e5023620a82d10e4500e62aa8178804b009400e80390a3a107a02fc151074d010637e803d0da100e601c8025003a0f1c4e1873b060e121c4b0856707d20eec03e805e807300e401280411bfd011e008894c807300e4149808d004a007437989b5078e270c39d8307032e) (ReplayFast.packedGroup 6 0x5320b6c419071617141de83ad076211f41dd831d07ce0f941ff855914f905a60af8e0a82cf15fc2478425106e06840ef8067089218642e583f082bf06e40ab811b07e9057607983f482af123c212883703be055a0acc7090e16254a03ac059043e01d20abc57f091e03ec03381a10c32172c29140f58a121b4206ec15901e9022668f8d1d1a46022406e8d2482a7000c386860107b2222c718414f99ca050c6c54129882a04a2085c62b1392042c706414d862616247588cce8287050c0a741499a3634a42258c1e80c3078c03041438d163ac20a0c33905e2126209ec9530952028a098c26b0356156a08dc5551c5104660d58830821f062c076c0ed042d02561a0875f02ad00be01780951905025e16e8096815f150c057410b886a0fda07fc22504021c4204dc09b021d00ce019821681db086c11282d9007d035e012873481970cac00640c181063662013c0270019004e009800c806b009401a40b583220032041c0830019029e28380a6813b13ac1dd40998ea631aa04ac05919dd024632d805701e501ae267817c801b01ac0068042809f09dc04e400d801a03b4035800d009e348407d851b10b634ea027c04f001a1e3469a404f801a3482018c51f053a005c0eb81f503b100be02d8057192d0036018806b005e0d74006804f08ee016c02b8c9f04e6209c4998d8303ee0302027c09108ed00c60358095009e00c40868452806300c405a409580d6025404c805b1afd026604c836b01f204347248ac71c9d026600189331c29025623b805b0631013e4828edb01ad00c62bb810a805f00bc07f80ec805f0254017804f0af209f2017c0ff08a601ac04a802f021a028c40685551cc638a439b815d071a24c2017c06b009e025423b858301460efc2aa8e5b00ae07941c88099138e087438787130b66086433f8ea10cda3a5c15582cd005e00c4417852f0a6209a40c380cb08c209bc32a82210dc63bec77e86f9051e178a07fc09501fe013a085c19b0416165204cc4ff0e8a07941c880990b9d03fe07f803d033503fe2bb80d50b29035e1df8834812b013c03580d7012902fe1c6896103260ef41d9830c812b03fc05f8095076a25d40868340812b02fc04a8e2881ff02fc035810b01fe1e34712410b98de1e3462e40ff9c2e060472a40bf809e02d60a98a2d0772091c24a84f505ba0c3c31a80b8813f0024125404f809e01ac04f8009016a306467789cd04e61e343288cf119ee092c2be8aaf02ed02d6004806b016a092c07640b588ee02d405f80ed8cb6114a05fcac701fe1e3469040b5823203b469a404f80d6027c4a3811b0012092c085857903ee013c13980b5017d013e1df835d095e0d8c21686290816013c617410b821604c405f8555058904c66b88c39155a036208dc3191afd04663978d36821703e41b58aac8177015c64f404f8822013a04fc095013e01ac05d8d47017f09cc02d8c3d077e35d43c684a9071a171420c8d810d96364441781f71b0d02ee40e806a813f027c03580bf021609cc1ae8d350a1602ea087ccf100b2321a085c0fb1a6903fe61083e31a6502fe04f8cf3013e01ac05f851f0f1a24142568d24817f0cb4076809f0f1a01ac05f8d2281db09cc20b890501b71a8430b8488817f2b1c271409f813e01ac06d80ff04e6146c285835d01da02ee125848f084a001c1d88837079612cc27384d700ce18843c182cd077602fc05d40ff81b6027c0358d7f01f715fc210824a81db30cc1f18d7c81b7251c035409f8e5e01ae00c8095013e01ac72040c18a3607f415e85e90dda036c11a803d06de15c428683a10a9615f44c740bb87d6085a05bc3b3048a032205ac55505f501861c986850e1600bc0308b26813f01ac04f40ad804a385204fc09f003e1484012810d0805027e00f809f003e148425a8e288147155463d4097892a28b4308814a811309dc380406b803201ac044803d012e123c5468425076220dc1d984b300ce1044370870d06b6382a04bc0891c160e5c7194089807a2f2c069823908d6190c01280e502fa16f2035c019011201ac00f80251a6a027c690406b8112007c005819b012e027c0358d6e812f066c00f800b00d6025a04dc05712e1024602d8d6e8113092c705878d1c65013e1398194804f048c009c02701060094009857f091e10941d88837079202d4278816c804f004c0418579004a123c1258425158e0ec441b83c9016a13c420e83bb00ce119402780268107004c041823b0d6e0392041c0130476085c05982db0d6e2b0c00d8a370c9619ca03ec5bf0eca0c0203bc38d04920e7a009c013018208ec56182170436006c113807705be0cbc4e98309062e02b478140778476085c10d813d028626fc03e83ae8027020c51b823b042e087456180b300320b640a4803f047601dc00989091599020e11d801b146e086c1078ac30a360b7c197833106120c5c39f40778476085c10d8077010626fc0a083ae810f021c17c878081030e443a7405580b215ea01dc68f0cd5006601d8018804f08ec10b80b305b6006c04d8425011219ca00cc027010202440268d9d009a028c06982a104620ef400c8da71a0200d40cd80551aa9006602680a31b5600d4541819b041a148400c816e81470f1c51d8d95097e3662040c0810122009c05b80a303d601346ca8169006a2b440cd81f8816f007c2908dc11a0a))) (q (q (ReplayFast.packedGroup 6 0x9401b805101563514728807b18f100a600a801d006a16b401c8025006e00a41b38cdf19ca336460a8293025100a600a8025007200740798028803b00e400a80371986018c2bb8595003a00bc1d1401d8aee16541b380250a260f1c00e873b138600cc1d9817f174a0df435e86150432087403a8d6e80c700e403f4051804a26d425189c3060e05fc1dd84f9014d00e603180158072005401b85130172019c7058ccf1c6610543ae8d788073255401c8051002a02e401b851300ce39442348d7e8073014400a80370a26019c01c405180a2005405c80370a26019c5c68085011a10543ae878f1b05023601b8d7f1c920e2c07385c118da00cc69a4085802a2e3402880370a26019c66c878f19bd014600a80370a26019c0424015812a0234028801501361b646678a091af1026e6bd89f702f2334a04ac037012a023404d80ab8db2185c385813b1486043204dc051002a38fa04ac1970255014602880950b26056204ac051002a2554728408d802a01fe08d813b1c4d01460ae8037002a04ac0cb805100fe1b640758a090eda04046c6407f806e04ac0cb84731b15014601b812b032e057400a80510db203ac1db876d020235d2028c0370256065c2398d72807333642c98ce480530c1409d870b0c2e290c66e4015805200547058e33067a390200ac029002a01fc0288e41007235e2028ce0b0053005401b880d0052026c04a80ab00a239246c1808d1cb502ae0b284791c92051c69d409b805202541c586f71156043204ac029010b255470a4029802a00dc406807f005211cc6c14029802a00a41c5862512a500a603f84731add00560798015197e3354182870b0c2e290c665807f0052326200ac03701e6203400a80851982293c66b408581e602541d983ad077a02aa00ac037013601fc01b80f3101a0ecc1d683bd19ce02b466083290302005404240ad81e602ae0008cc2813703cc4068cdf012b16446614015802a304a042c47f193901ee1198057082a032417583ec80c700dc28980c28067144c01940518aea014410b8219047a08dc16a803f04f617b47708bad034101462ba8513045201ec08740158aea144c007805d00f21ccc00a822901d2062c01f808504360c5c04a8111018a018c02883c902ea1dc204ac3ad075e11f407e40858aea17ac20e85a28067003c019407b84f617b40b540338e6601e40198229015d00ce01981b680f3080c4dc4067884a123c2bf8a8d106e068430f81df00ce18642e5880480bb1ccc007821704322cbc18d81b6806f06e401b801104561b441fc82170a0e01744da824113d604b202ec0370da200f4115821707f206e4042805d006e1b441158bb50a2200440dc807b00f2025471e8e250926151463b4095806e08ac3688bb503720044288807b00f2017410b82310279017601b822b042e08c45da82cd0022017404d841704ee099c04a83fb14961d5437586030d42036c06e409b806e08ac3688bb50372004428883f9042e00f4042807b00f208c42498e151c92071463640858d6609044f5811c80f70cdc17b814080f300f4253824b0b3d00de03c81b9006e01ec28884a3136202ac10e8ce31a8631dc11980b700e501ee01b8079004a393c2498e5719c638941cb8ad1097a16b43438d43024a31da01bc07900f626c428884a3006e105c042809b0dba03ac00180571a8a090c048849c8137105c0c48c5a810b105c6618c8b072e1b7402786ff093a327c04b809080f700dc03c809b015a02142d6803500f63482042c0ad04ee105c0a180850dba1274075800300ae02446798d45027e2952042ce1d1a42021462d40ad89a612f4713882b1c39026e03c80ad0b5a00f404d40ad80f200dc13b80ad082e337c6618c8b08a2305204dc079013600da056c4170e76134c25e8479198e1d8466040ab842e086418a824104a61c4204dc277082e02ac52a8cdf1056339201bc079004a03fc28884a301da02b401a8037021a090c04b809b1ca100de18280371a6903fe03c802504ee03b40568419006a16b407f810d012e050c6bf40ff8a7239241c98c6c81db009466c407981da38f44aa807881db01e407688c91c1502e616e8247092a1adc0d08165047a02e2076c83d00f1036e20b80da815703cc0d1834106761ab43498ce70a82099a03cc0ab026e393c108851101fe055c671819d00f203b402c84671cbd03b6556813b1b1d01e628880e30922065c0388079106e116456180ed040a152c2a685f1074904f671a8e4b1c2e04f4637407980f201c209ec4a9052d04de0558e4f02ce389471e8e571cc2155437b40798922064c03c89608157053405581370832144409e824304ee336472886d908ce1a8438587fe827b04341ff41378422055c09e8e3f1c820a4c2aa8136827b08440ab841904ee0ffc0af8143029e247407184590279053e20c8277028605a41d98193029e110c679416984ee10641ad82bb079e015c6a3415f82ae03ca055c14d0156385204dc09b08cd0566086813a8157382c10881570156389c71486d9076e35bc4b083bd041102ae055845b198d055e108857f091e109441b81a103be0fc4033414d829a39240ac8e370372055c20c827719be050c6c1807f03260ecc1ad870d079e03ac72e415982be38da0a6c14d02d2056471941699c2a05360b4841902da09dc13c8167083238fc03f8d79142e) (ReplayFast.packedGroup 6 0x23c001897a811f02243388513011e350c0578a691b1102be2898e4e811f02240548513000631b41c98493015d02260478089002a379a044c0d9016e022400a85130716023436381c881b302dc04480150a2637f428880031bdd02de00a85111bf2023c04480151bce02c601e85090716023405b8edb05fa0722044c0151ac2144c6fe80b10082378c16880888163023c00a8dd700d63762047c0151bba036401e85ad0a0e26d4058808e81b3005428389b50039023e115808e81af00cc6cb40cf95ea152a065c05b007103267368090818b0424078834480bf016402f40038006088a030c00300c1030e001849c8103000c04040bf8006036205ec003088901f6001807c8173000c0d240b78006044a05ac00302ed02be001853880d3000c03440ad800610aa055c00308a500060018000814f000c39c40a58006115a051c00303d9028600183da8137000c19d408980060bca03dc003059d01ae001811480cb000c1a0404b80b200e2021c14b00d60512018c0130086365a006c031009634d4006801f0a26350c2838aab0d5a007c006803d0016069c0d6864900ca0862025c003001a144c2888089067500c6001807b001a144c6a18511006234d40258d1b104a02265248693011100c617280310452212a025c003060a1c2c025407b801a02a400685131a86141c69a807b003e026c209809f8006248a04dc003001a144c6a185111a4a115c68f407b800600342898d430a220c14385804b1a36349403d8c1c8097104c54f85f9009501ee001851100f500160d981b1000a0b04140409583de0b040d8409180060c0203dc07b08a9007600e8038811b000c182408580061bda03dc38d0722347a01dc43b052a00ea03cc2950dbd01de00183f480e7086415b82ef0361014600183288097000c0a440498006230a01cc00301f100861c683911ad9005e36880268007012401b8003009600e40138049009a0cdc1728017004200441158bb50cb2037c3c040038072009c028883708f213e40248041009a000c1d68361077a01cc03d82311afe074c6c58ab11af101ce0288003075a0f8401c802707be033c02484f906c20104039805900ee382c5078e328007005c0108039004e01440248041106e0ecc1ee82e907ca0f9c067800300e6016403b8e0b097e054a03bc0590072009c41b847900960124020801700ee22c41eb8d1c80e7012c00b8ccf19be05c42e08c8a8007014401c83e7004e0f94067883705d20ecc02480411b0635fc0018c970f1e3262001c01700f201cc02b821d0006085c3868231164e01ec1df8e0a80a3012402883ad0762120c1dd4051809600e40138049009a07bc19b8041002e0ef404685070a22144c0828091031e240c028815b084e0afc118807b010a032469d8151092623fc462852911f9024601c801f0092012c028408d8072009c0248041009a2f2c1de804b03de005c02880d30c9208c4144807b010a01640648d3513fe3512042c04b191600e421880d280f7005c03c80c9193d01e60258cf280a322cc0b2404b8072009c024804d065e005c01086710476006c36886b706a606143394039809600e46ee404b8096012401c8df100820142025c017009200e40108397082a2b4400980190162025c65b894b1ac9012608d804b00722af4024891d002e01dc03c807a809700e455e80270236012c03c80910022035c50b407f838e06ba025c049123a005c05f88ad0219012600b804b004e046c024807700b6016432d80f30ce21b42024c049021a009450b40498092046a03cca3b142d012e55e8039802e10a400a8132802f005c01c80270da202a40254017802e00e603c807e802f005c041804b001f07c405483d3001e06d406582b904760aba00bc0790072021455e804b03e2005c0548b11001e0f4c78c80cb01660c2416f4079802a01e2042c02700ff00e455e407b80e2283c08640798aaa009c01c80790026368a03cc92d0031018e0a88059069e04d4344816300de031c05e404b814600e601c80270072013419b804100f6018c636800f015201e40258b2a80f700e40268b21015202c462d40638072018c01b801b002e01ec62d4063807201340f7832f00c619c451d823b0172074415c83530ce62cac0c240638072018c62d8397012e01ee01c8063009230da026c2e500cd00e6026805118a201ec16e8041007237c2020c09f0082059a01cc0391bb901ee0268bb502ce37c46ee8415072e12fc2d683bd0cde379a026c0150099019e0c682d70a65018e05483d30da2032a025c1f1001e005c14080cb05860ae45668e7900962dec12380e480c30c1430b8deb101e0a541af845713e607b42ef87591bd101460268013003100de5168495048e0b7435b8ab502e62742009c0130066048c05a40339bba004c01b803301ee06440cd80a1007301246b24037802600cc6f380370a2e203407d8dfd1bba0ed46f840379bce37e46ee885b0f1a37c2019cabd08a5004e0098452805332c402b8d0c802700cc0c8801300522af46f38df1091e0ec413983bd104e1c5c0528dfe806700940c880131be200a60c880130f1a377200ec01d19da015c64a401d80b204ba00ac037037a00e400a8025006e007401a85ad005200cc2bb83670b2a014436c8467141230dc0308d8280a3362c7288c7902423962019c029002a007401a85ad0072)) (q (ReplayFast.packedGroup 6 0x44115813100fd00261f78083000a002404686170ce2144c0b2847902150016000800907de020c172801700160014010800d146e006c465819f04520c2401f400587de020c00480530046001400b81ef003200b611d80b3055e00ae166828900f5008e002805302463482002c00107de020c00b80530012024c0178165004211e4242832f066e07bc0b0802301aa147c00281d3042a010a011c023007100a60f7851b019d008e02b8cbf0e6e331a005c3ef0106005c02980091796002c1078037005e0062005c3ef010601340048bcb002e003c02982e50a1616540178019065e006c11d800a8033059469284790172346a009c01b146e232c11d819f0612002e1a9867307860382004c3ef0106007c2908a3b0016045c01780091a41002e00083ef0106007c37e80130032025c0058014803328ec0178cee802b000400f86fd01a60a842908021066e02540b98215024d002e000801f0016034c11882a1077a000c0d380210c920a6c0364013803e1484004c415013d001e0298ddc800301dc00083970032001c0048de10a3a00f4009850d136a365407a8014801301dc00c8009000202946fe8295086e0e5c056807d005a026c2bb8a4907ee18346f14019800e00041f780830a42039401181ef00410026014802b003200240008397006a3882015c07700020fbc04180090066366a00cc077001200041cb8ddb0032000400483971c46001c14a8001086e00241cb803d05521cb470f401980020fbc0148019010500a603b800900020e5c6ed401980020a5421b84e5000e148401181ef001200041cb80211ad9001e00c8007001200041cb8e08800f01dc00c800107de00f401585af014a00a400380831bfa15dc0304007800200ac05280191c7a00a403b8019000e379c3be804c805b000421b803d01421044034402980520064720402b805601dc00c800107de020c06b402b80ee006401580351bcd00ae00c8e3e805300a400083ef01060064044803518ca034471f4029803201dc6f3402189ee0b540c6401980d60002004c001072e002403b8ddc802b00a401c400980020fbc00480070382020a000c0770002004c00a8019004200ac01680590012001c01381c101c600d4639803b005e34fa01dc0350012001c0e0803d047600ec0db8067008e087472e8ce105a2018a01dc0350012001c0e0803d04d6017c00b8ce0805b01640048007004e070401e8295087600b4135826500f21bac08483b70da2304a016c00908760a540038027038200f40338047005a0d5409c8c74805b055423f402b804e00b4044802b004e00ec14a8065017a01ec355826b059a0b440e18067016630aa01dc081011a0edc60b402d804e00ec135802c807700f400381b503b60122016c10900a2019435286ad100203ba010c0010026005400c802701c600f40038041004206d4135804b00b2011408483910076060c5b28065011a028c34386a50d5a3b6c145828d159200b44b480ef04ce224c4e381e707a212841718439085e117202cc089004d012e0048007004e07046c2843b0ca201e41c2810702122a3c61a40218012001c01381c101c607c40258c351b0a008401d404b804e07c40ed80e3008a012602d8aca808b30ec21d8049185d010600c802b806a009a011c03d0012001c01140198002004c0158019002a275401e80410da2012c607404193aa010401e805d0456029a020c041010a37e2020c9d5058e09ac103803d152a059c65b808b1c0100ae0008013002a038c0158041003235941c68cb7007a001c02c805f13b20112020c01500320e3401e8a9503b601ca015c0010026038c01e80071b2a35845c48b8500de32c411581b704d601d40d980c703b600ac3418e97020601046f1407581c6001c043406f8002004c00a803d000e016402f8151069a09ac13b826d04e2031434081b7036a37f4208821d03b615e43b8807500de01142d482ff093e03341c781bb08360c0c0e5872a810300f400b4015802a09ac07180250102006401a80671c7e39041928d78810300946f34015804a379c00c8089006a038c0128065011a028c35286ad052a099c6348d7b02120a1c08f80ee80030054148809d0002006200ac00101560302000c001002a37c2000c083000200d60048007007a0b9404881b715da0b9428f884c800300d47198083011202640408e19000202bc1de83528103026421d80490102315a04cc0350106002400381c11c263934718808901920262057c049000210ec1df8d38813310ec0248098806b00d470a40918a3e0242053c04b1961019e01e8007036e06d412c81ef00cd022601e8089001d027613980a2812308a4426408983e22a52039cac900b719f40484053882a030a027c2e5000607cc0ce80730a3607cc2a5817b15ea0632017c0030da200e402d80ba801b05940ea83ad0cea12ac04e4003807a144c04486710006014c0538041009a00340178e331ad6013c706402f803e1bf40178038801b141c68d800d003e0b02053c0530006022433880af014e346c012800c814f014c00181911c1635bc1318025009e3852029c003011202a43388053014e348203fc07f042d02be17b8118814f316c047c3bf014d014e2888e1d0007022405486710a2200f4284800300a602c469d80b5019630d2029c089000600943388d79019634aa001c08f00a6) (q (ReplayFast.packedGroup 3 0x1b44000801c8007129c001400b800a001c004808d004a379c62884a91bb900060008458801300146f88007800e009c172819d0012013c0148020801300240038017001a003c008820f032e002a008c0711a56023467980551915003e013809300e200ba006ce49004e00240038017001e003401080111a6a31b40478e328023009c0f7802c801b009c0038017005e34d4005c001004e003c17280128013001c0138025147600540178d34800f0004013800300420cdc0f78007003e0a8406986490dfa05cc0158126800f009c00184a7015214447198e15010a02fc635400580020fbc0038083000a019435680090dfa) (ReplayFast.packedGroup 0 0x3b8005000e00240128031001600240008071000a001c00580090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31647 : (runProg 6 (evenMask 217) (s31647,get4 s31647 0) p31647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h11 h25 h50 h51 h54 h55 h57 h69 h74 h75 h85 h89 h98 h101 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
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
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s31647 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4745,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1028,Z5624,Z1028,Z1028⟩,⟨Z2122,Z6702,Z2122,Z2122⟩,⟨Z3109,(R (R Z7626 u54 54) u118 118),Z3109,Z3109⟩⟩,⟨⟨Z291,Z4969,Z291,Z291⟩,⟨(R (R Z1356 u74 74) u89 89),Z5776,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2328,Z6888,Z2328,Z2328⟩,Z3352⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z5177,(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u96 Z1561 96),Z6048,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2485 112),Z7088,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3619⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5337,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1815 u97 97),Z6394,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2942 u89 89),Z7473,(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3869⟩⟩,⟨⟨⟨Z141,Z4812,Z141,Z141⟩,⟨(R (R Z1119 u21 21) u54 54),Z5668,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R Z2183 u98 98),Z6741,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z3157 u117 117),(R Z7757 u98 98),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z314,Z5036,Z314,Z314⟩,⟨(R Z1408 u89 89),Z5832,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2361 48),Z6943,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3417⟩,⟨⟨Z627,Z5227,Z627,Z627⟩,⟨(R u96 Z1606 96),Z6112,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2617 113),(R (R (R Z7132 u54 54) u98 98) u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3699⟩,⟨⟨Z922,Z5391,Z922,Z922⟩,⟨Z1864,Z6444,Z1864,Z1864⟩,⟨Z2992,Z7499,Z2992,Z2992⟩,Z4075⟩⟩,⟨⟨⟨Z183,Z4866,Z183,Z183⟩,⟨(R Z1199 u119 119),Z5701,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2223,(R Z6796 u98 98),Z2223,Z2223⟩,⟨Z3250,(R (R Z7790 u54 54) u118 118),Z3250,Z3250⟩⟩,⟨⟨(R Z349 u69 69),Z5072,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1450 96),Z5862,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2405 48),(R Z6995 u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3462⟩,⟨⟨Z660,Z5254,Z660,Z660⟩,⟨(R u96 Z1653 96),Z6162,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2671,Z7162,Z2671,Z2671⟩,Z3769⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5493,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u101 Z2004 101),Z6574,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z3031,(R (R Z7547 u54 54) u118 118),Z3031,Z3031⟩,Z4247⟩⟩,⟨⟨⟨Z251,Z4921,Z251,Z251⟩,⟨(R u25 Z1255 25),Z5741,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u48 Z2261 48),Z6849,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3318,(R (R Z7847 u54 54) u118 118),Z3318,Z3318⟩⟩,⟨⟨Z405,Z5134,Z405,Z405⟩,⟨(R u32 Z1520 32),(R Z5990 u98 98),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2466 48),Z7025,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3528⟩,⟨⟨(R Z723 u74 74),Z5288,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1787 u3 3),Z6338,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u55 Z2797 55),(R Z7413 u98 98),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3848⟩,⟨⟨Z993,Z5563,Z993,Z993⟩,⟨(R u112 Z2064 112),Z6642,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3054,(R Z7595 u98 98),Z3054,Z3054⟩,Z4491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1036,Z5634,Z1036,Z1036⟩,⟨(R Z2131 u97 97),Z6710,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3119,(R Z7735 u98 98),Z3119,Z3119⟩⟩,⟨⟨(R Z295 u69 69),Z4984,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1360,Z5785,Z1360,Z1360⟩,⟨Z2333,Z6895,Z2333,Z2333⟩,Z3372⟩,⟨⟨(R u11 (R u10 Z567 10) 11),Z5186,(R u11 (R u10 Z567 10) 11),(R u11 (R u10 Z567 10) 11)⟩,⟨(R u32 Z1575 32),Z6066,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2508 113),Z7093,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3637⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5359,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1820,(R Z6411 u98 98),Z1820,Z1820⟩,⟨Z2962,(R (R Z7480 u54 54) u118 118),Z2962,Z2962⟩,Z3875⟩⟩,⟨⟨⟨Z161,Z4831,Z161,Z161⟩,⟨(R u85 Z1126 85),Z5681,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z2187 u74 74) u98 98),Z6746,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3181,(R (R (R Z7762 u54 54) u98 98) u118 118),Z3181,Z3181⟩⟩,⟨⟨(R Z322 u3 3),Z5053,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5837,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u112 Z2375 112),Z6952,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3427⟩,⟨⟨Z634,Z5235,Z634,Z634⟩,⟨(R u32 Z1633 32),(R Z6130 u98 98),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2646,Z7139,Z2646,Z2646⟩,Z3706⟩,⟨⟨Z926,Z5396,Z926,Z926⟩,⟨(R Z1870 u98 98),(R Z6536 u98 98),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2996,(R Z7525 u98 98),Z2996,Z2996⟩,Z4119⟩⟩,⟨⟨⟨Z187,Z4900,Z187,Z187⟩,⟨(R u32 Z1216 32),Z5705,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2236,Z6804,Z2236,Z2236⟩,⟨(R Z3261 u119 119),(R (R Z7818 u54 54) u118 118),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z354,Z5089,Z354,Z354⟩,⟨(R u96 Z1457 96),Z5870,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2428 112),(R Z7000 u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3493⟩,⟨⟨(R Z668 u69 69),Z5260,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1657 96),Z6294,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2675,Z7170,Z2675,Z2675⟩,Z3793⟩,⟨⟨Z969,Z5514,Z969,Z969⟩,⟨(R u101 Z2018 101),(R (R Z6582 u54 54) u118 118),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z3041,(R (R Z7552 u54 54) u118 118),Z3041,Z3041⟩,Z4299⟩⟩,⟨⟨⟨Z262,Z4927,Z262,Z262⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5745,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2275 112),Z6854,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3323⟩,⟨⟨(R u10 Z472 10),Z5143,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u32 Z1533 32),Z6002,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2473 112),Z7036,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3559⟩,⟨⟨(R u11 Z737 11),Z5299,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨Z1796,Z6346,Z1796,Z1796⟩,⟨(R u55 Z2807 55),Z7422,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3855⟩,⟨⟨Z1014,Z5574,Z1014,Z1014⟩,⟨(R u112 Z2071 112),Z6650,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3080,Z7602,Z3080,Z3080⟩,Z4575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4773,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1040,Z5649,Z1040,Z1040⟩,⟨Z2136,(R Z6721 u98 98),Z2136,Z2136⟩,⟨(R Z3130 u57 57),(R Z7740 u98 98),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z299,Z4996,Z299,Z299⟩,⟨(R u25 (R u11 Z1374 11) 25),Z5813,(R u25 (R u11 Z1374 11) 25),(R u25 (R u11 Z1374 11) 25)⟩,⟨(R u101 Z2339 101),Z6900,(R u101 Z2339 101),(R u101 Z2339 101)⟩,Z3388⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5194,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1582 32),Z6080,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2552 113),Z7101,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3644⟩,⟨⟨Z883,Z5365,Z883,Z883⟩,⟨Z1828,Z6424,Z1828,Z1828⟩,⟨Z2978,Z7487,Z2978,Z2978⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4843,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1148,Z5686,Z1148,Z1148⟩,⟨(R u11 Z2202 11),Z6784,(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨(R Z3205 u118 118),Z7776,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z332,Z5062,Z332,Z332⟩,⟨(R u32 Z1425 32),Z5851,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2385 112),(R Z6961 u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3445⟩,⟨⟨(R Z643 u9 9),Z5241,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1645 96),Z6142,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7144,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3759⟩,⟨⟨(R Z931 u81 81),Z5407,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R Z6548 u98 98),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨Z3005,(R Z7530 u98 98),Z3005,Z3005⟩,Z4199⟩⟩,⟨⟨⟨Z191,Z4904,Z191,Z191⟩,⟨(R u96 Z1229 96),Z5713,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2240 u75 75),(R (R Z6813 u54 54) u118 118),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7825 u54 54) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z377,Z5115,Z377,Z377⟩,⟨(R u25 Z1485 25),Z5918,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u112 Z2432 112),Z7006,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3500⟩,⟨⟨(R u10 Z676 10),Z5264,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6314,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2679,(R Z7401 u98 98),Z2679,Z2679⟩,Z3822⟩,⟨⟨(R Z983 u81 81),Z5537,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u48 Z2039 48),Z6594,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3045,(R (R Z7560 u54 54) u118 118),Z3045,Z3045⟩,Z4375⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4932,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u25 (R u10 Z1313 10) 25),Z5752,(R u25 (R u10 Z1313 10) 25),(R u25 (R u10 Z1313 10) 25)⟩,⟨(R u112 Z2285 112),(R (R Z6869 u54 54) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3327⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z5147,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u96 Z1547 96),(R (R Z6012 u54 54) u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2477 112),Z7075,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3591⟩,⟨⟨(R u11 Z743 11),Z5305,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨Z1800,Z6366,Z1800,Z1800⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z7450 u98 98),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3859⟩,⟨⟨Z1018,Z5584,Z1018,Z1018⟩,⟨(R Z2105 u9 9),Z6664,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3098,(R (R Z7613 u54 54) u118 118),Z3098,Z3098⟩,Z4683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4783,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5659,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u10 Z2156 10),Z6733,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨(R Z3152 u117 117),(R Z7752 u98 98),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z304,Z5014,Z304,Z304⟩,⟨(R u11 Z1380 11),Z5824,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R u48 Z2349 48),Z6937,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3395⟩,⟨⟨Z620,Z5201,Z620,Z620⟩,⟨(R u96 Z1602 96),Z6094,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2604 113),Z7106,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3658⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5374,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1852,(R (R Z6432 u54 54) u118 118),Z1852,Z1852⟩,⟨Z2988,Z7494,Z2988,Z2988⟩,Z4035⟩⟩,⟨⟨⟨Z179,Z4861,Z179,Z179⟩,⟨(R u85 Z1185 85),Z5694,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u11 Z2207 11),Z6790,(R u11 Z2207 11),(R u11 Z2207 11)⟩,⟨(R u55 Z3222 55),Z7784,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z345,Z5068,Z345,Z345⟩,⟨(R u96 Z1440 96),Z5857,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2389 112),Z6968,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3454⟩,⟨⟨Z651,Z5250,Z651,Z651⟩,⟨(R u96 Z1649 96),(R (R Z6150 u54 54) u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2666,Z7156,Z2666,Z2666⟩,Z3763⟩,⟨⟨Z936,Z5417,Z936,Z936⟩,⟨(R u101 Z1959 101),(R Z6560 u98 98),(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7536,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4227⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4910,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1238 96),Z5729,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2254 48),(R Z6842 u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7835 u54 54) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z386,Z5127,Z386,Z386⟩,⟨(R u85 Z1506 85),Z5960,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2436 112),(R (R Z7017 u54 54) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3506⟩,⟨⟨Z695,Z5269,Z695,Z695⟩,⟨(R (R Z1736 u2 2) u50 50),Z6326,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u55 Z2790 55),(R (R Z7406 u54 54) u118 118),(R u55 Z2790 55),(R u55 Z2790 55)⟩,Z3830⟩,⟨⟨(R Z988 u81 81),Z5547,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u48 Z2048 48),Z6630,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3049,(R Z7590 u98 98),Z3049,Z3049⟩,Z4411⟩⟩,⟨⟨⟨Z286,Z4942,Z286,Z286⟩,⟨(R u10 Z1327 10),Z5766,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2295,(R (R Z6876 u54 54) u118 118),Z2295,Z2295⟩,Z3335⟩,⟨⟨(R u11 Z519 11),Z5164,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u96 Z1557 96),Z6026,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2481 112),Z7081,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3615⟩,⟨⟨(R Z773 u75 75),Z5330,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1811,(R (R Z6382 u54 54) u118 118),Z1811,Z1811⟩,⟨(R u113 Z2927 113),(R (R Z7456 u54 54) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3863⟩,⟨⟨Z1023,Z5592,Z1023,Z1023⟩,⟨Z2110,(R (R Z6682 u54 54) u118 118),Z2110,Z2110⟩,⟨Z3104,(R (R Z7618 u54 54) u118 118),Z3104,Z3104⟩,Z4727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4751,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1029,Z5625,Z1029,Z1029⟩,⟨Z2125,Z6704,Z2125,Z2125⟩,⟨Z3113,Z7631,Z3113,Z3113⟩⟩,⟨⟨Z292,Z4972,Z292,Z292⟩,⟨(R (R Z1357 u74 74) u89 89),Z5778,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u101 Z2329 101),(R Z6891 u98 98),(R u101 Z2329 101),(R u101 Z2329 101)⟩,Z3355⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z5183,(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨Z1572,Z6050,Z1572,Z1572⟩,⟨(R u112 Z2487 112),Z7089,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3620⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5339,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1817 u97 97),Z6396,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2946,(R (R Z7474 u54 54) u118 118),Z2946,Z2946⟩,Z3870⟩⟩,⟨⟨⟨Z158,Z4819,Z158,Z158⟩,⟨(R Z1121 u54 54),Z5669,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z2184 u74 74) u98 98),Z6742,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3158,(R Z7758 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z315,Z5041,Z315,Z315⟩,⟨(R (R Z1409 u75 75) u89 89),Z5834,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u48 Z2362 48),Z6946,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3418⟩,⟨⟨Z628,Z5228,Z628,Z628⟩,⟨(R u96 Z1607 96),Z6114,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2626 u119 119),(R Z7134 u98 98),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3701⟩,⟨⟨Z923,Z5393,Z923,Z923⟩,⟨(R Z1865 u98 98),Z6446,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2993,Z7500,Z2993,Z2993⟩,Z4083⟩⟩,⟨⟨⟨Z184,Z4875,Z184,Z184⟩,⟨(R u32 Z1203 32),Z5702,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2226,Z6797,Z2226,Z2226⟩,⟨(R Z3258 u119 119),Z7794,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z350 u69 69),Z5078,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1451 96),Z5865,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z6996 u54 54) u98 98) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3465⟩,⟨⟨Z663,Z5257,Z663,Z663⟩,⟨(R u96 Z1654 96),Z6164,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2672,(R (R Z7164 u54 54) u118 118),Z2672,Z2672⟩,Z3771⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5505,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u101 Z2007 101),Z6576,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z3032,Z7549,Z3032,Z3032⟩,Z4251⟩⟩,⟨⟨⟨Z255,Z4924,Z255,Z255⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5742,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u112 Z2269 112),Z6850,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3319,(R (R Z7848 u54 54) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z450 65),Z5137,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1522 32),(R Z5992 u98 98),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2467 48),(R (R Z7028 u54 54) u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3530⟩,⟨⟨Z724,Z5291,Z724,Z724⟩,⟨(R (R Z1788 u3 3) u51 51),Z6342,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u55 Z2801 55),Z7416,(R u55 Z2801 55),(R u55 Z2801 55)⟩,Z3849⟩,⟨⟨Z999,Z5564,Z999,Z999⟩,⟨(R u112 Z2065 112),Z6644,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3075,(R Z7596 u98 98),Z3075,Z3075⟩,Z4503⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4763,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1037,Z5635,Z1037,Z1037⟩,⟨(R Z2133 u97 97),Z6712,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3120,(R (R (R Z7736 u54 54) u98 98) u118 118),Z3120,Z3120⟩⟩,⟨⟨(R Z296 u69 69),Z4985,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u25 (R u11 Z1363 11) 25),Z5787,(R u25 (R u11 Z1363 11) 25),(R u25 (R u11 Z1363 11) 25)⟩,⟨(R u101 Z2335 101),(R (R Z6896 u54 54) u118 118),(R u101 Z2335 101),(R u101 Z2335 101)⟩,Z3375⟩,⟨⟨(R u11 (R u10 Z569 10) 11),Z5189,(R u11 (R u10 Z569 10) 11),(R u11 (R u10 Z569 10) 11)⟩,⟨(R u32 Z1576 32),Z6074,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2512 113),Z7094,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3639⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5360,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1821,Z6414,Z1821,Z1821⟩,⟨Z2965,(R (R Z7481 u54 54) u118 118),Z2965,Z2965⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4839,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u85 Z1127 85),Z5683,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z2188 u74 74) u98 98),Z6747,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R Z3182 u54 54),(R Z7766 u98 98),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z323 u3 3),Z5056,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1413,Z5847,Z1413,Z1413⟩,⟨(R u112 Z2376 112),Z6953,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3428⟩,⟨⟨Z638,Z5236,Z638,Z638⟩,⟨(R u32 Z1642 32),(R Z6132 u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2647,(R (R Z7140 u54 54) u118 118),Z2647,Z2647⟩,Z3715⟩,⟨⟨Z927,Z5402,Z927,Z927⟩,⟨(R u101 Z1899 101),(R Z6542 u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2997,(R (R (R Z7526 u54 54) u98 98) u118 118),Z2997,Z2997⟩,Z4123⟩⟩,⟨⟨⟨Z188,Z4901,Z188,Z188⟩,⟨(R u32 Z1218 32),Z5706,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2237 u75 75),(R Z6808 u98 98),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3262 u119 119),Z7820,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z359,Z5097,Z359,Z359⟩,⟨(R u96 Z1458 96),Z5871,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2429 112),Z7002,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3495⟩,⟨⟨(R Z669 u69 69),Z5261,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1658 96),Z6298,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2676,Z7171,Z2676,Z2676⟩,Z3800⟩,⟨⟨Z972,Z5524,Z972,Z972⟩,⟨(R Z2028 u119 119),(R (R Z6584 u54 54) u118 118),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3042,Z7555,Z3042,Z3042⟩,Z4303⟩⟩,⟨⟨⟨Z263,Z4929,Z263,Z263⟩,⟨Z1307,Z5746,Z1307,Z1307⟩,⟨(R u112 Z2279 112),Z6863,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3324⟩,⟨⟨(R u10 Z475 10),Z5144,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u32 Z1534 32),Z6006,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2474 112),Z7068,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3560⟩,⟨⟨Z739,Z5302,Z739,Z739⟩,⟨Z1797,Z6348,Z1797,Z1797⟩,⟨(R u55 (R Z2813 u51 51) 55),(R Z7444 u98 98),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,Z3856⟩,⟨⟨Z1015,Z5576,Z1015,Z1015⟩,⟨(R u112 Z2073 112),Z6652,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3081,Z7603,Z3081,Z3081⟩,Z4579⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4774,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1041,Z5652,Z1041,Z1041⟩,⟨Z2144,Z6725,Z2144,Z2144⟩,⟨(R Z3131 u57 57),(R Z7748 u98 98),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z300,Z5001,Z300,Z300⟩,⟨(R u25 Z1375 25),Z5814,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2340,Z6932,Z2340,Z2340⟩,Z3392⟩,⟨⟨(R Z616 u75 75),Z5196,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1599 96),(R (R Z6082 u54 54) u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2557 113),(R (R Z7102 u54 54) u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3647⟩,⟨⟨Z894,Z5368,Z894,Z894⟩,⟨Z1834,Z6426,Z1834,Z1834⟩,⟨Z2984,Z7488,Z2984,Z2984⟩,Z3885⟩⟩,⟨⟨⟨Z173,Z4848,Z173,Z173⟩,⟨(R u55 Z1167 55),Z5687,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2203,Z6786,Z2203,Z2203⟩,⟨(R Z3208 u118 118),(R (R Z7777 u54 54) u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z333,Z5063,Z333,Z333⟩,⟨(R u32 Z1430 32),Z5852,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2386 112),Z6964,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3446⟩,⟨⟨(R Z644 u9 9),Z5242,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1646 96),Z6144,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2662,Z7152,Z2662,Z2662⟩,Z3760⟩,⟨⟨(R Z932 u81 81),Z5413,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1924,(R (R (R Z6550 u54 54) u98 98) u118 118),Z1924,Z1924⟩,⟨Z3006,Z7532,Z3006,Z3006⟩,Z4203⟩⟩,⟨⟨⟨Z192,Z4905,Z192,Z192⟩,⟨(R u96 Z1232 96),Z5714,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2241 u75 75),Z6815,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7826 u54 54) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z378,Z5117,Z378,Z378⟩,⟨(R Z1490 u21 21),Z5954,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2433 112),Z7007,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3501⟩,⟨⟨(R u10 Z677 10),Z5265,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1733 u50 50),Z6316,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨Z2680,Z7402,Z2680,Z2680⟩,Z3823⟩,⟨⟨(R Z984 u81 81),Z5540,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u48 Z2041 48),Z6596,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3046,Z7565,Z3046,Z3046⟩,Z4383⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4936,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u25 (R u10 Z1315 10) 25),Z5760,(R u25 (R u10 Z1315 10) 25),(R u25 (R u10 Z1315 10) 25)⟩,⟨(R u112 Z2286 112),Z6872,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3328⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z5148,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u96 Z1548 96),Z6018,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2478 112),(R (R Z7077 u54 54) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3595⟩,⟨⟨Z748,Z5306,Z748,Z748⟩,⟨Z1808,Z6374,Z1808,Z1808⟩,⟨(R Z2892 u118 118),(R Z7451 u98 98),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3860⟩,⟨⟨Z1019,Z5585,Z1019,Z1019⟩,⟨(R (R Z2107 u9 9) u57 57),Z6668,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3099,Z7615,Z3099,Z3099⟩,Z4691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4785,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5661,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2157,Z6734,Z2157,Z2157⟩,⟨(R Z3153 u117 117),(R Z7753 u98 98),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z308,Z5015,Z308,Z308⟩,⟨Z1395,Z5825,Z1395,Z1395⟩,⟨(R u48 Z2351 48),Z6939,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3397⟩,⟨⟨Z621,Z5202,Z621,Z621⟩,⟨(R u96 Z1603 96),Z6098,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2605 113),(R Z7128 u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3672⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5376,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1853,Z6438,Z1853,Z1853⟩,⟨Z2989,Z7495,Z2989,Z2989⟩,Z4047⟩⟩,⟨⟨⟨Z180,Z4862,Z180,Z180⟩,⟨(R u85 Z1186 85),Z5696,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u11 Z2209 11),Z6791,(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨(R u55 Z3228 55),Z7785,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z346,Z5069,Z346,Z346⟩,⟨(R u96 Z1444 96),Z5859,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2390 112),Z6969,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3456⟩,⟨⟨Z654,Z5251,Z654,Z654⟩,⟨(R u96 Z1650 96),(R (R Z6152 u54 54) u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2668,(R (R Z7158 u54 54) u118 118),Z2668,Z2668⟩,Z3764⟩,⟨⟨Z941,Z5436,Z941,Z941⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z6562 u98 98),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7537,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4235⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4911,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1241 96),Z5733,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2255 48),(R (R (R Z6843 u54 54) u98 98) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7836 u54 54) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z392,Z5128,Z392,Z392⟩,⟨(R u85 Z1507 85),Z5970,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2437 112),Z7019,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3509⟩,⟨⟨(R Z718 u74 74),Z5271,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R (R Z1737 u2 2) u50 50),Z6328,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u55 Z2791 55),Z7408,(R u55 Z2791 55),(R u55 Z2791 55)⟩,Z3831⟩,⟨⟨Z989,Z5548,Z989,Z989⟩,⟨(R u48 Z2050 48),Z6632,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3050,(R Z7591 u98 98),Z3050,Z3050⟩,Z4423⟩⟩,⟨⟨⟨Z288,Z4945,Z288,Z288⟩,⟨Z1348,Z5767,Z1348,Z1348⟩,⟨Z2314,(R (R Z6877 u54 54) u118 118),Z2314,Z2314⟩,Z3337⟩,⟨⟨(R u11 Z522 11),Z5173,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u96 Z1558 96),Z6030,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2482 112),Z7082,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3616⟩,⟨⟨Z774,Z5332,Z774,Z774⟩,⟨(R Z1812 u97 97),(R (R Z6384 u54 54) u118 118),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2930 113),Z7459,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3864⟩,⟨⟨Z1024,Z5601,Z1024,Z1024⟩,⟨Z2113,(R (R Z6684 u54 54) u118 118),Z2113,Z2113⟩,⟨Z3105,Z7622,Z3105,Z3105⟩,Z4734⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1030,Z5632,Z1030,Z1030⟩,⟨Z2128,Z6706,Z2128,Z2128⟩,⟨Z3114,Z7632,Z3114,Z3114⟩⟩,⟨⟨Z293,Z4979,Z293,Z293⟩,⟨(R (R Z1358 u74 74) u89 89),Z5783,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u101 Z2330 101),Z6892,(R u101 Z2330 101),(R u101 Z2330 101)⟩,Z3357⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z5184,(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u32 Z1573 32),(R Z6062 u98 98),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z7090 u54 54) u118 118),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,Z3632⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5353,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,(R Z6409 u98 98),Z1818,Z1818⟩,⟨Z2958,Z7477,Z2958,Z2958⟩,Z3872⟩⟩,⟨⟨⟨Z159,Z4822,Z159,Z159⟩,⟨(R u85 Z1122 85),Z5671,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2185 u74 74),(R (R Z6743 u54 54) u118 118),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3179 u54 54),(R (R (R Z7760 u54 54) u98 98) u118 118),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z320,Z5043,Z320,Z320⟩,⟨(R (R Z1410 u75 75) u89 89),Z5835,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u48 Z2363 48),(R Z6949 u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3420⟩,⟨⟨Z632,Z5230,Z632,Z632⟩,⟨(R u96 Z1608 96),Z6118,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2628,(R Z7135 u98 98),Z2628,Z2628⟩,Z3703⟩,⟨⟨Z924,Z5394,Z924,Z924⟩,⟨(R Z1866 u98 98),Z6448,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2994,(R Z7522 u98 98),Z2994,Z2994⟩,Z4103⟩⟩,⟨⟨⟨Z185,Z4877,Z185,Z185⟩,⟨(R u32 Z1209 32),Z5703,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2227,Z6799,Z2227,Z2227⟩,⟨(R Z3259 u119 119),Z7795,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R Z352 u69 69),Z5081,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1452 96),Z5868,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2410 48),(R Z6998 u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3488⟩,⟨⟨(R Z665 u69 69),Z5258,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1655 96),Z6166,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2673,(R (R Z7165 u54 54) u118 118),Z2673,Z2673⟩,Z3773⟩,⟨⟨Z967,Z5506,Z967,Z967⟩,⟨(R u101 Z2014 101),Z6578,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z3035,Z7550,Z3035,Z3035⟩,Z4275⟩⟩,⟨⟨⟨Z256,Z4925,Z256,Z256⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5743,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2273 112),(R (R Z6851 u54 54) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3320,Z7852,Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z5141,(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R u32 Z1523 32),Z5994,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2471 48),(R (R Z7029 u54 54) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3553⟩,⟨⟨(R u11 Z735 11),Z5293,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨(R (R Z1789 u3 3) u51 51),Z6343,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u55 Z2802 55),(R (R Z7418 u54 54) u118 118),(R u55 Z2802 55),(R u55 Z2802 55)⟩,Z3852⟩,⟨⟨Z1005,Z5565,Z1005,Z1005⟩,⟨(R u112 Z2067 112),Z6646,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3077,Z7598,Z3077,Z3077⟩,Z4507⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4767,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1038,Z5636,Z1038,Z1038⟩,⟨(R Z2134 u97 97),Z6717,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3121,(R Z7738 u98 98),Z3121,Z3121⟩⟩,⟨⟨(R Z297 u69 69),Z4992,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u25 (R u11 Z1372 11) 25),Z5788,(R u25 (R u11 Z1372 11) 25),(R u25 (R u11 Z1372 11) 25)⟩,⟨(R u101 Z2336 101),Z6898,(R u101 Z2336 101),(R u101 Z2336 101)⟩,Z3384⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5191,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1578 32),Z6076,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z7097 u98 98),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3641⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5362,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1822,Z6416,Z1822,Z1822⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7482 u54 54) u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4840,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u85 Z1129 85),Z5684,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2189,Z6779,Z2189,Z2189⟩,⟨(R Z3184 u54 54),(R Z7767 u98 98),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z326 u3 3),Z5060,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1419 32),Z5848,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2377 112),(R (R Z6954 u54 54) u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3430⟩,⟨⟨(R Z639 u9 9),Z5237,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1643 96),Z6134,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2648,Z7142,Z2648,Z2648⟩,Z3756⟩,⟨⟨Z928,Z5404,Z928,Z928⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R Z6544 u98 98),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨Z2998,(R Z7528 u98 98),Z2998,Z2998⟩,Z4143⟩⟩,⟨⟨⟨Z189,Z4902,Z189,Z189⟩,⟨(R u32 Z1219 32),Z5707,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2238 u75 75),Z6811,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3264,Z7821,Z3264,Z3264⟩⟩,⟨⟨Z365,Z5101,Z365,Z365⟩,⟨Z1466,Z5872,Z1466,Z1466⟩,⟨(R u112 Z2430 112),Z7003,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3496⟩,⟨⟨(R Z670 u69 69),Z5262,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6300,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2677,Z7172,Z2677,Z2677⟩,Z3820⟩,⟨⟨Z979,Z5526,Z979,Z979⟩,⟨(R u48 Z2035 48),Z6590,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3043,(R (R Z7558 u54 54) u118 118),Z3043,Z3043⟩,Z4311⟩⟩,⟨⟨⟨Z267,Z4930,Z267,Z267⟩,⟨(R u25 (R u10 Z1310 10) 25),Z5747,(R u25 (R u10 Z1310 10) 25),(R u25 (R u10 Z1310 10) 25)⟩,⟨(R u112 Z2280 112),(R (R Z6864 u54 54) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3325⟩,⟨⟨(R u10 Z478 10),Z5145,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u32 Z1535 32),Z6008,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2475 112),Z7069,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3561⟩,⟨⟨Z740,Z5303,Z740,Z740⟩,⟨Z1798,Z6350,Z1798,Z1798⟩,⟨(R Z2866 u54 54),(R Z7447 u98 98),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3857⟩,⟨⟨Z1016,Z5581,Z1016,Z1016⟩,⟨(R u112 Z2074 112),(R (R Z6654 u54 54) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3082,Z7604,Z3082,Z3082⟩,Z4587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4778,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1070 85),Z5657,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u10 Z2145 10),(R (R Z6726 u54 54) u118 118),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3141,(R (R (R Z7749 u54 54) u98 98) u118 118),Z3141,Z3141⟩⟩,⟨⟨Z302,Z5002,Z302,Z302⟩,⟨(R u25 (R u11 Z1376 11) 25),Z5815,(R u25 (R u11 Z1376 11) 25),(R u25 (R u11 Z1376 11) 25)⟩,⟨(R u101 Z2341 101),Z6933,(R u101 Z2341 101),(R u101 Z2341 101)⟩,Z3393⟩,⟨⟨(R Z617 u74 74),Z5197,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1600 96),(R (R Z6084 u54 54) u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R Z2574 u98 98) u118 118),Z7104,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,Z3649⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5369,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1841,Z6428,Z1841,Z1841⟩,⟨Z2985,(R Z7491 u98 98),Z2985,Z2985⟩,Z3886⟩⟩,⟨⟨⟨Z174,Z4854,Z174,Z174⟩,⟨(R u85 Z1175 85),Z5690,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u11 Z2204 11),Z6787,(R u11 Z2204 11),(R u11 Z2204 11)⟩,⟨(R Z3210 u118 118),Z7779,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z334,Z5066,Z334,Z334⟩,⟨(R u32 Z1431 32),Z5855,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2387 112),Z6965,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3451⟩,⟨⟨Z645,Z5243,Z645,Z645⟩,⟨(R u96 Z1647 96),Z6146,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2663,(R (R Z7153 u54 54) u118 118),Z2663,Z2663⟩,Z3761⟩,⟨⟨(R Z933 u81 81),Z5414,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1948 u37 37) u54 54),(R (R (R Z6552 u54 54) u98 98) u118 118),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z3009,Z7533,Z3009,Z3009⟩,Z4211⟩⟩,⟨⟨⟨Z193,Z4908,Z193,Z193⟩,⟨(R u96 Z1235 96),Z5726,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2248 48),Z6817,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7831,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z379,Z5120,Z379,Z379⟩,⟨(R u85 Z1500 85),Z5956,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2434 112),Z7008,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3503⟩,⟨⟨(R u10 Z678 10),Z5266,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R Z1734 u2 2),Z6322,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u55 (R u49 Z2692 49) 55),Z7404,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3827⟩,⟨⟨(R Z985 u81 81),Z5541,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u48 Z2044 48),Z6598,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3047,Z7566,Z3047,Z3047⟩,Z4399⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4939,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u25 Z1316 25),Z5764,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u112 Z2287 112),Z6873,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3331⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z5151,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u96 Z1549 96),Z6020,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2479 112),Z7079,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3613⟩,⟨⟨(R Z771 u75 75),Z5309,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1809,Z6378,Z1809,Z1809⟩,⟨(R u113 Z2921 113),(R Z7452 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3861⟩,⟨⟨Z1021,Z5586,Z1021,Z1021⟩,⟨(R (R Z2108 u9 9) u57 57),Z6672,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3101,Z7616,Z3101,Z3101⟩,Z4711⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4792,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,Z5662,Z1095,Z1095⟩,⟨Z2165,(R Z6738 u98 98),Z2165,Z2165⟩,⟨(R Z3155 u117 117),(R (R (R Z7754 u54 54) u98 98) u118 118),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z309,Z5016,Z309,Z309⟩,⟨Z1404,Z5826,Z1404,Z1404⟩,⟨(R u48 Z2352 48),Z6940,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3412⟩,⟨⟨Z622,Z5203,Z622,Z622⟩,⟨(R u96 Z1604 96),Z6100,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2615 113),(R Z7130 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3679⟩,⟨⟨Z920,Z5381,Z920,Z920⟩,⟨Z1854,Z6440,Z1854,Z1854⟩,⟨Z2990,(R (R Z7496 u54 54) u118 118),Z2990,Z2990⟩,Z4059⟩⟩,⟨⟨⟨Z181,Z4863,Z181,Z181⟩,⟨(R u85 Z1188 85),Z5697,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2217,Z6792,Z2217,Z2217⟩,⟨Z3234,(R (R Z7788 u54 54) u118 118),Z3234,Z3234⟩⟩,⟨⟨(R Z347 u69 69),Z5070,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1445 96),Z5860,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2402 48),Z6970,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3458⟩,⟨⟨Z656,Z5252,Z656,Z656⟩,⟨(R u96 Z1651 96),Z6158,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2669,Z7160,Z2669,Z2669⟩,Z3765⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5453,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1977,(R Z6564 u98 98),Z1977,Z1977⟩,⟨(R (R Z3023 u51 51) u57 57),Z7538,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4239⟩⟩,⟨⟨⟨Z247,Z4915,Z247,Z247⟩,⟨(R u96 Z1242 96),Z5736,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2259 48),(R Z6845 u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7842,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z403,Z5132,Z403,Z403⟩,⟨(R u85 Z1512 85),Z5974,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2457 48),Z7020,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3510⟩,⟨⟨(R Z720 u74 74),Z5272,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1765,(R (R Z6330 u54 54) u118 118),Z1765,Z1765⟩,⟨(R u55 Z2795 55),Z7409,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3842⟩,⟨⟨Z990,Z5560,Z990,Z990⟩,⟨(R u112 Z2058 112),(R (R Z6634 u54 54) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3051,(R (R (R Z7592 u54 54) u98 98) u118 118),Z3051,Z3051⟩,Z4483⟩⟩,⟨⟨⟨Z289,Z4946,Z289,Z289⟩,⟨(R (R Z1354 u74 74) u89 89),Z5770,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u101 Z2326 101),Z6883,(R u101 Z2326 101),(R u101 Z2326 101)⟩,Z3339⟩,⟨⟨(R u11 Z531 11),Z5174,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u96 Z1559 96),Z6042,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2483 112),(R Z7085 u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3617⟩,⟨⟨(R Z775 u75 75),Z5333,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R Z1813 u97 97),Z6390,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2933 113),Z7468,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3866⟩,⟨⟨Z1025,Z5603,Z1025,Z1025⟩,⟨Z2116,(R (R Z6686 u54 54) u118 118),Z2116,Z2116⟩,⟨Z3107,(R (R Z7624 u54 54) u118 118),Z3107,Z3107⟩,Z4738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4757,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,Z5633,Z1031,Z1031⟩,⟨(R Z2130 u97 97),Z6708,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3115,(R Z7734 u98 98),Z3115,Z3115⟩⟩,⟨⟨(R Z294 u69 69),Z4981,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1359 u74 74),Z5784,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u101 Z2332 101),Z6894,(R u101 Z2332 101),(R u101 Z2332 101)⟩,Z3359⟩,⟨⟨Z565,Z5185,Z565,Z565⟩,⟨(R u32 Z1574 32),(R Z6064 u98 98),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2506 113),Z7092,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3633⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5357,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1819,(R Z6410 u98 98),Z1819,Z1819⟩,⟨Z2959,Z7478,Z2959,Z2959⟩,Z3874⟩⟩,⟨⟨⟨Z160,Z4828,Z160,Z160⟩,⟨(R u85 Z1124 85),Z5679,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z2186 u74 74) u98 98),Z6745,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R Z3180 u54 54),(R (R (R Z7761 u54 54) u98 98) u118 118),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z321 u3 3),Z5046,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R Z1411 u75 75),Z5836,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2364 48),Z6950,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3424⟩,⟨⟨Z633,Z5231,Z633,Z633⟩,⟨(R u32 Z1628 32),Z6120,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2645,(R Z7136 u98 98),Z2645,Z2645⟩,Z3704⟩,⟨⟨Z925,Z5395,Z925,Z925⟩,⟨Z1869,(R Z6534 u98 98),Z1869,Z1869⟩,⟨Z2995,(R Z7524 u98 98),Z2995,Z2995⟩,Z4115⟩⟩,⟨⟨⟨Z186,Z4888,Z186,Z186⟩,⟨(R u32 Z1215 32),Z5704,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2229,(R (R Z6801 u54 54) u118 118),Z2229,Z2229⟩,⟨Z3260,Z7796,Z3260,Z3260⟩⟩,⟨⟨Z353,Z5087,Z353,Z353⟩,⟨(R u96 Z1456 96),Z5869,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2411 48),(R Z6999 u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3489⟩,⟨⟨(R Z666 u69 69),Z5259,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1656 96),Z6168,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2674,(R (R Z7166 u54 54) u118 118),Z2674,Z2674⟩,Z3774⟩,⟨⟨Z968,Z5508,Z968,Z968⟩,⟨(R u101 Z2016 101),Z6580,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z3037,Z7551,Z3037,Z3037⟩,Z4291⟩⟩,⟨⟨⟨Z261,Z4926,Z261,Z261⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5744,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2274 112),Z6853,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3321⟩,⟨⟨(R u10 Z471 10),Z5142,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u32 Z1531 32),Z5996,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2472 112),(R (R Z7030 u54 54) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3555⟩,⟨⟨(R u11 Z736 11),Z5298,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R (R Z1791 u3 3) u51 51),Z6344,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u55 Z2803 55),Z7421,(R u55 Z2803 55),(R u55 Z2803 55)⟩,Z3854⟩,⟨⟨Z1008,Z5573,Z1008,Z1008⟩,⟨(R u112 Z2070 112),Z6648,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3078,(R (R Z7600 u54 54) u118 118),Z3078,Z3078⟩,Z4511⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4772,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1039,Z5637,Z1039,Z1039⟩,⟨(R Z2135 u97 97),Z6718,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3125,(R Z7739 u98 98),Z3125,Z3125⟩⟩,⟨⟨(R Z298 u69 69),Z4995,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u25 Z1373 25),Z5801,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨(R u101 Z2338 101),Z6899,(R u101 Z2338 101),(R u101 Z2338 101)⟩,Z3385⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5192,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u32 Z1580 32),Z6078,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2550 113),Z7100,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3642⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5363,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1827,Z6422,Z1827,Z1827⟩,⟨(R (R Z2971 u50 50) u57 57),Z7486,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4841,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1147 u118 118),Z5685,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u11 Z2198 11),(R Z6783 u98 98),(R u11 Z2198 11),(R u11 Z2198 11)⟩,⟨Z3190,(R Z7768 u98 98),Z3190,Z3190⟩⟩,⟨⟨Z331,Z5061,Z331,Z331⟩,⟨(R u32 Z1424 32),Z5849,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2378 112),Z6957,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3443⟩,⟨⟨(R Z640 u9 9),Z5240,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1644 96),Z6136,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7143,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3758⟩,⟨⟨(R Z930 u81 81),Z5405,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R Z6546 u98 98),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨Z2999,(R Z7529 u98 98),Z2999,Z2999⟩,Z4191⟩⟩,⟨⟨⟨Z190,Z4903,Z190,Z190⟩,⟨(R u32 Z1221 32),Z5712,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2239 u75 75),Z6812,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7824 u54 54) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z374,Z5105,Z374,Z374⟩,⟨(R u25 Z1472 25),Z5875,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u112 Z2431 112),(R (R Z7004 u54 54) u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3498⟩,⟨⟨Z671,Z5263,Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6310 u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,Z7398,Z2678,Z2678⟩,Z3821⟩,⟨⟨Z980,Z5529,Z980,Z980⟩,⟨(R u48 Z2038 48),Z6592,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3044,(R (R Z7559 u54 54) u118 118),Z3044,Z3044⟩,Z4367⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4931,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u25 Z1312 25),Z5749,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u112 Z2281 112),Z6866,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3326⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z5146,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u96 Z1546 96),(R (R Z6010 u54 54) u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2476 112),(R Z7072 u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3589⟩,⟨⟨(R u11 Z742 11),Z5304,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨Z1799,(R Z6362 u98 98),Z1799,Z1799⟩,⟨(R (R Z2887 u118 118) u119 119),(R (R (R Z7448 u54 54) u98 98) u118 118),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,Z3858⟩,⟨⟨Z1017,Z5583,Z1017,Z1017⟩,⟨Z2083,(R (R Z6656 u54 54) u118 118),Z2083,Z2083⟩,⟨Z3086,Z7612,Z3086,Z3086⟩,Z4627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4779,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5658,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u10 Z2146 10),Z6729,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3150,(R Z7751 u98 98),Z3150,Z3150⟩⟩,⟨⟨Z303,Z5007,Z303,Z303⟩,⟨(R u11 Z1377 11),Z5816,(R u11 Z1377 11),(R u11 Z1377 11)⟩,⟨Z2344,(R Z6936 u98 98),Z2344,Z2344⟩,Z3394⟩,⟨⟨Z618,Z5198,Z618,Z618⟩,⟨(R u96 Z1601 96),Z6090,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2603 113),Z7105,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3651⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5370,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1850,(R (R Z6430 u54 54) u118 118),Z1850,Z1850⟩,⟨Z2986,Z7492,Z2986,Z2986⟩,Z4019⟩⟩,⟨⟨⟨Z177,Z4859,Z177,Z177⟩,⟨(R u85 Z1177 85),Z5692,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u11 Z2205 11),(R (R Z6788 u54 54) u118 118),(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3211,(R (R Z7782 u54 54) u118 118),Z3211,Z3211⟩⟩,⟨⟨Z336,Z5067,Z336,Z336⟩,⟨(R u32 Z1432 32),Z5856,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2388 112),(R (R Z6966 u54 54) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3452⟩,⟨⟨Z650,Z5248,Z650,Z650⟩,⟨(R u96 Z1648 96),Z6148,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2664,Z7155,Z2664,Z2664⟩,Z3762⟩,⟨⟨(R Z934 u81 81),Z5416,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u101 Z1954 101),(R Z6558 u98 98),(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z3018,(R (R Z7534 u54 54) u118 118),Z3018,Z3018⟩,Z4223⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4909,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1236 96),Z5727,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2249 48),(R Z6841 u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7834 u54 54) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z380,Z5122,Z380,Z380⟩,⟨(R u85 Z1501 85),Z5958,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2435 112),Z7016,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3505⟩,⟨⟨(R u10 Z689 10),Z5267,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R (R Z1735 u2 2) u50 50),Z6324,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u55 Z2789 55),Z7405,(R u55 Z2789 55),(R u55 Z2789 55)⟩,Z3828⟩,⟨⟨(R Z986 u81 81),Z5543,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u48 Z2047 48),Z6600,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3048,(R Z7588 u98 98),Z3048,Z3048⟩,Z4407⟩⟩,⟨⟨⟨Z285,Z4940,Z285,Z285⟩,⟨(R u25 (R u10 Z1317 10) 25),Z5765,(R u25 (R u10 Z1317 10) 25),(R u25 (R u10 Z1317 10) 25)⟩,⟨Z2292,(R (R Z6875 u54 54) u118 118),Z2292,Z2292⟩,Z3333⟩,⟨⟨(R u11 Z518 11),Z5156,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u96 Z1556 96),Z6022,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2480 112),Z7080,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3614⟩,⟨⟨(R Z772 u75 75),Z5312,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1810,Z6380,Z1810,Z1810⟩,⟨(R u113 Z2924 113),Z7455,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3862⟩,⟨⟨Z1022,Z5591,Z1022,Z1022⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6680 u54 54) u118 118),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3103,Z7617,Z3103,Z3103⟩,Z4719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1116 u21 21),Z5666,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2168,Z6739,Z2168,Z2168⟩,⟨(R Z3156 u117 117),(R Z7756 u98 98),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z310,Z5028,Z310,Z310⟩,⟨(R (R Z1407 u75 75) u89 89),Z5827,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u48 Z2359 48),(R (R Z6941 u54 54) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3413⟩,⟨⟨Z626,Z5224,Z626,Z626⟩,⟨(R u96 Z1605 96),Z6110,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2616 113),(R Z7131 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3697⟩,⟨⟨Z921,Z5389,Z921,Z921⟩,⟨Z1863,Z6442,Z1863,Z1863⟩,⟨Z2991,Z7498,Z2991,Z2991⟩,Z4071⟩⟩,⟨⟨⟨Z182,Z4865,Z182,Z182⟩,⟨Z1191,Z5700,Z1191,Z1191⟩,⟨Z2218,Z6793,Z2218,Z2218⟩,⟨Z3249,(R (R Z7789 u54 54) u118 118),Z3249,Z3249⟩⟩,⟨⟨(R Z348 u69 69),Z5071,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1446 96),Z5861,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2404 48),(R Z6992 u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3460⟩,⟨⟨Z657,Z5253,Z657,Z657⟩,⟨(R u96 Z1652 96),Z6160,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2670,Z7161,Z2670,Z2670⟩,Z3767⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5480,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u55 Z1996 55),(R Z6566 u98 98),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7546,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4243⟩⟩,⟨⟨⟨Z249,Z4916,Z249,Z249⟩,⟨(R u96 Z1244 96),Z5738,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2260 48),(R Z6846 u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3317,(R (R Z7846 u54 54) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z404,Z5133,Z404,Z404⟩,⟨(R Z1515 u89 89),Z5978,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2461 48),(R (R Z7022 u54 54) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3512⟩,⟨⟨Z721,Z5286,Z721,Z721⟩,⟨Z1770,(R (R Z6332 u54 54) u118 118),Z1770,Z1770⟩,⟨(R u55 Z2796 55),Z7410,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3847⟩,⟨⟨Z992,Z5562,Z992,Z992⟩,⟨(R u112 Z2061 112),(R (R Z6636 u54 54) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3052,(R Z7594 u98 98),Z3052,Z3052⟩,Z4487⟩⟩,⟨⟨⟨Z290,Z4953,Z290,Z290⟩,⟨(R Z1355 u89 89),Z5775,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2327,Z6887,Z2327,Z2327⟩,Z3351⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),Z5175,(R u11 (R (R Z533 u3 3) u9 9) 11),(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨(R u96 Z1560 96),Z6046,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2484 112),Z7086,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3618⟩,⟨⟨Z777,Z5336,Z777,Z777⟩,⟨(R Z1814 u97 97),Z6392,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2936 113),(R (R Z7469 u54 54) u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3868⟩,⟨⟨Z1027,Z5606,Z1027,Z1027⟩,⟨Z2121,(R (R Z6688 u54 54) u118 118),Z2121,Z2121⟩,⟨Z3108,(R (R Z7625 u54 54) u118 118),Z3108,Z3108⟩,Z4741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31647 ok31647)
