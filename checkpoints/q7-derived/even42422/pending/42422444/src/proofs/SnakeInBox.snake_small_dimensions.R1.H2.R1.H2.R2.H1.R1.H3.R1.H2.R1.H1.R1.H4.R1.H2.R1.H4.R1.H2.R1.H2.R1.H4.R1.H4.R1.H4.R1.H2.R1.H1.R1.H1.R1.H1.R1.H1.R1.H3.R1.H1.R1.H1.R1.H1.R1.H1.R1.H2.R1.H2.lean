import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s30558 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 100066497421366) (lf 134153572876356) (lf 548875)) (node (lf 1071961176731410574) (lf 6420169578360718196752) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1728595) (lf 88519813152776) (lf 1728595) (lf 1728595)) (node (lf 136905775456473) (lf 78067875872782) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 783713206245908618) (lf 774704902311346204) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825655849) (lf 9297870667660967264284) (lf 3825655849) (lf 3825655849)) (node (lf 14564368537) (lf 130852689133590) (lf 14564368537) (lf 14564368537)) (node (lf 2105473) (lf 134148203511828) (lf 2105473) (lf 2105473))) (node (node (lf 102814874558611) (lf 837764093187670060) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309039) (lf 8855419026968287068190) (lf 4228309039) (lf 4228309039)) (node (lf 1597603) (lf 17249026170) (lf 1597603) (lf 1597603)) (node (lf 3227941) (lf 945863679390810134) (lf 3227941) (lf 3227941))) (node (node (lf 26940786663461) (lf 1135007172595253302) (lf 26940786663461) (lf 26940786663461)) (node (lf 117661570228418) (lf 9150512897748741242926) (lf 117661570228418) (lf 117661570228418)) (node (lf 132507191877809) (lf 9224263824355973709832) (lf 132507191877809) (lf 132507191877809)) (node (lf 3408225) (lf 945864778902454308) (lf 3408225) (lf 3408225)))) (node (node (node (lf 145138219352073) (lf 837759150552727568) (lf 9003056051943247773766) (lf 145138219352073)) (node (lf 16174686383) (lf 7600842263873569800208) (lf 16174686383) (lf 16174686383)) (node (lf 8929206034056095482002) (lf 10805673996) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13946297033705294348346) (lf 9529753614) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 97316511015053) (lf 756694358199435294) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416524441) (lf 9371765730346996776988) (lf 12416524441) (lf 12416524441)) (node (lf 137453652033690) (lf 108862456250404) (lf 137453652033690) (lf 137453652033690)) (node (lf 3285391) (lf 1126008766681628692) (lf 3285391) (lf 3285391))) (node (node (lf 85835946946058649289785356) (lf 819750800632234030) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516157) (lf 8855392010868080934952) (lf 516157) (lf 516157)) (node (lf 16175145129) (lf 9076428662987640897544) (lf 16175145129) (lf 16175145129)) (node (lf 3359023) (lf 16509747222) (lf 3359023) (lf 3359023))) (node (node (lf 1044936280432255112) (lf 927853684363739212) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 15638143113) (lf 9371900852629469298742) (lf 15638143113) (lf 15638143113)) (node (lf 68727329169461) (lf 639588115450806284) (lf 68727329169461) (lf 68727329169461)) (node (lf 3178861) (lf 1108000964973576228) (lf 3178861) (lf 3178861)))) (node (node (node (lf 10403045515) (lf 774708756306296856) (lf 15972810860) (lf 10403045515)) (node (lf 4094074917) (lf 7600770210677578252312) (lf 4094074917) (lf 4094074917)) (node (lf 1761367) (lf 88520216379406) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 130851414065166) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 46732801187861) (lf 1080953531370700830) (lf 46732801187861) (lf 46732801187861)) (node (lf 137451705696443) (lf 9371927859933582409756) (lf 137451705696443) (lf 137451705696443)) (node (lf 8523604055) (lf 130852689133606) (lf 8523604055) (lf 8523604055)) (node (lf 3375377) (lf 134148204101652) (lf 3375377) (lf 3375377))) (node (node (lf 34636696838159) (lf 1135002774548742190) (lf 34636696838159) (lf 34636696838159)) (node (lf 1515697) (lf 7822230229749414133804) (lf 1515697) (lf 1515697)) (node (lf 68727060930637) (lf 74769206788104) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522881) (lf 1108019656671526934) (lf 3522881) (lf 3522881))) (node (node (lf 1342130966965370890) (lf 1080980469741125716) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 13758922892) (lf 9372062984415078187066) (lf 13758922892) (lf 13758922892)) (node (lf 9298276040563618382004) (lf 693631315676971020) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3211639) (lf 1098986069003108390) (lf 3211639) (lf 3211639)))) (node (node (node (lf 7527046286980976582794) (lf 954846689523949592) (lf 9076870068527682142312) (lf 7527046286980976582794)) (node (lf 31339772698647) (lf 8043618169236979400728) (lf 31339772698647) (lf 31339772698647)) (node (lf 135254427492562) (lf 127554154201108) (lf 135254427492562) (lf 135254427492562)) (node (lf 2089087) (lf 180244) (lf 2089087) (lf 2089087))) (node (node (lf 118759605141657) (lf 954855490918711336) (lf 118759605141657) (lf 118759605141657)) (node (lf 12685107381) (lf 7896017198347805163550) (lf 12685107381) (lf 12685107381)) (node (lf 2105561) (lf 1107994370789785670) (lf 2105561) (lf 2105561)) (node (lf 3490073) (lf 294934) (lf 3490073) (lf 3490073))) (node (node (lf 270361) (lf 1080962877555081268) (lf 270361) (lf 270361)) (node (lf 178125984538690) (lf 9150539918246993887276) (lf 178125984538690) (lf 178125984538690)) (node (lf 132507191861423) (lf 74774038741000) (lf 132507191861423) (lf 132507191861423)) (node (lf 3457359) (lf 134150754304026) (lf 3457359) (lf 3457359))) (node (node (lf 103365905588364) (lf 1144046257687216240) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436465229) (lf 9298239996915272777818) (lf 5436465229) (lf 5436465229)) (node (lf 140204310192311) (lf 127552744914956) (lf 140204310192311) (lf 140204310192311)) (node (lf 3375485) (lf 1108013059601661990) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335429) (lf 734170311808974864) (lf 9002956971651933814852) (lf 1335429)) (node (lf 3288719401) (lf 9371648630159615164432) (lf 3288719401) (lf 3288719401)) (node (lf 1522266157846519874) (lf 1044923633363648520) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 136905641107641) (lf 693632409685639182) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 927837191354310794) (lf 819744752848519196) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825639449) (lf 6641602571436743295004) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 135248588226582) (lf 1794139) (lf 1794139)) (node (lf 1056881) (lf 127550328455188) (lf 1056881) (lf 1056881))) (node (node (lf 120407194820747) (lf 954857684640227372) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341871) (lf 9372026940224896368670) (lf 8523341871) (lf 8523341871)) (node (lf 16443547845) (lf 141302814310504) (lf 16443547845) (lf 16443547845)) (node (lf 3162407) (lf 13288128534) (lf 3162407) (lf 3162407))) (node (node (lf 57727649128487) (lf 918836589504331834) (lf 57727649128487) (lf 57727649128487)) (node (lf 13356277897) (lf 9372080992216517935150) (lf 13356277897) (lf 13356277897)) (node (lf 9445818464106941382832) (lf 135249057988616) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3514795) (lf 1098987168514752548) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92919001391241) (lf 963877532305375248) (lf 9224480031222948347974) (lf 92919001391241)) (node (lf 11879653521) (lf 8043618164838932889616) (lf 11879653521) (lf 11879653521)) (node (lf 64327135158293) (lf 88520215658510) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204713140443) (lf 1107963581577854990) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 97316510998665) (lf 878300893987373086) (lf 97316510998665) (lf 97316510998665)) (node (lf 1531963) (lf 7896044218846057807900) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 127554154201124) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 15972810772) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186381) (lf 918829992434565166) (lf 103914386186381) (lf 103914386186381)) (node (lf 499761) (lf 9298239969427482083368) (lf 499761) (lf 499761)) (node (lf 7449976939) (lf 8559928836122088685576) (lf 7449976939) (lf 7449976939)) (node (lf 3162419) (lf 1098993765584617494) (lf 3162419) (lf 3162419))) (node (node (lf 7181033517) (lf 1080976071694614604) (lf 7181033517) (lf 7181033517)) (node (lf 1044953874094915720) (lf 9372062982216054931510) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 139104664576181) (lf 76968230027276) (lf 139104664576181) (lf 139104664576181)) (node (lf 3375473) (lf 1108013059601661988) (lf 3375473) (lf 3375473)))) (node (node (node (lf 42334217707533) (lf 783709902542848024) (lf 134156391448686) (lf 42334217707533)) (node (lf 7852171301) (lf 6715371531134182948888) (lf 7852171301) (lf 7852171301)) (node (lf 47834326425623) (lf 1157555955648282638) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727732084797) (lf 8781695092272004923406) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 47832447000599) (lf 1144003926154002462) (lf 47832447000599) (lf 47832447000599)) (node (lf 137451705688218) (lf 6862945487022662680606) (lf 137451705688218) (lf 137451705688218)) (node (lf 8523603999) (lf 13154656324) (lf 8523603999) (lf 8523603999)) (node (lf 3490065) (lf 1126035154961088532) (lf 3490065) (lf 3490065))) (node (node (lf 86441664369572614550798358) (lf 819754099167117364) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105521) (lf 9150395803058917769260) (lf 2105521) (lf 2105521)) (node (lf 13429788193594314407980) (lf 74774038626312) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3227973) (lf 84669643391002) (lf 3227973) (lf 3227973))) (node (node (lf 4094009381) (lf 981902377450422358) (lf 4094009381) (lf 4094009381)) (node (lf 12322920488879407095878) (lf 9298113888429124780108) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 2023543) (lf 1071933684510392332) (lf 2023543) (lf 2023543)) (node (lf 3342711) (lf 1107994367903711270) (lf 3342711) (lf 3342711)))) (node (node (node (lf 17043571204107) (lf 1080953530968047640) (lf 17043571204107) (lf 17043571204107)) (node (lf 7986405415) (lf 6198817663272125448220) (lf 7986405415) (lf 7986405415)) (node (lf 5973401685) (lf 130852689133588) (lf 5973401685) (lf 5973401685)) (node (lf 115457138711704186634747998) (lf 130849265860628) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 32437673631771) (lf 1080956280485314600) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058221) (lf 9371765731446508404766) (lf 12685058221) (lf 12685058221)) (node (lf 140751985574048) (lf 14093918290) (lf 140751985574048) (lf 140751985574048)) (node (lf 3440925) (lf 130849265975318) (lf 3440925) (lf 3440925))) (node (node (lf 1319065) (lf 1135006073083625524) (lf 1319065) (lf 1319065)) (node (lf 15369609413) (lf 9372026947921477763116) (lf 15369609413) (lf 15369609413)) (node (lf 1144046262788374734) (lf 1125974681820889096) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3293523) (lf 311332) (lf 3293523) (lf 3293523))) (node (node (lf 3154436111) (lf 1144050655733727352) (lf 3154436111) (lf 3154436111)) (node (lf 5436448785) (lf 9372081016405773746266) (lf 5436448785) (lf 5436448785)) (node (lf 1144050111280234678) (lf 137448349712396) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 3473789) (lf 1108016358136594470) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1335443) (lf 734173610343907344) (lf 127556637229126) (lf 1335443)) (node (lf 3288702993) (lf 7526983229984559317008) (lf 3288702993) (lf 3288702993)) (node (lf 133604958691475) (lf 725157614727577612) (lf 133604958691475) (lf 133604958691475)) (node (lf 9445854497302006923448) (lf 891790796242731022) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 26939175837705) (lf 918823944650850332) (lf 26939175837705) (lf 26939175837705)) (node (lf 8120639513) (lf 9371720694350722990108) (lf 8120639513) (lf 8120639513)) (node (lf 67626072694811) (lf 88521021112346) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105585) (lf 13153894420) (lf 2105585) (lf 2105585))) (node (node (lf 8043618172539944263826) (lf 1080958479508570156) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12819325087) (lf 6715425583125804515368) (lf 12819325087) (lf 12819325087)) (node (lf 197920146980969) (lf 141303619682412) (lf 197920146980969) (lf 197920146980969)) (node (lf 3326247) (lf 1098987168514752534) (lf 3326247) (lf 3326247))) (node (node (lf 57727649128457) (lf 981886984287633466) (lf 57727649128457) (lf 57727649128457)) (node (lf 14564253833) (lf 9298239976024551850036) (lf 14564253833) (lf 14564253833)) (node (lf 16443662547) (lf 9003056017858387312648) (lf 16443662547) (lf 16443662547)) (node (lf 3228003) (lf 15570108452) (lf 3228003) (lf 3228003)))) (node (node (node (lf 756688309946753156) (lf 1116971880478695440) (lf 134154512400466) (lf 756688309946753156)) (node (lf 3959873589) (lf 6346382606463792283672) (lf 3959873589) (lf 3959873589)) (node (lf 102762974726248130400518164) (lf 1157509776159227918) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204578791643) (lf 1071934784022036494) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 7674638256168252850316) (lf 878304192522305566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67624193450011) (lf 9297996768450533867548) (lf 67624193450011) (lf 67624193450011)) (node (lf 8389369933) (lf 130852689133604) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 1044950569250865172) (lf 3514795) (lf 3514795))) (node (node (lf 103364831715468) (lf 963865988708352046) (lf 103364831715468) (lf 103364831715468)) (node (lf 1564857) (lf 7527055302971760164908) (lf 1564857) (lf 1564857)) (node (lf 909419) (lf 74769340989448) (lf 909419) (lf 909419)) (node (lf 3326259) (lf 1099005860212703254) (lf 3326259) (lf 3326259))) (node (node (lf 3959808011) (lf 1144026466477916236) (lf 3959808011) (lf 3959808011)) (node (lf 59928820162629) (lf 8043744288718243676218) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905641205973) (lf 1098955282677137420) (lf 136905641205973) (lf 136905641205973)) (node (lf 3482023) (lf 137447141638180) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112710479093899) (lf 878300893584719896) (lf 137455329034356) (lf 112710479093899)) (node (lf 12617973941) (lf 7822194189957278826520) (lf 12617973941) (lf 12617973941)) (node (lf 103367511432038939215151126) (lf 1125988427059118094) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672658288700) (lf 1125977980356362254) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1252047979033116695) (lf 878297596123529256) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094124061) (lf 6862963501421172195358) (lf 4094124061) (lf 4094124061)) (node (lf 778273) (lf 13288874054) (lf 778273) (lf 778273)) (node (lf 3293461) (lf 1044919782924828694) (lf 3293461) (lf 3293461))) (node (node (lf 855771900802187406) (lf 927840490224205876) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 565315) (lf 7600896322462261133356) (lf 565315) (lf 565315)) (node (lf 69826572574799) (lf 7231817306008113594376) (lf 69826572574799) (lf 69826572574799)) (node (lf 3162439) (lf 1107970178647638042) (lf 3162439) (lf 3162439))) (node (node (lf 7315234829) (lf 1135024764781297750) (lf 7315234829) (lf 7315234829)) (node (lf 131405666967695) (lf 9298239990318203011150) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826975031351) (lf 1071933684510408716) (lf 69826975031351) (lf 69826975031351)) (node (lf 3449251) (lf 15972810790) (lf 3449251) (lf 3449251)))) (node (node (node (lf 25840603750411) (lf 1134996726496591896) (lf 25840603750411) (lf 25840603750411)) (node (lf 12752191671) (lf 6715326497336932417564) (lf 12752191671) (lf 12752191671)) (node (lf 5973385241) (lf 141303753916436) (lf 5973385241) (lf 5973385241)) (node (lf 140204578889967) (lf 10334978068) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 50029859659787) (lf 1134999476013858856) (lf 50029859659787) (lf 50029859659787)) (node (lf 16980091053) (lf 7896044219945569435678) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 2105452) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 108856349081622) (lf 3359007) (lf 3359007))) (node (node (lf 160532187643941) (lf 918834390481076278) (lf 160532187643941) (lf 160532187643941)) (node (lf 15369543813) (lf 8855256906177794457646) (lf 15369543813) (lf 15369543813)) (node (lf 1144045712696787118) (lf 1071931485487153160) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3424597) (lf 134148203528228) (lf 3424597) (lf 3424597))) (node (node (lf 61026049777679) (lf 5829855753602429288464) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948559) (lf 9372081032898448162936) (lf 16174948559) (lf 16174948559)) (node (lf 66528440393785) (lf 8781695091172493295628) (lf 66528440393785) (lf 66528440393785)) (node (lf 3383707) (lf 108864805060676) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 13221568645) (lf 783715955024183312) (lf 135253218738246) (lf 13221568645)) (node (lf 7583703057) (lf 7600833256674315042832) (lf 7583703057) (lf 7583703057)) (node (lf 8929206034056162730178) (lf 725164211797442572) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 69827377979483) (lf 1107963581577740302) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 82209907429036952849072140) (lf 1080953531236483100) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622839) (lf 6862999529118679597084) (lf 16711622839) (lf 16711622839)) (node (lf 16779010258) (lf 1157552657918656538) (lf 16779010258) (lf 16779010258)) (node (lf 3219847) (lf 13288128532) (lf 3219847) (lf 3219847))) (node (node (lf 15944730714125) (lf 1135001675037114412) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325175) (lf 9371765736944066543656) (lf 17114325175) (lf 17114325175)) (node (lf 16712016101) (lf 1126030759531855982) (lf 16712016101) (lf 16712016101)) (node (lf 3244331) (lf 15570108438) (lf 3244331) (lf 3244331))) (node (node (lf 101166882300040) (lf 1080966172667043898) (lf 101166882300040) (lf 101166882300040)) (node (lf 15638143173) (lf 9371783759039157452854) (lf 15638143173) (lf 15638143173)) (node (lf 2007157) (lf 9076870015751124008968) (lf 2007157) (lf 2007157)) (node (lf 3178857) (lf 16509747236) (lf 3178857) (lf 3178857)))) (node (node (node (lf 122891) (lf 702645109250031640) (lf 130857453863016) (lf 122891)) (node (lf 20535787574) (lf 6198817661073102192664) (lf 20535787574) (lf 20535787574)) (node (lf 118761551708356) (lf 141296773939214) (lf 118761551708356) (lf 118761551708356)) (node (lf 9372081034555501134042) (lf 108861181181966) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 14094123155) (lf 963859941058854942) (lf 14094123155) (lf 14094123155)) (node (lf 8254873627) (lf 9298113862040845713436) (lf 8254873627) (lf 8254873627)) (node (lf 6376087631) (lf 2105382) (lf 6376087631) (lf 6376087631)) (node (lf 3293449) (lf 1071984262045827092) (lf 3293449) (lf 3293449))) (node (node (lf 52228882915351) (lf 1080959575597277230) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548473) (lf 6715425585324827770924) (lf 1548473) (lf 1548473)) (node (lf 68727060930667) (lf 1071931485487005704) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408193) (lf 135247849947158) (lf 3408193) (lf 3408193))) (node (node (lf 1342104577880981514) (lf 1144027565989544014) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 114912724033677) (lf 9371927876426256826426) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104664330421) (lf 1071933684510277644) (lf 139104664330421) (lf 139104664330421)) (node (lf 3277173) (lf 13153894438) (lf 3277173) (lf 3277173)))) (node (node (node (lf 112711552966797) (lf 918823944382414872) (lf 9076897078030818508882) (lf 112711552966797)) (node (lf 16376103093) (lf 7896017195049270280216) (lf 16376103093) (lf 16376103093)) (node (lf 135804250415303) (lf 17247272980) (lf 135804250415303) (lf 135804250415303)) (node (lf 140754468946164) (lf 2416099348) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 84628054252200188107210760) (lf 837761900606865448) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107765) (lf 6862972508620426952734) (lf 8389107765) (lf 8389107765)) (node (lf 1056857) (lf 1157552660871446598) (lf 1056857) (lf 1056857)) (node (lf 3375385) (lf 1107970178647539734) (lf 3375385) (lf 3375385))) (node (node (lf 104464343359630) (lf 963869287243235380) (lf 104464343359630) (lf 104464343359630)) (node (lf 1630403) (lf 9371864818334892130348) (lf 1630403) (lf 1630403)) (node (lf 13503521126143666798638) (lf 891787497707962376) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3293511) (lf 9224254827052323602458) (lf 3293511) (lf 3293511))) (node (node (lf 12617908397) (lf 1135026963804553306) (lf 12617908397) (lf 12617908397)) (node (lf 130855844044942) (lf 9372081013107238862932) (lf 130855844044942) (lf 130855844044942)) (node (lf 1684415537855774774) (lf 108861046964236) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3187075) (lf 1098993765584617510) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9961593105864873598986) (lf 711654507528044572) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 135252682408119) (lf 7822131141761518780444) (lf 135252682408119) (lf 135252682408119)) (node (lf 16711885015) (lf 127554154201110) (lf 16711885015) (lf 16711885015)) (node (lf 1153061709118619886) (lf 294932) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10404369013426501148682) (lf 810742501865848876) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228341815) (lf 9297996769550045495326) (lf 4228341815) (lf 4228341815)) (node (lf 1925315) (lf 17248977012) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 130849265991702) (lf 3490079) (lf 3490079))) (node (node (lf 161631296618535) (lf 963877534855512118) (lf 161631296618535) (lf 161631296618535)) (node (lf 179225630400578) (lf 9297996778346138517550) (lf 179225630400578) (lf 179225630400578)) (node (lf 111225898279995991998988336) (lf 8781532959386884407304) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3359067) (lf 13153894436) (lf 3359067) (lf 3359067))) (node (node (lf 104465417232526) (lf 7600743184681767469072) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027432081) (lf 725157614459142152) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955257345633878072) (lf 1107962482066817036) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 3506559) (lf 115461874925636) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 17314627594) (lf 113260637044803) (lf 135253084520516) (lf 17314627594)) (node (lf 130854635823246) (lf 6862891436130552741904) (lf 130854635823246) (lf 130854635823246)) (node (lf 50033618231379) (lf 10805641224) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775456441) (lf 9529622542) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 927828394321764490) (lf 783712101566103580) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825655833) (lf 9371657643955939688476) (lf 3825655833) (lf 3825655833)) (node (lf 2040025) (lf 134151224066070) (lf 2040025) (lf 2040025)) (node (lf 1056895) (lf 107756703236116) (lf 1056895) (lf 1056895))) (node (node (lf 120407060603027) (lf 918828892922937388) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228309023) (lf 9150566932148176764958) (lf 4228309023) (lf 4228309023)) (node (lf 1089999767986520226) (lf 1044950569250865185) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3260709) (lf 1098986069003108374) (lf 3260709) (lf 3260709))) (node (node (lf 31338833174565) (lf 1144014371850010678) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027382981) (lf 9298086850338686091310) (lf 14027382981) (lf 14027382981)) (node (lf 1153054011731804368) (lf 115457848393736) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3440993) (lf 1044943972181000228) (lf 3440993) (lf 3440993)))) (node (node (node (lf 145138219417609) (lf 918823943845543952) (lf 9224416980828165046342) (lf 145138219417609)) (node (lf 11879686313) (lf 8855220860888101011472) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 17248124940) (lf 1744981) (lf 1744981)) (node (lf 13946306040904549089338) (lf 1044913185855143950) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 114908697059469) (lf 774708756708950046) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622825) (lf 7527109337371195686940) (lf 16711622825) (lf 16711622825)) (node (lf 6241869909) (lf 294945) (lf 6241869909) (lf 6241869909)) (node (lf 3293443) (lf 14093533204) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280084) (lf 819750794189783086) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516153) (lf 9298140890235679752232) (lf 516153) (lf 516153)) (node (lf 16712016041) (lf 639585915353808904) (lf 16712016041) (lf 16712016041)) (node (lf 3457327) (lf 16778215446) (lf 3457327) (lf 3457327))) (node (node (lf 1044936280432255112) (lf 954875282128011340) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1044953874766020804) (lf 9371909859828724056118) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1675405039931916340) (lf 639588120148426764) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3244397) (lf 1126015363751493668) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1155085) (lf 774702703288090648) (lf 16375513196) (lf 1155085)) (node (lf 4094074901) (lf 7895918115857467949080) (lf 4094074901) (lf 4094074901)) (node (lf 48934106587207) (lf 1071934784021995534) (lf 48934106587207) (lf 48934106587207)) (node (lf 9372076526007534436538) (lf 135249460641806) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1243039680132481045) (lf 1116982328389730334) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1126004373065261210) (lf 9372026939125384740892) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376054815) (lf 141303619682342) (lf 6376054815) (lf 6376054815)) (node (lf 3408145) (lf 1108016358136594452) (lf 3408145) (lf 3408145))) (node (node (lf 52228882882575) (lf 1135014320159031342) (lf 52228882882575) (lf 52228882882575)) (node (lf 1515681) (lf 7896017206044386557996) (lf 1515681) (lf 1515681)) (node (lf 68727060930605) (lf 74769341005832) (lf 68727060930605) (lf 68727060930605)) (node (lf 3547567) (lf 1126035154961088534) (lf 3547567) (lf 3547567))) (node (node (lf 1417261) (lf 1117009266760155220) (lf 1417261) (lf 1417261)) (node (lf 114362968211596) (lf 9372080998813587701818) (lf 114362968211596) (lf 114362968211596)) (node (lf 9150688575524852891828) (lf 891789696731217932) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3252619) (lf 1107993268392067110) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7527046286980775231620) (lf 963859940656201752) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228309031) (lf 7896134288639582126104) (lf 4228309031) (lf 4228309031)) (node (lf 135254427492550) (lf 141302814277652) (lf 135254427492550) (lf 135254427492550)) (node (lf 69827243729007) (lf 115454224023572) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 972878685320454280) (lf 963862690173468712) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107373) (lf 8043591150937750011934) (lf 12685107373) (lf 12685107373)) (node (lf 1777825) (lf 1126008769299300422) (lf 1777825) (lf 1777825)) (node (lf 3522841) (lf 115454224138262) (lf 3522841) (lf 3522841))) (node (node (lf 270353) (lf 1080962874132160564) (lf 270353) (lf 270353)) (node (lf 178126521409602) (lf 9298113870836938735660) (lf 178126521409602) (lf 178126521409602)) (node (lf 140203773485263) (lf 1071931485487136776) (lf 140203773485263) (lf 140203773485263)) (node (lf 3162451) (lf 137449289236506) (lf 3162451) (lf 3162451))) (node (node (lf 1433647) (lf 1144046259834699888) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 9372026973210245202010) (lf 7583965263) (lf 7583965263)) (node (lf 1144050661371822294) (lf 9396125708) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 3391869) (lf 1126027458379579430) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204363) (lf 684626312694005776) (lf 1044942872938086468) (lf 1204363)) (node (lf 3288719377) (lf 6346391609265000529936) (lf 3288719377) (lf 3288719377)) (node (lf 120410953392339) (lf 141296371859464) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445854497302812360920) (lf 78067741671438) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1187857) (lf 837759151358033948) (lf 1187857) (lf 1187857)) (node (lf 8120639541) (lf 6862963500321660567580) (lf 8120639541) (lf 8120639541)) (node (lf 67626206978075) (lf 141303753916438) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105599) (lf 134148203528212) (lf 2105599) (lf 2105599))) (node (node (lf 120409073901723) (lf 963864889196724268) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341855) (lf 9372080983420424912926) (lf 8523341855) (lf 8523341855)) (node (lf 134155989721284) (lf 1157559260223012968) (lf 134155989721284) (lf 134155989721284)) (node (lf 3211559) (lf 945864778902454294) (lf 3211559) (lf 3211559))) (node (node (lf 57727112241161) (lf 927843788759089210) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638077639) (lf 7896026217641687826484) (lf 15638077639) (lf 15638077639)) (node (lf 1153054011328954544) (lf 137448081276936) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3539297) (lf 1107994367903711268) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10268844169) (lf 981874338628845584) (lf 127557442535506) (lf 10268844169)) (node (lf 16174686377) (lf 7600977371862391160848) (lf 16174686377) (lf 16174686377)) (node (lf 48933972254741) (lf 141296773791758) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204713140411) (lf 9529769998) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 114908697043081) (lf 819744752982736926) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094124059) (lf 8043618171436002656284) (lf 4094124059) (lf 4094124059)) (node (lf 6241820749) (lf 141302814277668) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 16375513108) (lf 3416479) (lf 3416479))) (node (node (lf 87971467575436) (lf 927837191689322542) (lf 87971467575436) (lf 87971467575436)) (node (lf 466993) (lf 9372026945722454507560) (lf 466993) (lf 466993)) (node (lf 8255283307) (lf 8781289765007005958152) (lf 8255283307) (lf 8255283307)) (node (lf 3195187) (lf 1108000964973576214) (lf 3195187) (lf 3195187))) (node (node (lf 3959791627) (lf 1117004868713644108) (lf 3959791627) (lf 3959791627)) (node (lf 1044953874766020744) (lf 9372080996614564446262) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 139104933028069) (lf 9395404812) (lf 139104933028069) (lf 139104933028069)) (node (lf 3408241) (lf 1126027458379579428) (lf 3408241) (lf 3408241)))) (node (node (node (lf 42334217805837) (lf 878297595049787416) (lf 135255903092846) (lf 42334217805837)) (node (lf 7852171285) (lf 7895963151853741735960) (lf 7852171285) (lf 7852171285)) (node (lf 65426781003799) (lf 1098966829294845966) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727732019261) (lf 9003056021156922195982) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 47832447049751) (lf 774711505823563816) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 7895963155152276619294) (lf 1548349) (lf 1548349)) (node (lf 778333) (lf 17248583748) (lf 778333) (lf 778333)) (node (lf 3522833) (lf 84664945688598) (lf 3522833) (lf 3522833))) (node (node (lf 86441664369572614550798350) (lf 878301994975412276) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105505) (lf 9297969755648862617644) (lf 2105505) (lf 2105505)) (node (lf 13429734148749316948012) (lf 1071931485487022088) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3260741) (lf 882790193923670042) (lf 3260741) (lf 3260741))) (node (node (lf 3020201997) (lf 1080981569252753494) (lf 3020201997) (lf 3020201997)) (node (lf 12322920488879407095822) (lf 9298239989218691383372) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 69827109511255) (lf 1098955282677268492) (lf 69827109511255) (lf 69827109511255)) (node (lf 3375481) (lf 14093533222) (lf 3375481) (lf 3375481)))) (node (node (node (lf 25840603766799) (lf 1080947480969371672) (lf 25840603766799) (lf 25840603766799)) (node (lf 7986405399) (lf 6346391615862070296604) (lf 7986405399) (lf 7986405399)) (node (lf 8120901719) (lf 134151224066068) (lf 8120901719) (lf 8120901719)) (node (lf 115457138711704186634616894) (lf 134148203397140) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 50029859676187) (lf 1080956277062393896) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058205) (lf 7527109338470707314718) (lf 12685058205) (lf 12685058205)) (node (lf 876611) (lf 17248698450) (lf 876611) (lf 876611)) (node (lf 3473693) (lf 134148203511830) (lf 3473693) (lf 3473693))) (node (node (lf 1319057) (lf 1144013272338382900) (lf 1319057) (lf 1319057)) (node (lf 13758931077) (lf 9298276000423524368428) (lf 13758931077) (lf 13758931077)) (node (lf 1144046262788374702) (lf 9127116808) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3342675) (lf 127550328455204) (lf 3342675) (lf 3342675))) (node (node (lf 7449468967) (lf 1144052854756982908) (lf 7449468967) (lf 7449468967)) (node (lf 7583965201) (lf 9298276037806919712880) (lf 7583965201) (lf 7583965201)) (node (lf 2039929) (lf 945832894810177548) (lf 2039929) (lf 2039929)) (node (lf 3506557) (lf 1108019656671526950) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597587) (lf 756694357259911184) (lf 13288439878) (lf 1597587)) (node (lf 7583703085) (lf 8043492064049366286352) (lf 7583703085) (lf 7583703085)) (node (lf 133605361377491) (lf 1157503178955145228) (lf 133605361377491) (lf 133605361377491)) (node (lf 9445854496202495295672) (lf 9529638926) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 44531361882121) (lf 927827290380328988) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639157) (lf 6862972507520915324956) (lf 12416639157) (lf 12416639157)) (node (lf 12765696389844770185298) (lf 891801247240732698) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3162371) (lf 1044942872669356052) (lf 3162371) (lf 3162371))) (node (node (lf 8043618172539944263818) (lf 1080958476085649452) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114325179) (lf 7822230227550390878248) (lf 17114325179) (lf 17114325179)) (node (lf 197919610052648) (lf 141303753916524) (lf 197919610052648) (lf 197919610052648)) (node (lf 3522857) (lf 1107994367903711254) (lf 3522857) (lf 3522857))) (node (node (lf 89464347826477860678582280) (lf 981886979388497978) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15637995657) (lf 9372026952319524274228) (lf 15637995657) (lf 15637995657)) (node (lf 16846348531) (lf 9076842994153359736840) (lf 16846348531) (lf 16846348531)) (node (lf 3260771) (lf 884772) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1138699) (lf 1134996725959720976) (lf 135254024044626) (lf 1138699)) (node (lf 168229171806260) (lf 6862891440528599253016) (lf 168229171806260) (lf 168229171806260)) (node (lf 119311307530437) (lf 78073982910478) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204578791611) (lf 1098956382188912654) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 7674638256168252850312) (lf 918823944785068062) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 483355) (lf 9371783744745506291740) (lf 483355) (lf 483355)) (node (lf 6241755165) (lf 134151224066084) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 1098993765584617492) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 963877534318641198) (lf 1302559) (lf 1302559)) (node (lf 1564849) (lf 7600842279266732589100) (lf 1564849) (lf 1564849)) (node (lf 1007723) (lf 891787497707831304) (lf 1007723) (lf 1007723)) (node (lf 3391797) (lf 1108013059601661974) (lf 3391797) (lf 3391797))) (node (node (lf 7181131823) (lf 963883580894396494) (lf 7181131823) (lf 7181131823)) (node (lf 59929625468997) (lf 8855419042361449857082) (lf 59929625468997) (lf 59929625468997)) (node (lf 136905641074869) (lf 1107962482066096140) (lf 136905641074869) (lf 136905641074869)) (node (lf 3506545) (lf 1108016358136594468) (lf 3506545) (lf 3506545)))) (node (node (node (lf 95118293082253) (lf 819744752580083736) (lf 137455463252086) (lf 95118293082253)) (node (lf 134153036562613) (lf 8043555118842196099096) (lf 134153036562613) (lf 134153036562613)) (node (lf 103367511432038939215052822) (lf 1157562552718147598) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672121417788) (lf 9003083042754686468110) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13745439023113) (lf 810740302842593320) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107771) (lf 7527046288075924013086) (lf 8389107771) (lf 8389107771)) (node (lf 761945) (lf 13288611910) (lf 761945) (lf 761945)) (node (lf 3211543) (lf 84669643309078) (lf 3211543) (lf 3211543))) (node (node (lf 87971601793166) (lf 927840484519862324) (lf 87971601793166) (lf 87971601793166)) (node (lf 581699) (lf 8043618180232095678508) (lf 581699) (lf 581699)) (node (lf 69826572574767) (lf 84671522357256) (lf 69826572574767) (lf 69826572574767)) (node (lf 3211591) (lf 1125984577425555482) (lf 3211591) (lf 3211591))) (node (node (lf 59927477723173) (lf 1144031964036055126) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405532684431) (lf 9372081009808703979598) (lf 131405532684431) (lf 131405532684431)) (node (lf 1684415537923154006) (lf 1107962482066243596) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3473785) (lf 16375513126) (lf 3473785) (lf 3473785)))) (node (node (node (lf 43432789794827) (lf 1134990677303123992) (lf 43432789794827) (lf 43432789794827)) (node (lf 135252682408119) (lf 6862900449926877265948) (lf 135252682408119) (lf 135252682408119)) (node (lf 8120901657) (lf 1318934) (lf 8120901657) (lf 8120901657)) (node (lf 140204578889919) (lf 2550431764) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 50031738740763) (lf 1134999473396146216) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091037) (lf 8043618172535514284062) (lf 16980091037) (lf 16980091037)) (node (lf 1876163) (lf 15973228654) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 311318) (lf 3408159) (lf 3408159))) (node (node (lf 160532187676709) (lf 927841589735833654) (lf 160532187676709) (lf 160532187676709)) (node (lf 8412670172895966150788) (lf 9371765740242601426990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1974385) (lf 1107960283042988040) (lf 1974385) (lf 1974385)) (node (lf 3359063) (lf 135247849373732) (lf 3359063) (lf 3359063))) (node (node (lf 91277957943850287122137102) (lf 6346364587667236257808) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448465) (lf 2105377) (lf 14027448465) (lf 14027448465)) (node (lf 66528306077753) (lf 9076842996352382992396) (lf 66528306077753) (lf 66528306077753)) (node (lf 3408255) (lf 8560181070686570725444) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 13221601413) (lf 878297594512916496) (lf 137452242026566) (lf 13221601413)) (node (lf 11879702701) (lf 9371720687753653223440) (lf 11879702701) (lf 11879702701)) (node (lf 8043744303020015894674) (lf 88520081571852) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69827377979451) (lf 84671925010446) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 82209907429036952849072136) (lf 1116982328255512604) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622761) (lf 8043591149838238384156) (lf 12416622761) (lf 12416622761)) (node (lf 14698561690) (lf 1071945232335880218) (lf 14698561690) (lf 14698561690)) (node (lf 3227907) (lf 945864778902454292) (lf 3227907) (lf 3227907))) (node (node (lf 51129237069845) (lf 1135001672419401772) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819226783) (lf 8043618178033072422952) (lf 12819226783) (lf 12819226783)) (node (lf 15638241449) (lf 76974940848136) (lf 15638241449) (lf 15638241449)) (node (lf 3260715) (lf 884758) (lf 3260715) (lf 3260715))) (node (node (lf 127555698294953) (lf 1116994973108994106) (lf 127555698294953) (lf 127555698294953)) (node (lf 14564237449) (lf 9371864823832450269238) (lf 14564237449) (lf 14564237449)) (node (lf 68727597867093) (lf 9224443968341068857352) (lf 68727597867093) (lf 68727597867093)) (node (lf 3211625) (lf 16778215460) (lf 3211625) (lf 3211625)))) (node (node (node (lf 221195) (lf 734173610880778264) (lf 134155988795496) (lf 221195)) (node (lf 1482805) (lf 6420178589958019465240) (lf 1482805) (lf 1482805)) (node (lf 134154915848402) (lf 10805690382) (lf 134154915848402) (lf 134154915848402)) (node (lf 9372081034555501134010) (lf 115458251046926) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 29139004497941) (lf 963877533244899358) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001394393243) (lf 8855419025868775440412) (lf 138001394393243) (lf 138001394393243)) (node (lf 8523604059) (lf 127550328455201) (lf 8523604059) (lf 8523604059)) (node (lf 3178765) (lf 1099005860212703252) (lf 3178765) (lf 3178765))) (node (node (lf 34636696870927) (lf 1080971124630487086) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548465) (lf 6862999537914772619308) (lf 1548465) (lf 1548465)) (node (lf 68726792478797) (lf 1098953083653881864) (lf 68726792478797) (lf 68726792478797)) (node (lf 3440961) (lf 1099009158747635734) (lf 3440961) (lf 3440961))) (node (node (lf 1342130966965370924) (lf 963886879429279828) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 13960323268) (lf 9298239979323086733370) (lf 13960323268) (lf 13960323268)) (node (lf 134705544077493) (lf 1107962482066112524) (lf 134705544077493) (lf 134705544077493)) (node (lf 3309941) (lf 945863679390810150) (lf 3309941) (lf 3309941)))) (node (node (node (lf 6346382602072256233604) (lf 927831143637172248) (lf 9224480037820018114642) (lf 6346382602072256233604)) (node (lf 134153036562613) (lf 7600878297068635340824) (lf 134153036562613) (lf 134153036562613)) (node (lf 135804116164807) (lf 10804838420) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609606975676) (lf 2550317076) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 84628054252200188107194376) (lf 918826693899681832) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094009373) (lf 8855220868584682405918) (lf 4094009373) (lf 4094009373)) (node (lf 729121) (lf 108862456561734) (lf 729121) (lf 729121)) (node (lf 3408153) (lf 1125984577425457174) (lf 3408153) (lf 3408153))) (node (node (lf 1318945) (lf 963877534721294388) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 8855364991469339918380) (lf 1728707) (lf 1728707)) (node (lf 140203907735787) (lf 9127100424) (lf 140203907735787) (lf 140203907735787)) (node (lf 3342663) (lf 108861986488346) (lf 3342663) (lf 3342663))) (node (node (lf 11812577420) (lf 1117024659922944112) (lf 11812577420) (lf 11812577420)) (node (lf 1071971074416623758) (lf 9298239994716249522262) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 140204444672215) (lf 891789699281633292) (lf 140204444672215) (lf 140204444672215)) (node (lf 3219847) (lf 1108000964973576230) (lf 3219847) (lf 3219847)))) (node (node (node (lf 96217938927759) (lf 878288799225069596) (lf 96217938927759) (lf 96217938927759)) (node (lf 16510337207) (lf 7895918118056491204636) (lf 16510337207) (lf 16510337207)) (node (lf 14564384921) (lf 141302814277654) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118619838) (lf 115454224138260) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 87421711769747) (lf 878300894926897196) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341807) (lf 9371783745845017919518) (lf 4228341807) (lf 4228341807)) (node (lf 1925283) (lf 16510099574) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 134148203528214) (lf 3522847) (lf 3522847))) (node (node (lf 161631833489447) (lf 981884785264377910) (lf 161631833489447) (lf 161631833489447)) (node (lf 179226167271490) (lf 9371783754641110941742) (lf 179226167271490) (lf 179226167271490)) (node (lf 111225898279995991730552880) (lf 9002893888271801679880) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3391835) (lf 945863679390810148) (lf 3391835) (lf 3391835))) (node (node (lf 130854635831471) (lf 7895891089861657165840) (lf 130854635831471) (lf 130854635831471)) (node (lf 1974481) (lf 141296371138568) (lf 1974481) (lf 1974481)) (node (lf 136905775554793) (lf 1125976880844734476) (lf 136905775554793) (lf 136905775554793)) (node (lf 3539327) (lf 127556503011396) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 1138821) (lf 131952334995523) (lf 137452107808836) (lf 1138821)) (node (lf 1450033) (lf 7600761199080276983824) (lf 1450033) (lf 1450033)) (node (lf 1522263958689046594) (lf 17248092168) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 136905775325369) (lf 1071934784021889038) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 927837190414786698) (lf 878297595318222876) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639543) (lf 6715371533333206204444) (lf 8120639543) (lf 8120639543)) (node (lf 1777817) (lf 141303619682326) (lf 1777817) (lf 1777817)) (node (lf 1056893) (lf 311316) (lf 1056893) (lf 1056893))) (node (node (lf 102814874558603) (lf 927836092177694764) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341879) (lf 9298140884738121613342) (lf 8523341879) (lf 8523341879)) (node (lf 16443580645) (lf 141301337915474) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 1107993268392067094) (lf 3309861) (lf 3309861))) (node (node (lf 22542605918217) (lf 1144014369366499382) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564253893) (lf 9371873826633658515502) (lf 14564253893) (lf 14564253893)) (node (lf 1153054011731804336) (lf 127552476479496) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 3473761) (lf 108858899480612) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9731907717) (lf 927831143100301328) (lf 9076870049835984470086) (lf 9731907717)) (node (lf 11879686289) (lf 9371765723749927010320) (lf 11879686289) (lf 11879686289)) (node (lf 64327135158341) (lf 141296640294924) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204713140467) (lf 78072573624334) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 114908697059465) (lf 783715955963707422) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622809) (lf 7600896313666168111132) (lf 16711622809) (lf 16711622809)) (node (lf 6241869901) (lf 1318948) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 15570108436) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280076) (lf 837765199141748782) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516145) (lf 9371927866530652176424) (lf 516145) (lf 516145)) (node (lf 1117024664621449384) (lf 639585916293333000) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3506479) (lf 1044950569250865174) (lf 3506479) (lf 3506479))) (node (node (lf 3959808045) (lf 963882481382768716) (lf 3959808045) (lf 3959808045)) (node (lf 972891882010476680) (lf 9371927874227233570870) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1675407238955171892) (lf 8781289767206029213708) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3244399) (lf 127550597431332) (lf 3244399) (lf 3244399)))) (node (node (node (lf 24740957921293) (lf 878296495538143256) (lf 16509747308) (lf 24740957921293)) (node (lf 7852236853) (lf 8043492068447412797464) (lf 7852236853) (lf 7852236853)) (node (lf 52232641470535) (lf 1071945231530573838) (lf 52232641470535) (lf 52232641470535)) (node (lf 2072701) (lf 137448483930126) (lf 2072701) (lf 2072701))) (node (node (lf 30238650343447) (lf 1116979577060089886) (lf 30238650343447) (lf 30238650343447)) (node (lf 1126004373065261210) (lf 9372080982320913285148) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8523604047) (lf 135250735710246) (lf 8523604047) (lf 8523604047)) (node (lf 3440913) (lf 1108019656671526932) (lf 3440913) (lf 3440913))) (node (node (lf 52231030431767) (lf 1144009973803499566) (lf 52231030431767) (lf 52231030431767)) (node (lf 2105529) (lf 8043591158634331406380) (lf 2105529) (lf 2105529)) (node (lf 62129722466349) (lf 9126985736) (lf 62129722466349) (lf 62129722466349)) (node (lf 3178821) (lf 891797393312612378) (lf 3178821) (lf 3178821))) (node (node (lf 3288703013) (lf 1117009263874179139) (lf 3288703013) (lf 3288703013)) (node (lf 1695823) (lf 8855365009061525962828) (lf 1695823) (lf 1695823)) (node (lf 9298262528114529304756) (lf 9395535884) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3277175) (lf 13288128550) (lf 3277175) (lf 3277175)))) (node (node (node (lf 7527046286980976582788) (lf 963853888912908312) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7986470967) (lf 9372026936926361485336) (lf 7986470967) (lf 7986470967)) (node (lf 135254360342726) (lf 10805411860) (lf 135254360342726) (lf 135254360342726)) (node (lf 69827243663423) (lf 127550328324116) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 972878685320454280) (lf 981877088682983464) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107357) (lf 6863008537417445982238) (lf 12685107357) (lf 12685107357)) (node (lf 2105553) (lf 14093533217) (lf 2105553) (lf 2105553)) (node (lf 3277083) (lf 127550328438806) (lf 3277083) (lf 3277083))) (node (node (lf 1319071) (lf 1116991674574110772) (lf 1319071) (lf 1319071)) (node (lf 1459212463857246274) (lf 9150666019036560490540) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 140203773485231) (lf 1098953083654012936) (lf 140203773485231) (lf 140203773485231)) (node (lf 3195219) (lf 9224480007033692536858) (lf 3195219) (lf 3195219))) (node (node (lf 3288719399) (lf 1135043456478969976) (lf 3288719399) (lf 3288719399)) (node (lf 5436465169) (lf 9298276025712291807322) (lf 5436465169) (lf 5436465169)) (node (lf 1144050661371822262) (lf 134149814779916) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 3416479) (lf 135247849947174) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335435) (lf 734172510832263184) (lf 1098986069003436100) (lf 1335435)) (node (lf 7583703087) (lf 6420178585559972954128) (lf 7583703087) (lf 7583703087)) (node (lf 118211795902611) (lf 1157559253780561928) (lf 118211795902611) (lf 118211795902611)) (node (lf 9445854497302812360888) (lf 78067875889166) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 9346855575561) (lf 837755297094647836) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825541145) (lf 7527046286976412385308) (lf 3825541145) (lf 3825541145)) (node (lf 52232909905947) (lf 137449758998550) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105597) (lf 135247849373716) (lf 2105597) (lf 2105597))) (node (node (lf 6862900449933387776138) (lf 981879287706239020) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325111) (lf 6641602578033813061672) (lf 12819325111) (lf 12819325111)) (node (lf 1908841) (lf 1108013059601661985) (lf 1908841) (lf 1908841)) (node (lf 3260711) (lf 1044943972181000214) (lf 3260711) (lf 3260711))) (node (node (lf 57727649128485) (lf 954865386523361338) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027382921) (lf 8043618184630142189620) (lf 14027382921) (lf 14027382921)) (node (lf 16577896691) (lf 8560235080896750436360) (lf 16577896691) (lf 16577896691)) (node (lf 3162467) (lf 1126008766681628708) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11342585993) (lf 1080953530431176720) (lf 14093746258) (lf 11342585993)) (node (lf 16174686353) (lf 9372080975723843518480) (lf 16174686353) (lf 16174686353)) (node (lf 64327135043605) (lf 88520215674894) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105067163867) (lf 1044913185855160334) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 114910844559501) (lf 837759151492251678) (lf 114910844559501) (lf 114910844559501)) (node (lf 67624059232283) (lf 8855274910680699322396) (lf 67624059232283) (lf 67624059232283)) (node (lf 8389369941) (lf 10805411876) (lf 8389369941) (lf 8389369941)) (node (lf 3449251) (lf 16509747220) (lf 3449251) (lf 3449251))) (node (node (lf 103364831715482) (lf 927848737299611694) (lf 103364831715482) (lf 103364831715482)) (node (lf 96718788214909369626001440) (lf 9372080988917983051816) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 893035) (lf 74768267247624) (lf 893035) (lf 893035)) (node (lf 3277107) (lf 1126015363751493654) (lf 3277107) (lf 3277107))) (node (node (lf 7181131821) (lf 1135019267223158860) (lf 7181131821) (lf 7181131821)) (node (lf 1044953874766004360) (lf 8043708259921224646714) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 139104933028053) (lf 76973061865484) (lf 139104933028053) (lf 139104933028053)) (node (lf 3441009) (lf 134148204101668) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9887797121270329483274) (lf 810737553325326360) (lf 137454926381166) (lf 9887797121270329483274)) (node (lf 64324987297813) (lf 6641602569237720039448) (lf 64324987297813) (lf 64324987297813)) (node (lf 52232641372183) (lf 1107974028549603342) (lf 52232641372183) (lf 52232641372183)) (node (lf 68727329366077) (lf 9076842997451894620174) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1252047977422454807) (lf 774711499381112872) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094124085) (lf 6420241643651337650206) (lf 4094124085) (lf 4094124085)) (node (lf 778321) (lf 141300398391364) (lf 778321) (lf 778321)) (node (lf 3178773) (lf 891797393312530454) (lf 3178773) (lf 3178773))) (node (node (lf 86441664369572614550765582) (lf 837768497676632116) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9445588753034933305504) (lf 9371756731943835041836) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1957999) (lf 1107960283042856968) (lf 1957999) (lf 1957999)) (node (lf 3293509) (lf 10335076378) (lf 3293509) (lf 3293509))) (node (node (lf 7315234853) (lf 1117010366271782998) (lf 7315234853) (lf 7315234853)) (node (lf 100949364644900102929432590) (lf 9372026965513663807564) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69827109511223) (lf 9395552268) (lf 69827109511223) (lf 69827109511223)) (node (lf 3408249) (lf 15570108454) (lf 3408249) (lf 3408249)))) (node (node (node (lf 43432789811215) (lf 1116982327987077144) (lf 43432789811215) (lf 43432789811215)) (node (lf 34638307581975) (lf 6420178592157042720796) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401625) (lf 141303619682324) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711704186097745982) (lf 135247849242644) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 50029725442059) (lf 1116985077504344104) (lf 50029725442059) (lf 50029725442059)) (node (lf 16980091061) (lf 7600896314765679738910) (lf 16980091061) (lf 16980091061)) (node (lf 23757406274) (lf 17248878696) (lf 23757406274) (lf 23757406274)) (node (lf 3490077) (lf 135247849357334) (lf 3490077) (lf 3490077))) (node (node (lf 29140078370853) (lf 837769597188259894) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369674949) (lf 9372080991117006307372) (lf 15369674949) (lf 15369674949)) (node (lf 1080995317913600174) (lf 1044909887320277000) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3375445) (lf 7248068644) (lf 3375445) (lf 3375445))) (node (node (lf 7449600047) (lf 1144052856904466556) (lf 7449600047) (lf 7449600047)) (node (lf 14027448525) (lf 9372063014101892137072) (lf 14027448525) (lf 14027448525)) (node (lf 66528440393833) (lf 9076743917160580661260) (lf 66528440393833) (lf 66528440393833)) (node (lf 3539325) (lf 1126034055449444390) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 873787397950750852) (lf 756683906732064784) (lf 130855172161606) (lf 873787397950750852)) (node (lf 3288670225) (lf 6420241635954756255760) (lf 3288670225) (lf 3288670225)) (node (lf 120410953375891) (lf 76974471151628) (lf 120410953375891) (lf 120410953375891)) (node (lf 2056315) (lf 945833992576483342) (lf 2056315) (lf 2056315))) (node (node (lf 44533509398537) (lf 954852741669879836) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416639145) (lf 7527055294175667142684) (lf 12416639145) (lf 12416639145)) (node (lf 12765696389844770185242) (lf 10805788698) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3187075) (lf 107759387836436) (lf 3187075) (lf 3187075))) (node (node (lf 8043618171440365453450) (lf 1116987276527599660) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819292335) (lf 7896026211044618059816) (lf 12819292335) (lf 12819292335)) (node (lf 197920146923560) (lf 137449758998636) (lf 197920146923560) (lf 197920146923560)) (node (lf 3162411) (lf 1126008766681628694) (lf 3162411) (lf 3162411))) (node (node (lf 89464347826477860678565896) (lf 981891933633462330) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15638077637) (lf 9372080995515052818484) (lf 15638077637) (lf 15638077637)) (node (lf 16577880275) (lf 1125974681821478920) (lf 16577880275) (lf 16577880275)) (node (lf 3309923) (lf 15972810788) (lf 3309923) (lf 3309923)))) (node (node (node (lf 106507) (lf 1144003925214478352) (lf 137453047332946) (lf 106507)) (node (lf 20535754804) (lf 7526974227183351070744) (lf 20535754804) (lf 20535754804)) (node (lf 134704738771155) (lf 88520215805966) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204578660539) (lf 107761669537806) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7674638256168252833928) (lf 927831144039825438) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1007675) (lf 7822338307344378200092) (lf 1007675) (lf 1007675)) (node (lf 8389369885) (lf 141303619682340) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 1126015363751493652) (lf 3178761) (lf 3178761))) (node (node (lf 17044242358287) (lf 981891932828155950) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564833) (lf 8855220876281263800364) (lf 1564833) (lf 1564833)) (node (lf 16846282987) (lf 9126969352) (lf 16846282987) (lf 16846282987)) (node (lf 3350935) (lf 1126027458379579414) (lf 3350935) (lf 3350935))) (node (node (lf 7181033483) (lf 1080977171206242382) (lf 7181033483) (lf 7181033483)) (node (lf 59928551661581) (lf 9150566947541339553850) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664461525) (lf 9395421196) (lf 139104664461525) (lf 139104664461525)) (node (lf 3539313) (lf 1126034055449444388) (lf 3539313) (lf 3539313)))) (node (node (node (lf 112710479126669) (lf 837759151089598488) (lf 8781695129655400267858) (lf 112710479126669)) (node (lf 134153036562613) (lf 7600842268271616311320) (lf 134153036562613) (lf 134153036562613)) (node (lf 119311441748167) (lf 17247158292) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792886373586534460) (lf 9076870019049658892302) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 31337759301653) (lf 810740296400142376) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094074925) (lf 8043555122140730982430) (lf 4094074925) (lf 4094074925)) (node (lf 761937) (lf 17248600134) (lf 761937) (lf 761937)) (node (lf 3277079) (lf 1071941381091704854) (lf 3277079) (lf 3277079))) (node (node (lf 104464343359642) (lf 954862087988478004) (lf 104464343359642) (lf 104464343359642)) (node (lf 680003) (lf 7600977387255553949740) (lf 680003) (lf 680003)) (node (lf 62129856700463) (lf 74769341120520) (lf 62129856700463) (lf 62129856700463)) (node (lf 3227975) (lf 7305793443383040573466) (lf 3227975) (lf 3227975))) (node (node (lf 59926403915789) (lf 1080983768276009050) (lf 59926403915789) (lf 59926403915789)) (node (lf 130855844044998) (lf 9298239993616737894484) (lf 130855844044998) (lf 130855844044998)) (node (lf 1684415537923153974) (lf 107761535320076) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3506553) (lf 16509747238) (lf 3506553) (lf 3506553)))) (node (node (node (lf 43433863536651) (lf 1144003925751349272) (lf 43433863536651) (lf 43433863536651)) (node (lf 135252682408119) (lf 7526983236581629083676) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564384981) (lf 2105366) (lf 14564384981) (lf 14564384981)) (node (lf 140204578824383) (lf 107756703219732) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 50031738707979) (lf 1144006675268616232) (lf 50031738707979) (lf 50031738707979)) (node (lf 9298010295745849426076) (lf 8855274911780210950174) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1876131) (lf 17248927854) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 115454224154646) (lf 3440927) (lf 3440927))) (node (node (lf 30239724216359) (lf 954863187500105782) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 7896044228741662457902) (lf 1630279) (lf 1630279)) (node (lf 62129856946281) (lf 107761266884616) (lf 62129856946281) (lf 62129856946281)) (node (lf 3424599) (lf 137447141064740) (lf 3424599) (lf 3424599))) (node (node (lf 131403519221903) (lf 6420151563962208682000) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712333) (lf 141302814277665) (lf 1712333) (lf 1712333)) (node (lf 113643749955258445950812216) (lf 1071933684510982156) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3441023) (lf 891820485607211076) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1122313) (lf 810737552788455440) (lf 8560235114981610897478) (lf 1122313)) (node (lf 11879702697) (lf 6715398548333900709904) (lf 11879702697) (lf 11879702697)) (node (lf 8929188018558074372242) (lf 141296639705100) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727731871803) (lf 9224065669270903930894) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 82209907429036952849055752) (lf 1134996726765027356) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622745) (lf 8855247889082935050268) (lf 12416622745) (lf 12416622745)) (node (lf 137453652033690) (lf 1157555956453589018) (lf 137453652033690) (lf 137453652033690)) (node (lf 3252619) (lf 1044943972181000212) (lf 3252619) (lf 3252619))) (node (node (lf 51129237069837) (lf 1144008874291871788) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325167) (lf 9297996775047603634216) (lf 17114325167) (lf 17114325167)) (node (lf 16712081641) (lf 630578721870413832) (lf 16712081641) (lf 16712081641)) (node (lf 3309867) (lf 15972810774) (lf 3309867) (lf 3309867))) (node (node (lf 127555161366664) (lf 1135009371618508858) (lf 127555161366664) (lf 127555161366664)) (node (lf 15637979273) (lf 7896134305132256542774) (lf 15637979273) (lf 15637979273)) (node (lf 68727597867061) (lf 9224470989938833129480) (lf 68727597867061) (lf 68727597867061)) (node (lf 3309929) (lf 115455969345572) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9597722763) (lf 711652308504789016) (lf 135255500439656) (lf 9597722763)) (node (lf 3825639461) (lf 6641539518842936737816) (lf 3825639461) (lf 3825639461)) (node (lf 134154714497220) (lf 17248141326) (lf 134154714497220) (lf 134154714497220)) (node (lf 9372081034555501002938) (lf 127552879132686) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 46731190542357) (lf 981874339568369694) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001528610971) (lf 9150566931048665137180) (lf 138001528610971) (lf 138001528610971)) (node (lf 6376087583) (lf 127554154201126) (lf 6376087583) (lf 6376087583)) (node (lf 3244301) (lf 1126027458379579412) (lf 3244301) (lf 3244301))) (node (node (lf 52228882915343) (lf 1116988376039227438) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548449) (lf 7527082324569524437036) (lf 1548449) (lf 1548449)) (node (lf 68726792478765) (lf 1107960283042840584) (lf 68726792478765) (lf 68726792478765)) (node (lf 3473729) (lf 1108016358136594454) (lf 3473729) (lf 3473729))) (node (node (lf 1342130966160048138) (lf 963886881576763476) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 114362968211596) (lf 9372026955618059157562) (lf 114362968211596) (lf 114362968211596)) (node (lf 9298276040563618513108) (lf 693631310845132812) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3342709) (lf 1044942872669356070) (lf 3342709) (lf 3342709)))) (node (node (node (lf 7526974222789667537028) (lf 927825091357073432) (lf 1099005860212736104) (lf 7526974222789667537028)) (node (lf 1499191) (lf 7896026202248525037592) (lf 1499191) (lf 1499191)) (node (lf 1108004270019068102) (lf 1318932) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140754468946108) (lf 107756703105044) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 119309428007049) (lf 918826688061136936) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107757) (lf 6715425577628246376478) (lf 8389107757) (lf 8389107757)) (node (lf 106390194915959185433296928) (lf 141300532609094) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424537) (lf 2550431766) (lf 3424537) (lf 3424537))) (node (node (lf 270367) (lf 981883685752750132) (lf 270367) (lf 270367)) (node (lf 1613893) (lf 9298086849239174463532) (lf 1613893) (lf 1613893)) (node (lf 140203907735759) (lf 945830694041714696) (lf 140203907735759) (lf 140203907735759)) (node (lf 3391821) (lf 127553684439066) (lf 3391821) (lf 3391821))) (node (node (lf 103365905588364) (lf 1135039058432458864) (lf 103365905588364) (lf 103365905588364)) (node (lf 130855776862350) (lf 9372026971011221946454) (lf 130855776862350) (lf 130855776862350)) (node (lf 140204444672183) (lf 9076689873965052117004) (lf 140204444672183) (lf 140204444672183)) (node (lf 3277179) (lf 1071984262045827110) (lf 3277179) (lf 3277179)))) (node (node (node (lf 113810124972175) (lf 756694358065217564) (lf 113810124972175) (lf 113810124972175)) (node (lf 1515577) (lf 8855148809891132719132) (lf 1515577) (lf 1515577)) (node (lf 1777877) (lf 10805411862) (lf 1777877) (lf 1777877)) (node (lf 1153061709118554302) (lf 127550328438804) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 102815008792731) (lf 819749701120606252) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 7600977379558972555294) (lf 4228341791) (lf 4228341791)) (node (lf 1990851) (lf 17248993398) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 135247849373718) (lf 3178789) (lf 3178789))) (node (node (lf 161631833538599) (lf 1080963977066709046) (lf 161631833538599) (lf 161631833538599)) (node (lf 1468220762757849154) (lf 8855355985369596788782) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 111225898279994892218925104) (lf 108860778528776) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3318163) (lf 1098986069003108388) (lf 3318163) (lf 3318163))) (node (node (lf 130853696299150) (lf 8043465042451602014224) (lf 130853696299150) (lf 130853696299150)) (node (lf 1712273) (lf 88519813136392) (lf 1712273) (lf 1712273)) (node (lf 136905775554777) (lf 9076870017950147264524) (lf 136905775554777) (lf 136905775554777)) (node (lf 92369916026920) (lf 13154222148) (lf 92369916026920) (lf 92369916026920)))))) (node (node (node (node (node (lf 1204357) (lf 139648916504643) (lf 945863681135755332) (lf 1204357)) (node (lf 3288719405) (lf 8043483056850111528976) (lf 3288719405) (lf 3288719405)) (node (lf 1522266157712302146) (lf 1044909887320236040) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 136905641238713) (lf 1098956382188765198) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 927837191354318991) (lf 810737553593761820) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825639465) (lf 6862945485923151052828) (lf 3825639465) (lf 3825639465)) (node (lf 16711884953) (lf 135247849332758) (lf 16711884953) (lf 16711884953)) (node (lf 1056889) (lf 115454224154644) (lf 1056889) (lf 1056889))) (node (node (lf 120409073885339) (lf 954857689941966892) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 9371927861033094037534) (lf 4228243487) (lf 4228243487)) (node (lf 15638241477) (lf 1108000967859552338) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 1126007667169984534) (lf 3326245) (lf 3326245))) (node (node (lf 57727112241189) (lf 1144021519950659638) (lf 57727112241189) (lf 57727112241189)) (node (lf 15637995717) (lf 9298239972726016966702) (lf 15637995717) (lf 15637995717)) (node (lf 1153054011731607728) (lf 9127690248) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3490145) (lf 1071965570347876388) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11342520453) (lf 963859940119330832) (lf 9076897071433748742214) (lf 11342520453)) (node (lf 16174686381) (lf 7896044212248988041232) (lf 16174686381) (lf 16174686381)) (node (lf 46734814781461) (lf 1071945231396356108) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204713140459) (lf 1071934784022020110) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 114910844559503) (lf 810737553727979550) (lf 114910844559503) (lf 114910844559503)) (node (lf 9150418326558640242840) (lf 7822257242551085383708) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8389369947) (lf 2105380) (lf 8389369947) (lf 8389369947)) (node (lf 3326211) (lf 884756) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736230924) (lf 837765192699297838) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1056831) (lf 9150666016837537234984) (lf 1056831) (lf 1056831)) (node (lf 1925227) (lf 639585916427550728) (lf 1925227) (lf 1925227)) (node (lf 3522863) (lf 115455969345558) (lf 3522863) (lf 3522863))) (node (node (lf 3154485259) (lf 981896879892283468) (lf 3154485259) (lf 3154485259)) (node (lf 1044949476048404616) (lf 9372026953419035902006) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 139104664576213) (lf 9076437672385918910476) (lf 139104664576213) (lf 139104664576213)) (node (lf 3285391) (lf 1071984262045827108) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42333143965709) (lf 783715955561054232) (lf 16778215532) (lf 42333143965709)) (node (lf 3557072917) (lf 6641584554839210524696) (lf 3557072917) (lf 3557072917)) (node (lf 65426781003847) (lf 1071934785297694734) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727732084845) (lf 1044913186124136462) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 47830836387863) (lf 1134996726899245086) (lf 47830836387863) (lf 47830836387863)) (node (lf 137451571470490) (lf 6715371534432717832222) (lf 137451571470490) (lf 137451571470490)) (node (lf 6375989279) (lf 137449758998566) (lf 6375989279) (lf 6375989279)) (node (lf 3457297) (lf 1126034055449444372) (lf 3457297) (lf 3457297))) (node (node (lf 86441664234464075638292494) (lf 1144009971319988270) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1450145) (lf 8855247897879028072492) (lf 1450145) (lf 1450145)) (node (lf 68726792233005) (lf 1044909887320145928) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195205) (lf 10335059994) (lf 3195205) (lf 3195205))) (node (node (lf 3288702989) (lf 1135023665269669972) (lf 3288702989) (lf 3288702989)) (node (lf 61028197523471) (lf 9298086866831360507980) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298276040562678857908) (lf 76973061996556) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3309943) (lf 945864778902454310) (lf 3309943) (lf 3309943)))) (node (node (node (lf 1171471) (lf 981874339165716504) (lf 1171471) (lf 1171471)) (node (lf 3691307031) (lf 9372080980121890029592) (lf 3691307031) (lf 3691307031)) (node (lf 1777753) (lf 17247862804) (lf 1777753) (lf 1777753)) (node (lf 69826975227967) (lf 7247937556) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1269787) (lf 981891932425502760) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 7600878300367170224158) (lf 16980091067) (lf 16980091067)) (node (lf 1712289) (lf 14094180434) (lf 1712289) (lf 1712289)) (node (lf 3391773) (lf 7248052246) (lf 3391773) (lf 3391773))) (node (node (lf 1319069) (lf 1116991671687995444) (lf 1319069) (lf 1319069)) (node (lf 14295867589) (lf 9298239971626505338924) (lf 14295867589) (lf 14295867589)) (node (lf 140203773255855) (lf 1107960283042971656) (lf 140203773255855) (lf 140203773255855)) (node (lf 3277139) (lf 108856349081636) (lf 3277139) (lf 3277139))) (node (node (lf 3288719375) (lf 1135043453861691459) (lf 3288719375) (lf 3288719375)) (node (lf 7583965261) (lf 9372063002007264231514) (lf 7583965261) (lf 7583965261)) (node (lf 1117028513516011702) (lf 135249326424076) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 3441021) (lf 1099009158747635750) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597579) (lf 702640711203520528) (lf 115462009143366) (lf 1597579)) (node (lf 3288703017) (lf 6862900443329807499280) (lf 3288703017) (lf 3288703017)) (node (lf 120410819158163) (lf 1125988426656464904) (lf 120410819158163) (lf 120410819158163)) (node (lf 9445854497302812229816) (lf 882783596853772302) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 26939175854093) (lf 878304192388087836) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639529) (lf 9297933718055750565916) (lf 8120639529) (lf 8120639529)) (node (lf 67626341195803) (lf 88521021095962) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105593) (lf 137447141064724) (lf 2105593) (lf 2105593))) (node (node (lf 8043492070650799079562) (lf 981891932693938220) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325103) (lf 7600842277067709333544) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642281) (lf 1126027460996972648) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309863) (lf 108858899480598) (lf 3309863) (lf 3309863))) (node (node (lf 57727112224777) (lf 963872585778118714) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638143175) (lf 9371864822732938641460) (lf 15638143175) (lf 15638143175)) (node (lf 16846332147) (lf 8781695088973470040072) (lf 16846332147) (lf 16846332147)) (node (lf 3195235) (lf 14093533220) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11342651529) (lf 1116982327450206224) (lf 130855977467986) (lf 11342651529)) (node (lf 8855234388183685070992) (lf 5829873772398985314328) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 102762974726248130400632852) (lf 725164211931660302) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139105067032763) (lf 78072573640718) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 114910844559497) (lf 837756396606275614) (lf 114910844559497) (lf 114910844559497)) (node (lf 516155) (lf 9150422815860589019164) (lf 516155) (lf 516155)) (node (lf 6241820701) (lf 17247862820) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 16778215444) (lf 3482023) (lf 3482023))) (node (node (lf 846764701413228684) (lf 954858789453594670) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564861) (lf 6641611587432091074604) (lf 1564861) (lf 1564861)) (node (lf 8255299691) (lf 74769206771720) (lf 8255299691) (lf 8255299691)) (node (lf 3309875) (lf 1071984262045827094) (lf 3309875) (lf 3309875))) (node (node (lf 7181017099) (lf 1135019264605519939) (lf 7181017099) (lf 7181017099)) (node (lf 1679437) (lf 8043735281518988918842) (lf 1679437) (lf 1679437)) (node (lf 139104933028021) (lf 1071933684510261260) (lf 139104933028021) (lf 139104933028021)) (node (lf 3457393) (lf 135247849947172) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9887797121271134789642) (lf 810731500307120152) (lf 135256305746036) (lf 9887797121271134789642)) (node (lf 93091568025198314593222676) (lf 7527046284777389129752) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 1157560353694859278) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852675792889672658419772) (lf 1071934784022609934) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1252047979033067543) (lf 783718705078321192) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094124077) (lf 6641602572536254922782) (lf 4094124077) (lf 4094124077)) (node (lf 1056863) (lf 13288128545) (lf 1056863) (lf 1056863)) (node (lf 3195157) (lf 10334978070) (lf 3195157) (lf 3195157))) (node (node (lf 105014032031887) (lf 918833290969448500) (lf 105014032031887) (lf 105014032031887)) (node (lf 1597507) (lf 9371765739143089799212) (lf 1597507) (lf 1597507)) (node (lf 69826572574827) (lf 1125974681820774408) (lf 69826572574827) (lf 69826572574827)) (node (lf 3342661) (lf 1044919782924927002) (lf 3342661) (lf 3342661))) (node (node (lf 4094009357) (lf 1117010363385823299) (lf 4094009357) (lf 4094009357)) (node (lf 114912858267791) (lf 9372081008709192351820) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528440148023) (lf 76973062012940) (lf 66528440148023) (lf 66528440148023)) (node (lf 3424633) (lf 884774) (lf 3424633) (lf 3424633)))) (node (node (node (lf 43433863553039) (lf 1116976278525206552) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633159703) (lf 6641539521041959993372) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901717) (lf 135250735710228) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711701987074490430) (lf 137447140933652) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 50031738724379) (lf 1116985074618228776) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 7822257243650597011486) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 1319020) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 137447141048342) (lf 3522845) (lf 3522845))) (node (node (lf 160531650773029) (lf 837769590745808950) (lf 160531650773029) (lf 160531650773029)) (node (lf 14295801989) (lf 7600878309163263246382) (lf 14295801989) (lf 14295801989)) (node (lf 1144046262788145326) (lf 74774038757384) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3391829) (lf 130849265991716) (lf 3391829) (lf 3391829))) (node (node (lf 7449468943) (lf 5756068777307456864272) (lf 7449468943) (lf 7449468943)) (node (lf 1712335) (lf 9372081028500401651824) (lf 1712335) (lf 1712335)) (node (lf 66528440393817) (lf 1044912086612508684) (lf 66528440393817) (lf 66528440393817)) (node (lf 3359103) (lf 1126035154961088550) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 9463472261) (lf 774708755769425936) (lf 134153707094086) (lf 9463472261)) (node (lf 7583703081) (lf 6641602564839673528336) (lf 7583703081) (lf 7583703081)) (node (lf 133605361344659) (lf 141296639574028) (lf 133605361344659) (lf 133605361344659)) (node (lf 69827377979499) (lf 1071934784021905422) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 82208726765350394861289480) (lf 963859940924637212) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416639129) (lf 7600842270470639566876) (lf 12416639129) (lf 12416639129)) (node (lf 138003407855771) (lf 17248239642) (lf 138003407855771) (lf 138003407855771)) (node (lf 3195139) (lf 1098986069003108372) (lf 3195139) (lf 3195139))) (node (node (lf 8043618172539877081226) (lf 1116987273641484332) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819292319) (lf 9150404808059149271080) (lf 12819292319) (lf 12819292319)) (node (lf 16175145189) (lf 1108016358136594465) (lf 16175145189) (lf 16175145189)) (node (lf 3195179) (lf 14093533206) (lf 3195179) (lf 3195179))) (node (node (lf 128105521160329) (lf 1080966176089964602) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027366537) (lf 8043618185729653817398) (lf 14027366537) (lf 14027366537)) (node (lf 16846315731) (lf 9003083039456151584776) (lf 16846315731) (lf 16846315731)) (node (lf 3342691) (lf 16375513124) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1812062219) (lf 734172511369134104) (lf 15570141288) (lf 1812062219)) (node (lf 20535787572) (lf 8043483061248158040088) (lf 20535787572) (lf 20535787572)) (node (lf 134704470319301) (lf 78073982926862) (lf 134704470319301) (lf 134704470319301)) (node (lf 138004481663163) (lf 8781532962685419290638) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 14161240211) (lf 954852741804097566) (lf 14161240211) (lf 14161240211)) (node (lf 8254873627) (lf 9298077833243826683932) (lf 8254873627) (lf 8254873627)) (node (lf 6376087639) (lf 1318950) (lf 6376087639) (lf 6376087639)) (node (lf 3211529) (lf 127550597431316) (lf 3211529) (lf 3211529))) (node (node (lf 34636696870935) (lf 1080959579020197934) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105535) (lf 9371729710346070769708) (lf 2105535) (lf 2105535)) (node (lf 16779165931) (lf 1044909887320129544) (lf 16779165931) (lf 16779165931)) (node (lf 3375425) (lf 134148204101654) (lf 3375425) (lf 3375425))) (node (node (lf 7181131787) (lf 1117005968225271886) (lf 7181131787) (lf 7181131787)) (node (lf 12249124504285802504204) (lf 9298140900131284402234) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104664461493) (lf 76973061881868) (lf 139104664461493) (lf 139104664461493)) (node (lf 3178869) (lf 1126035154961088548) (lf 3178869) (lf 3178869)))) (node (node (node (lf 112711552868493) (lf 878304192119652376) (lf 9076870056433054236754) (lf 112711552868493)) (node (lf 16376070325) (lf 6715425574329711493144) (lf 16376070325) (lf 16376070325)) (node (lf 135804250415315) (lf 10804822036) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067245757) (lf 9224443971639603740686) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84628054252200188107210772) (lf 819747502097350696) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094074909) (lf 6715398556030482104350) (lf 4094074909) (lf 4094074909)) (node (lf 729169) (lf 1044943972181000225) (lf 729169) (lf 729169)) (node (lf 3326231) (lf 1098962979258581014) (lf 3326231) (lf 3326231))) (node (node (lf 855771900802187406) (lf 954870335466537012) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1614019) (lf 8855355984270085161004) (lf 1614019) (lf 1614019)) (node (lf 69826438094895) (lf 882780298319003656) (lf 69826438094895) (lf 69826438094895)) (node (lf 3260743) (lf 107762474844186) (lf 3260743) (lf 3260743))) (node (node (lf 103365905588364) (lf 1117012565295038554) (lf 103365905588364) (lf 103365905588364)) (node (lf 114363102445710) (lf 9372026969911710318676) (lf 114363102445710) (lf 114363102445710)) (node (lf 1684412239320891446) (lf 9076680866765797359628) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3539321) (lf 16778215462) (lf 3539321) (lf 3539321)))) (node (node (node (lf 43433863667727) (lf 734173611149213724) (lf 43433863667727) (lf 43433863667727)) (node (lf 16510288055) (lf 7600770212876601507868) (lf 16510288055) (lf 16510288055)) (node (lf 1777879) (lf 127550328414230) (lf 1777879) (lf 1777879)) (node (lf 140204310388927) (lf 108856349065236) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10404368998033204142090) (lf 783720904101576748) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1564735) (lf 9150422816960100646942) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 16375881844) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 127550328455190) (lf 3473695) (lf 3473695))) (node (node (lf 1324087980348211239) (lf 963870386754863158) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1468220762757849154) (lf 8043618181331607306286) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 111225898279995991999184944) (lf 882780301003620360) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3539287) (lf 891820483057057828) (lf 3539287) (lf 3539287))) (node (node (lf 131404458745999) (lf 7526956208386795044880) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948557) (lf 137449759055994) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955258445145505848) (lf 1098955282677858316) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 3473791) (lf 9002902928456405270596) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 22541666230281) (lf 819744752043212816) (lf 9076743949046417866822) (lf 22541666230281)) (node (lf 11879702673) (lf 7527055287578597376016) (lf 11879702673) (lf 11879702673)) (node (lf 8929206032956583854226) (lf 88520081588236) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69827243499579) (lf 78067876003854) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 79724190736521) (lf 1144003926019784732) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622837) (lf 6863008536317934354460) (lf 16711622837) (lf 16711622837)) (node (lf 16779010202) (lf 10804838436) (lf 16779010202) (lf 16779010202)) (node (lf 3260675) (lf 1098987168514752532) (lf 3260675) (lf 3260675))) (node (node (lf 51131384569877) (lf 810743601377476654) (lf 51131384569877) (lf 51131384569877)) (node (lf 17114325151) (lf 9371783751342576058408) (lf 17114325151) (lf 17114325151)) (node (lf 136905372803241) (lf 8781280757807751200776) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326251) (lf 16375513110) (lf 3326251) (lf 3326251))) (node (node (lf 127555698237576) (lf 1144016570873266234) (lf 127555698237576) (lf 127555698237576)) (node (lf 15638077577) (lf 9371873831031705026614) (lf 15638077577) (lf 15638077577)) (node (lf 66528305913909) (lf 639588115316588556) (lf 66528305913909) (lf 66528305913909)) (node (lf 3342697) (lf 1098993765584617508) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10403029131) (lf 756694357796782104) (lf 137454523727976) (lf 10403029131)) (node (lf 7852204085) (lf 6862900447727854010392) (lf 7852204085) (lf 7852204085)) (node (lf 134154915848388) (lf 1157552657113350158) (lf 134154915848388) (lf 134154915848388)) (node (lf 9372081034554964132026) (lf 9530343438) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 46732801155093) (lf 981891931754414110) (lf 46732801155093) (lf 46732801155093)) (node (lf 104466222637210) (lf 9298140883638609985564) (lf 104466222637210) (lf 104466222637210)) (node (lf 6376054863) (lf 130849265991713) (lf 6376054863) (lf 6376054863)) (node (lf 3293455) (lf 130849266565140) (lf 3293455) (lf 3293455))) (node (node (lf 52231030431771) (lf 1116988373153112110) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105533) (lf 7600869300864496861228) (lf 2105533) (lf 2105533)) (node (lf 59930564993069) (lf 1125974681820758024) (lf 59930564993069) (lf 59930564993069)) (node (lf 3506497) (lf 1126030756914511894) (lf 3506497) (lf 3506497))) (node (node (lf 1342130966965354506) (lf 981901280086278228) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 13960323212) (lf 9298276008120105762874) (lf 13960323212) (lf 13960323212)) (node (lf 9298276040563618513076) (lf 84671790792716) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3162487) (lf 107759387836454) (lf 3162487) (lf 3162487)))) (node (node (node (lf 7527046280383705464964) (lf 954852741401444376) (lf 9003083092232709718120) (lf 7527046280383705464964)) (node (lf 3825655847) (lf 9371765728147973521432) (lf 3825655847) (lf 3825655847)) (node (lf 118761685926086) (lf 2105364) (lf 118761685926086) (lf 118761685926086)) (node (lf 140754468896956) (lf 108856348950548) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 118757994471560) (lf 927833893154439208) (lf 118757994471560) (lf 118757994471560)) (node (lf 8389107741) (lf 6862999530218191224862) (lf 8389107741) (lf 8389107741)) (node (lf 1777873) (lf 1098987171535028294) (lf 1777873) (lf 1777873)) (node (lf 3473689) (lf 108856349065238) (lf 3473689) (lf 3473689))) (node (node (lf 270365) (lf 981891933230809140) (lf 270365) (lf 270365)) (node (lf 1459212463857246274) (lf 9371873825534146887724) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 140203907735727) (lf 1044909887320260616) (lf 140203907735727) (lf 140203907735727)) (node (lf 3359055) (lf 10335649818) (lf 3359055) (lf 3359055))) (node (node (lf 12617883788) (lf 1135039055815114819) (lf 12617883788) (lf 12617883788)) (node (lf 1712209) (lf 9372081014206750490710) (lf 1712209) (lf 1712209)) (node (lf 136905775308983) (lf 115458116829196) (lf 136905775308983) (lf 136905775308983)) (node (lf 3309947) (lf 1099005860212703270) (lf 3309947) (lf 3309947)))) (node (node (node (lf 113811198828687) (lf 774708756574732316) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825655861) (lf 9150296715071022415900) (lf 3825655861) (lf 3825655861)) (node (lf 16711885013) (lf 17247862806) (lf 16711885013) (lf 16711885013)) (node (lf 1153061708850118846) (lf 7248052244) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 120407194837147) (lf 837764099630121004) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341883) (lf 7896134291938117009438) (lf 8523341883) (lf 8523341883)) (node (lf 1990819) (lf 16778535034) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 13153894422) (lf 3195173) (lf 3195173))) (node (node (lf 1384489) (lf 1116992774085738550) (lf 1384489) (lf 1384489)) (node (lf 14430101703) (lf 8855364992568851546158) (lf 14430101703) (lf 14430101703)) (node (lf 132507192074449) (lf 8560181037701221892104) (lf 132507192074449) (lf 132507192074449)) (node (lf 3375457) (lf 13288128548) (lf 3375457) (lf 3375457))) (node (node (lf 1071961176731410574) (lf 5829873768000938803216) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948497) (lf 74769341095944) (lf 16174948497) (lf 16174948497)) (node (lf 136905775554745) (lf 78066802130958) (lf 136905775554745) (lf 136905775554745)) (node (lf 95668450910254) (lf 130855037943876) (lf 95668450910254) (lf 95668450910254)))))))
set_option maxRecDepth 524288 in
private def p30558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a343458bab0d020d2c19b84b505be1374092832d028a039c0aa8ae88aef1a2c3488ba70d1a2eac27285770a822e6c60587ad22ba0eea605c68b0d1e2ea4270834b068a0a448b1914e8f5b1a2c3478ba9174211bc3468bab0b361a445d385770a822e6c2a18b4f0d020d2419f85f90f9e1ab43628c0b229a289410c87ac98171a2c3478ba9174211bc3468bab0b361a042fc87cf0d5a1b143488ba70aee15045cd8543169e0d2419f915f0f5b07840218057144a058c8ad45778d161a3c5d48691174e1a345d58681181634241c9839d22be15dc3d686ad0f9e458c8b08ba10b3611bc2fc51618d161a3c5d48c0b22c634241c9839d199a33744c2842322c211ac1bd8363210a1d428b1c28f05222c640178a5ea2c3302c6848393073a1a2c3488ba722be15dc3d686ad0f9e1a3c5d4868109c217e45cfc599087d15de3458691174e1a04272857d0aee0f9c1f183eb0a9a2e6c5cf8a250786027c1ed515f842e086458c802d144945763458691174e1a345d5836717361504605839d1a11456e1f5809ca2b308641f5857ca2af2a8402c81308e331a2c3478ba90d1a2eac27085990b361c628aac7cd22a71f943f15151a29a289400f914f81ca297a8a6c4e506960d2402b80b4a2971c143a6c77d0e991f9e3e887e68dc71acc3714c7198e217b4631514986c2451e2768745228b1f643c65143984a072c657514186960cfc09850d18b2e434289fc2b5217144f602081168ecf102434fc0030ece1e9c34f513b89ca138400d8017075944e638486b58fb21ad289bc70b02f94346346868b0c72125c3c847118e2243441bd513584ce24fa899c0b700820052898c24d02e52a3e34584e895172a2c16982cf151d2a2e54582dd156144be343846b096e1372896c32d0bee44ae880873a87030d641c05129a1de049a5d2c5cf0b962a845cc80ef1749055e19b8156820b04140808014a24f00fc02f512582ce04b2891c4dd0cde1fbc3bf512182ce13a288fc35b08bd4476886849aa2370d0488cc33103f128ee037806d1475445e2c78502822711f421d41118226002c088458b8d220fec2c5511586ce0ef2889c6910b15315e62c8c57069944462c985e4a21f29040358a548e731ce4196507389da41cc0de45598aea1562885c3ef221613a2886c41b083a165c24f50fba1f60cb2885c38507ad44261338e8ca20f00fc02d51058b26178a881c46b21dd42d6359878a8da742d436951018d5a1f3a877c4dd0dce1f943c04121a1de04823c3c7e50edd1ac6358878709b943fe7c584491f4143f613f85d1065a19bc87dc7370fdf1fc43f750f98fb61b4a399c7e50e6543de2418610a1eb148c3094c1b983a306c1a650f38b26140a878c2e904a505460b28150a1df1bb419686b10e7d28e60b2816914711c6e3d3871a81c705a407150ed8a5a3e4a875c6710bd143a629a85028cdf1a0c33750e78d0a12d419681270e7243963f286e6a1c71a242bd832d0f5e1ec439e47738fe21dca3afc7f10ebd1e863ec87a0a1c31c2c0bc478f8f1e13b286fc45b0bcd437638686d58f4e1b5286dc01707851d663be8758a1b300e40f481c0a15f4274384471f807a42ba354c6a90e3d435e3548710a1ab1c441be90d18d521d6a49fc69902f91e4619b87910a6a1a34345833f127e4342869c3530d221a3c292817f06f205e43ac877d0e1d1a8639686a121771a7c001493f866e1e4429a868d0d160cfc24d859721751e46346868b067e0cdc3c8893f21a30afc31f50cf86ca43363a286950d271a4c00150cb8e8a1f64394471988762e8234ec71902de1a7438047078d521c1a864c53120f5431e83a81ba880f0d5420350c582e6427438a50c3a10a1d8a860c345067e0952844c003211205ca366c7d90d9942fe134844721711da63be8768a17b1e9c3b3493f927e126a385c4ed0e161f6c3c750bb857e18ea85cc355081208e485bc7690efa1cba49fc7910d1a1a2c2cb893f0c7542d63ed872aa167061c0bd50b184d242562769095047142be00d8014a15b1a3c3458345066e42ae13885e48d331c2c34c872b047142a605f8c6ca14f41a439550a58e56428e34c870b02f5428613482388f271e4c276509f8e5242763ec86fca137426484a84eca133092411b46bb8fb21aea84bc24b09da08dc84ac79321271e9c3965091a0ea06fa49fc33f066e0afa34dc69b00051e46346868b09ee24fc3c8863ca10b1f643a250818d1e1a2c22d85e2a0cb0acc11c4c97807a027c042492386ce0eea3c8c49b066e0d240fd852709ee1a3c3458c9719ea00ec0f587911246178c2f2845b04ba418c64ec17d128f42043854923868a0cdc67e84ed04f2248a3c8c7910d3a1c641599084927f0cdc1a481fb0a4e13dc347868b055232742f28c9719ea33f40f590650e321a743c884ed12471a3c3458923128e173449f508f8a4e1a9627687950d471a943518002a11b05c4845c00321131bf43ec8692a10f00f400a508580760702841c37d0ea71d4c840c6990d2f1a5c0014c9da0ee327283fc78f20fb1f6c3a94c9d8a4e327283dc4ed20e60702837c7c30e31327612e82a920de327401d906d038141be12e82a920de325a83cc79109d941de0f58cf4a0eb13b4839c71920e31f0c3c8506f83d64194836c17d20d71c5c834c7db0e15419e01d81eb0a620702832c03b03d60702831c35319a9) (ReplayFast.packedGroup 6 0x1dbc5ca4145828a1a3c346823b0b7e163436d87cf02ae1a2c1b38985179d0516346868b028a15dc5b646ad84ea261a0a2c68b0d1a14140a2913b150627ac4f6834b067e1ab45c9c12d076f00fc1db46ad828a141489d850909ca0eec0e1868d0d161a3c5f882c3179e1ab403285451a12143c0168b2c828b1424346868b06960cfc0a28b9f02622db45e78ac300962b1258fccab039a3422541c5090d1a1a3c2708345067e10e45414987930e2eaa58cc58d160f14142814afb896a2e64560865495872c643d64a8384a2055a3e7c5090f9d261e346868b130e2a0c5ef4ac18fd61bb63c486ec95670d448a44a918b1a140a4c2c2c30d1a1a2c270834b068a0cdc230898501c209d42a08051130e2f7c5338a838192322a504c5090a051f8e3f18ac1156603cc54147e394122bec0758bb88df707743f146b38d661bea3f1c4e5077e1eb43f18cf08e331eb43f1871894370b0c347868b1782143c58f4a0981de03a458347198d160d2419f8c2503ba1c64504804b14351c66023804915210b0e348868b06960cfc161871902622b0a58cc7e318491c6616184e516320efc38c45c782be171a5b4c46f02be0a4405e85c781b6171c0914b2b85be12d432891550be92c661618349067e2c645958c2496330b0c348868b06920cfc0258b18965707743f14b1983ba2da2584c161096a02ec5cc4a6598e231b24f1c16116311f3e347868d086e16442de4745807e005239dc32d01b21cec36ec7d10db903ee1a5833f01f604b2161c68b0d221a345f7868f17da1dbc5c9859d0e8a2e8c63a868b0d2229945848bbd13c627843e780150ede2cac3478bed0d1a13841a58349068a0cfc19b8157174e16fc27785050a12066c21c8031081e02dc20690ad013e18e409682c317ba09c46188ba5189d2cae346868b0d222fbc3478bed1726167453284e509c20d241a2819916562f5c0ab8ba70b7e14141b683ac974f1a4434584e1068a0cdc2c6859104f211845d34bd7998632d40c28c0c8f9f1a2c3488ba314ca1a345f7868f17da13841a48345067e005c00d819922761494282843f04b62f5c3e78b92977b1a34345869117de0cfc19b803d007e30e43c882c5093e314c5de861d17c52c2663a868b0d222e8c532834b068a0cdc033815916120314138805098170f4c2b74bcda2560cb25d4c16101b60274362c6dd0fa21b125d3cbdd019201425d1c34b068a13840704ba1a1de04925cfc4e507792e6e14885f501b61f54370c7890dc12e6616f81268e8b330c1a28337190a09c43a24b8f8fce1dfa5acc6dd0fa21e0a357c6af0d8d2d3e3d487e78fe21bc23b8c7e70ee12c6606d85c7024d2ba62ec8aa18e561f063ed87c094bf42dc11a498598fe0d1419b82751a2609ac02847e38d221a3434587e3130a2fba512c4f70b79261e347868d0d162fc42e78bde930b15145b647e38d221a2c2a0854716d11f3e2ce90a88f5b1a2c3488bcd0d1a2f3c3d685430aee2d623d6ccaf0d161dbc5c7824718cd1dbe1a2833f04a11d768a581708e8b099c02847338d661b2a38cc3490d161a345e78691179a0cfc0f08b590a86450a1bbc3770dcf41fc27646db8d1e1a3427085bf02ae164421c46ad89ca0d2c1a4806500c600f4059424f849e1ccc36d46ab84c6438a1b2d14706c91a563c684ec8b8f1b9c3f286da8b831abc3d7457786920cfc0ec43b7816e00520abc5c709e21702080c6b30e250146028801d09c21a2c3488ba70d1a2eac0808b9b0a820d2c1a283b68203014400e86910d1e1394270810102ae0d9c1d685250a0a10fa0abc68b0d222e9c0808b1900a200743468bab09c20d2c1a281570a8645445a741578d1a1a2c5d5868f17522e842cd8691174e040458c850f075e3424688850502ad0406028801d0d1613841a5834502020ede63380e514be034c63f41578d162614347868d09c2171c2de823b0b1a16446898d05046a1ca434a874506c233341c38cdd08ba111c5d1410180a200743458691174e1a345d584e509c2150c6058b4f229a289408083c3075a010c02c850d15420edc5d08577173e055a2bbc051003a1a2c3478ba909c20d2c1a28473229d055e346868b17560b7c25a8691174e0fac10c81630d1e2ea4340834b02ad0ede346868b17560b7c25a8691174e0fac10c81630d1e2ea4340834b0b3611bc0abc5f90f9a1f3c35586ad0dce1b143c1812501321374073813d00ce055c57441018d161a445d3868d1756150c5a78c0b00a200743478ba90d0213841a58345067e0d741b38ba10b3611bc25681010a1a17e43e686ab0ede10c40728a5f017a455a080c051003a0d241a281a280a31a2c3478ba90d222e9c1a483450aee14342878b1903461a2c3488ba70d1e2ea42bb850f16321a345d5915f005e00b452f8a2502c20fac0288b9b096215040808043013a1b0c355875d076d04063458691174e1a345d58541184a011c38c40518d161a445d3868f175215dc2878b19005a28940178a5f004e458c8af8051020205145a780450e334504550414586920cfc0f041018d1a1a2c5d58691174e0d2419f8c250a86075c5a740518d161a445d383eb0d1e2ea423981610d1a2eac4c189870d020d2c19f8043013a1b0c36286c70d561ab435786e70fc61b7439e878501b20514550805900a204b45a78015016e04042a182dd0e322e6415a864e828b)) (q (ReplayFast.packedGroup 6 0x1eb4348868d178a15445aa8543178d0f9e0af80bd051a036a1d4c5a70b6a140a1d3c3a709be0ea21dec2f30cb90e961f683d686df0fd4274434b8d1215ea100c16902b104c60b38130828b0b7c32941418fce1b62096c47707de13a2082c15d07c201dc081c4dd171e053207dc46d018e035a072c163008e12cc09340b1852211cc26e8b5901ad015e23d80e0804f02c41008027007a019c346868b13d627b4161834b067e015c00e809f002a28b40a0816304320fac04d8ac50d8204b408280fb02061fc40738bc316162fa437882fd097a052a02bc145068a0cfc345868d09c2015c21f8bd90d1e2fc41d2868b0d1a0d2c1a284e101ca299c0a28c0d18da034c642420180ae005c3d740b189ca015c1de80b0832b164c31d414180ae0514346868b09c20d1419f843f17b21354060814081631a343458349067e2f3c0ee8b6d1586012c8a08ac480af009c1a584e506920cfc02b8195016200f4020812f073a02d42728349067e07741df8718832b0514346868b0d1e2fc41a584e1068a0cfc00c801b0262096c0728ac5172a299c05d8c6d0b3e0dbc5ec40b18d1a1a2c4f589ed0162005208fc71102f502c608f8057028a1a34345868f17e20d2c2708345067e31b41ce80e514ce02c426b411f80ae1a34345834b09c20d1419f839d01ca299c0588bd9017a2b1408f813081630514270843b0822103436d86ac80af009c03381450d1a1a2c3478bf1058613942708345067e015c0588bd908de06542878b2d075600b4017801d177228b4533816307d6026c14886c70f621b7c06d80bf02810656345868d01622f643478bf1028a1b2468540b18ede02c402b802700ce0514346868b0d1e2fc44f589ed05861394270850f165a0eac1b3836f005a00745dc8bcf002a28b41f3816301361b2c3a1878b087610342078bdf17d2129489740b180ae009c033868d0d161a3c5f882c306961394270833f007a01040978ac502be29942878b2d075600b400e8bb9005e28b453383eb052211cc04d86c70f621b7c10080da80af009c346868b13d627b41a4833f0712015c38f86fa80af0514346868b069613841a2833f016202dc070819504aa10ec02b8a6681630514346868b069613841a2833f01ca065409682550162299a532c0270d1a1a2c19f833700820afc64c82b31785009e0138a6507260e1c3d7c1450d1a1a2c1a584e1068a0cfc12d80e5174610fc5ca8a670f5e31b2532c027028a1a34345868f17e20b0c2708349068a0cfc12d876f172a143c59681a3071200bc26a843f14ce1ebe05f8bd88edf05146858cab0d1a1a2c1a2833f17791c4e2ca86da8d930d1419f83a489af2f641d2c59f028106560a28c6d0d1a1a2c3478bf109c20d1419f8a6504aa2e542cf8bd90876050e2ca9080804f1a34345834b09ca13841a48345004e02cc516814301ca299c1008c1717f6023461541438d1a1a2c1a583370286056458541438d1a1a2c0ca84e506920d2c01380b3145a13841a280e514ce050c615806d173d065601384e109ca0e9400d811f0d161a341a58345066e0394533815918aa2c2c06282711755047e0a2868d0d1627ac4f6834b09c20d1419f80e5025a299c01f8015016e044c12a805797b202fc5ca40278d1a1a2c3478bf113d627b4161834b09c20cfc19b801d00ae143c5968bb9005e00b40138a67145a0584148847307d6135c04e8ba90d921b2c36387890e861ec439f878b0dbe03640ac8b0b018e2f7c22f811f1726050e0a2868d0d160d1419f81948283096c5ca411f8d1a1a2c19b834b02b22c2c340833f182604c40a08143158a0cb408f84dc89af010c161868b0d1a1a3c5f880570a1e2cb40178a67040213560a2868d0d160d1419f8c6d04b631641248b9484030514346868b06960d1419f8131032b096c058cac501762e5202bcbb9032a0e7426a868b0d1a015c5168163003a02c43c486c9013a010c346868b09ca0d2419f83c303c22f3c0248b6c81631a2c3468057145a06541ce84d517720b0c34087b30af615341004057832a0e7400e81450d1a1a2c3478bf1069613941a480b1005a00ac0218b2d14ce0a3c23980570e262f643b78b6d00a62b1426b82d721822e523b7c68b0d1a2f3c0a282c30a8a34446668ba518cd1c4e0a284e1087d015e346868b0d1e2fc42398043028a138402b805516da2b1416d8b8909af02f425789e289ab00740a2868d0d161a3c5f882c306961394270834909ae13541f583e7145a2f3c058802d0056015c02a8043165a299c5b68ac5051e0b6c4f180bd171106565dc82c30d1a1a2c34084e5187e33645d381950af60f8c5cf4195828a342c5dc801d0d1a1a2c3478bf1068a0cfc3d787b50f621d0c389876f14ce00bc596828f032a2ef6631825b049a2e523b7c6df0fa62fd466c868d0d161a3c5f8868109c20a4423985f701b21724227876e97730b0c346868b042e0864596802d14592e9e346868b09ca15341e383db17a52e960a2868d0d1613841ae842d171108062728349066e08025d1c1450d1a1a2c3478bf109c20d1419f825b087e2e542cf8bd8973f0f5c5e94b89887e2f62100c3db04021a343458bd305862e242aa868d0d162f4c3488b890ade01bc6244a838f66261e3c486c8930b08641f580988edf118c5ef46db8d1e1a2c2f146ad8d1a1a2c1a283370d590516345868d028a) (ReplayFast.packedGroup 6 0x1cfa599cb3315062612887c1eb02f92e1e2a88b868bab17543e287928a9f153c2764b25856a00d459250a3a16e101a839d0a30dfd2cde4a3817a8ccb1a4434586648f1b07ac83946ad8b821fda332c6650d5a2cda332c57b0d221a2c5ad855316bd195601a81bc8be7072c3c6457d84320fac16f84b502be1fac3d986530caa15e42be85f30cca0cb2886c5670cfd43f611085868f430c6c0a8454b8aea1e842a550fb8b2e125c05b841ea0db41b48334c7b852e09ca5f7c2b317dd31e663d8c79069943de32890f5a2a61ce2877c26f02f5439e211841ca1ab125c05b8c62a19b0cec1a08254a19709ac11c43b786b60eda860c35b226503de85d86e501ed42d624b8642a15b09a411a50a987ee444a850c4251d15420624080e0a0ff089c2c350758f8a1c32838c64d094e1d0260bc44b182d344e223837a9a2343ec3364d0b8ada08b4042404d83a20132684c44106f90196865823680c3019400280609a0b165c20e845509d13376845816e99b30a643074cb5996a017213dc70120de06fa13bc27b066209da666c2b32141330e02e821b196b0bbc0ec4caf8566425a655c44106f532661c5838f09d1322e0c5817a990b142421b837298cf319c20f4c7f88ee118a3d0c7a10d2931c684e8c0c98db10dc20e8c67800e0dca631c59708410286050805a98b343341b04c5587e2161a629c17f187d313e33085d8989314d45044c3f8aea144a61cd121021d30c610d81d8985710a42024b078b1e2c1a35fc6bf0e3930961358bde982f09bc0684c1385221d0231fc6610c7b18fc27b863c981b06140b74bfb83de41ca5fac26f02f92fc687c80d097df09a43964bed8df20cb25f4c1e902f92f9e3b0878097c71b9c1bd4be186ae141c2814bdf849208d25eec1d912392f660c290e097af07a40de4bd3839a05ca5e7c2ed0cbd2f162f685a2977b2ea45de47f18fe213b25e1c6a30e5e08d25e0c5c106952ea615d8ba8977b163c29a86430c8219d432b834c977308d405f84049757092c11a4ba9857a0d323e6c7cd22a619425d3c7850e512e960e68b98974708ec2e14b9f884a10a473a4b9b9efa109c7404b99831e05ba5cac2f10cbd2e4e1238b8494bf10a41258a5f08092e3e0f185730ad92e261248b85846a2db684f817296d30acc5924b59807e006c1ab801494130d5c2c78a08965717b457dc78f0f82175a082c307020928ee35887f88fe31da420247e58d2e41f41bd47db86aa1a923ecc23102e51f4618290fc8f87057c894412182be0482363c5570d8d1ee63428b2a8163058405847b782be2bea3d8c68717351e9e1ad910c8f47057c873479b895e2da23c4ca3b221d0f9e23883e681f7058407d41458d0a05123bec15f17311d0e14a82708e6b1a3c87a45f98d0e17e22fbc6870bed04960af81248247057c091412782be049a335c6830cd519b6341866c8cd31a0c334409782c6025a1afc35106bd0d8e1a8836286c30d441b045f58d0e17d2327c6850c9d0dee1a9837a813b058c04e409982c602622bec6890af9036e0b080da81af058406b40d982c20362328c6850ca1195634286548ca71a1432945798d1215e2393c7430e4d1bbe3a186ee8df31e2437c40038e6a000a398c7350e611b5e39a86d68da31df436846b98efa1ae23b0c7b10ec11c8e3d887228eeb1f443ba477b8fca1dea3bcc7f10ef11e663d387b88dcb1e9c37247958f861e8a35ec7c30d791e2e3ed879a8d6f1f6c35b47858fb21eda3c1c7d90f3113b63ca84ec89bb1e2c26e47818f0a13723bfc78309b91cfe3c084dc8e7b1dfc26e432d8e7e0cb2353c73d0659000e353800296ab1a443458568880b0d54202440986aa102238fc3570e3d051e0ae8146829305740a4414b82ba052a04dc16301350df61a9837c829b05740a64b358d1e43da1dec68d0779015e0b48056930b058c4c24b338d124562596c29b21e102d60b580b4816705ac059412b82ce04aa097c167025d05660b2815882ab05940aa45898d2216222c3c6910b0d161634885848b071a442c1437386ae0dca20ec35b0839106e1ad841a88330d6c20c441f86b6107a210c35b0841037e0b480de81c305a4070465f8d1a197a309c68f0c2519fe345867e8c231a3c308460f8d1e183a306c68f0c19182e347860a82a705940a9467d8d1619f233dc68b0cf519e634586788cbb1a3432e465b8d1a196a32cc68d0cb12c9611c871b037d1d0619684dd216a1d023c6c4ed0ede1e3239bc73706592c8619687430e811cb611c81c10e371c6c3964b0b87a60e0256dc03d013e017a3d2c09f0101080e27690710f4907f60fe833304052b162948cf0823f0d4c08f47218fe21c823a9d07d0dfd0656346868b03290de63a983788db71a3c34585e50bc6097422086da8d7f1df435f4ac38bda175a533cb6f0d1e1a2c5c285cd17011f163d387c48fbb1e9c3ee4a65a0ea4362516c35306f128ae0b986fd89da451437e4a238d1e1a2c1618be70a1e2c9250fc49f016e12624f6c6910d1a0b0c5f0861b17651e5e29487928eab1e5c3aa47af8b362c8236dc3530db51e5e3e187a48edf1f6437e816e8e33112437d471186aa44da37dc35321051bc6385817a8db743540be46cb8f2e13b2364c61f0c3a009a363c551144601b456d46ad966a1544599457b8aae155416144d7943e28ac03b8a1089ab13b483f83788823))) (q (q (ReplayFast.packedGroup 6 0x104042802521820054230859302ad009627283492276009219fccb9004e1a44347833e840732e40ca8cf5004e1a4434784e507aa080c676833f8a4a0e1c0bf8ccb06a24382101c3c519e21a442ba85591272080a0cac0511972009c348868b0ade0f4c1e28cd506ce434c6764051997233c41a4833f066e30f40fc852d03d2014468082c1056a249c5324051832a32e461e81e906920cdc0fc84e5068a14d467a83d904e201420cacc3d007232e40f48cf10a5a0d2419b81f90d221a2c27283450ad633d41ec805104ba09cc39682a903290146347868b00a2444467e40518d2209a453380510aa22dc20e9cbb701d22afa013c68b0d1a13bc27881d30c7634041b48cfd0a16009c348856907a630f434785e504ba33c4295856b03c600e415a872c8a170da467e84ef0d221a2c013856b03c615a41e284f119aa1b6c65c4369804e1a2c27786910ad2142c1e98c3d00721a3427881d30c763404678852b0ad6078c15a81c120de0da2285c68b0d1a13bc27881d30c763404678852b0d22009c2b581e320c632e436590d704d205f20e9c4ef0d221a2c013856b03c615a41e284f10d1a0aa48a386390912074c61e83d319aa32e436d90d119fa42fc67541d399e2451c296868b09de0aa434880270ad6078c2b484e500ce00e41eb81c103a641bc67e836986d2332c1a8907886d333c4296868f06920cfc2838509194e07646768cf9039a17b448b907882af1a3c34584e1068a0cdc05b90ab08c1009e2bb8cf1214633d434884e5194e07342bd8027075e0eec2838ced0aea244c2a5402799e2329c0e690a319ea009c0bf86910d1e1a341a483450a1633b40d185750a92055c5b38b6512260da4611457b89ca0d2419b83d903fe19921b4ccf1076a332c1b4850919f1152600b8ada8a1733c465381cd004e05fc2838ccb06a205bc84e8cf121461a52208d09d02e10da62ce86fd02e1055e0138349068a068c34884e5066e2d5c60e801715b60f640ff84110af62df2013ccf1004e055c2a28cf50aea2b146538ced0a0e14146658cf906a21b2c383913118bd055e67a87af004e33c42ba8ac50d1a139467685070776332c4d79148804f1ebc0ab836909e21a44347868d0d162f44013837f0bc5009e34686910f5e055c5e883690d1a1a3c3488beb004e33f42e5837f17b5074e345868d09de13c431d82a90c72122434785e30bca050c220825d217233aa0c6d1010efd055e67a836919e21a443468bf3194e1ebc0138551098a277c5948ab31996055c676850519f206345ea842d18bd06366658cf5158a198a0abc6910d1a13941dd8bcb07620ecc3478beb051e2b14286818d0a16055c21185bb06c62e443a4816d0f2a15220abc5990d1a1a3c3488beb13be009c3408bd502ae11bc11d86b109ba1f542fa86671456074c5904ab38a0e0e24676818f18091ebe653836919e233d4348868f1566141c2848ced19f215d41b68389180a063c3d78b269567329c6658cf119ea2b1458f8cf91566151c1a886cb0d2a1c1c84281730b420d8a58fccf519960d446788ac5163e151c8a44b1f9996329c67a8ac506a21a3c34686951456421411d815708460d8a1b4ccf119ea2b1427884ef0d1a1a2c8318b510c760aa41b4857b194e07348634369867e0d240ec84e507aa33c467a86910d1a0da45ae8bd10aea15145e383bb0a0e2c7a1b4c33f0692076427283d519e233d45ad854708220da41dd4b5b867e0d240ec84e507aa33c467a869116b615d42a084110776141c6764b51867e0d240ec84e507aa33c4346868b066e329c68081cd18a62d745af861b05822d42629ccf1194e0734680833f0692076467a84e509c2314c3238cf90a1214141d14c538d221a34013855116cd2e1e3c98b83a12608d23d6c0270d221a345c38b828d7f0d4c35240798d7e01e2373caf115ca032451f46c98c9a1d0226ac3c509a9198e211913286cf418c678852d19aa450c1e286c919fa1a3c3468349067e1e3c83e878b18a633d45aa85351a020d9c67c86470bda076465381cd16d50d9e66a86c919fa33c429690630f1e41f4834878b22860f143318c5319ea1a44345856f0dce13b43a6868f0d1a16f42118cab004e15041af87ad06ce332a655c1e319fa335465c817d0ba20dea629ccf10aea1b9e16185110b960dea331ccf10d221a2c27b85690f1e33d43c585750a220b0c2f6866319f2163c68046c9a2860f1466a8cf10a5a418c348868b067e0cdc3738cab09ee164c2ca85690f1e3404160849919ea1e2c62986c899571a3c3458cab0bc51b9e678852d20c61b9a1bbc5cb06ed453667a8cf11a0214dc33186470a0633f42c68cf8a28733c42968cd520c61352857c2b52129428e2948cf495f709ac57d47cf86aa0d446758ccb02861f3a60ed143039a074460e4ba182be0b6c0258ba097cb1e1434a4bbf8d5e1bda5ddc18702f12c8e2058498963b428c11b4a23830e05bc50dd0af02f127b686b879e8f9f0d546758cfd0f9e17b467c46c993da286c3648a2293db1a44347868d13da1b2430c8bbb177e143c58e49ed8d1a27b45f2850f1646186c58d4be58d1e1a345f2861b1769451e19f83370581174e2f685d28cab14c432a514583521c140b7514183e205e2899d14706c544be47488f50aa6233a895c9450aa224da894c1eb02f11a7634e81be804b009405a5121a2a6) (ReplayFast.packedGroup 6 0xd1c239868f0d6214343ea87b3222617d4323857915ea03ac55642ad8c2a0cd41bb867d0a9a19ec2e4833d0cba05ac0b2815b09ce0d1c0b4868b2226281c1568af314522edc5308bb517661a1416f829108e608641f587b50e661b8c590813b026e0ac64c2811901ad0ab60b5816502b60ab4158899301d22c0c5828a1314762c02503c16b02b6059c0b48aab157e2af45038a3715760ab41588a3b8d0a0a44239821907d62c843dac7d70f6a17d432385788d17185419a83770cf6172433e833d0cba143415c868a932705940b38169148a03a451b468f8d0e0a44239818d0bed1a2e2a6816b02ca056c0b3816915e628a45db8aab14c22ed434284b5052211cc2fb87d30faa17046068bb30aba2eb426383e50d610dde19e86150cba05ac0b2816709ce0d1c3f1868f217e28a43458377043208545d98b1b0c2f1484889437782ce2aac19e86150cba2edc25a82df02ca2bcc264830b0d06056c273834714760cb459087fb0fae19bc2e490d11766444c28683770a3a2ed21bbc16715560cf430a865d176e12d430b816515e613240b48a6102d628a44c9868302b6172c2398bb10d6217e41f2864706ee2eb41bf8cdaa1a3056c59087b502d229840b58a2909c60d0c1f58c0d0e8214342398611176928ee0b28af309920c2c0b48a6102d628a434184e30686056c146828305220a2458d8b97176a2e348638bb307d6148c30890a30b92177c5d7866f176211a451d50c789ce0d1c28f91128d170cf430a865d02ca059c3f1868f217e139c1a3854d0b0e2ecc2a9868b218b0d1c19a81faa1871abc353468f82ca059c30f861b0d1d42fe0b281670c321a363468af8a1730cf41a381d8978f07ac5f74b9f870211045e34b9b973e2e6a65dc1cb02dd301e68083ac97af00e45eb40f782be057407b4be386a62f8a5ffccbb180e061c5ff4cbb830a063c65d50af81fe04ba855c67b09b219fa02cc0590261428e14f85b30c2541de01b8002a0c707345b64d058076000a680c3ef070133f686281be8a7b14f42d24cf985d2094203cc07903810806100847b0662038267ac78b0dfd33c61f8858899db076c4814ceb8a6213b266ac017210d0d961a88364999731d4665801b067a0d1c019816702d6076402d4ccb82d6059c19e84e7068e0eec0ec8060997307540b74cab8ce215a2520c16502d229040648afe94bf11241338a5e994f00e461d4b6d96da08da531c0b70a16298a523c247148d326601d8c94992317ec2df4c75806a3082638c4c90616052a62fc2df0ca1316e17d832c98a71a8411c4c3da10a42741b180bf02e130e61a886a283bf32dc1378c7283b7076c19d81de984700c423b83fd059130760078229043a0212606c21907d60d2a605c4fd09e616f42e182ed05360b1a602c31b0abe19fa362c29108e60364362809a97e711dc22e4beb80d60c1c0a64bdb86b20fbc1eb4bd5852a08740d04bd1852217d25e5c3511fe12f1e2028bbda1860d8a5d4c4790c152e46224840496fb0c7c0a84b7b8c6a19ea5bcc31d22192dc631e86430b1e197a5b3c3190cf52d962b48b5f8ae208848894b5da24219425adc3ed07b12d5e175806296ab034c0114b5188ee0dba594c2e5020e4492593c31702b12c7e11182e3058d2c56648811918b52c1e01c800294c70b040864a43830a05e4638870893f705ac0b2816914c627ec0368a4295b70fec2c14ad581a20df436b875a95a311d41644ac78a6642ba562c6710bc52ace188810b02a9299e01e809f002e152402e89ed85de4492489c5431225277e23c861089b711d4205846089b314d458344d389a6136426d861b05fe43da39ac2a30e6926be05d846d01ad24e625a804b0a8e04945608652924f0a2c2ce85f49227084c2bc45e18632178433d47cf85e219723ddc487054a038a3d7c18b0a2a27b40bd47ad890e038228dc51b0a051e5688985870f23197429a8749960e197a2d4c5a905da140c29a865c8e2713d42924711863a15a2012c02519311bf60128bbc8db7009461c4691804a3412274c02517510dbe012836e825b0094096434d804a442a164c02509d10b1e012834c84b30b1c19782c884af096419c82568d1f074c582468d81d62ac2345cb7916f618645bb46818ed21eea333c75d06c519961e28a2c8cc70d44352457b91e223a42a188ca8aef0c2c336454b84962e1a295c7ef0cd9142e05b8497021d13965358ad501de2b42270c40b0935135627d84ff0c72042c31d4369824a261435786ea86cf0a4423985f706930d2c1a2c5c10fa50cfe0c58178866f08342a983eb05870d2c541809a832b07340b74157958e2c540638a488287099c11a4051a24a0172013d08b181900960128349066e07ec013802500a20f4c1c0844116aa149c0f18cb9028633f463a826f02fa1c3483490d70f8a1e3c0ab85d70f9e33b20a1c027004a01441e98b5509ee149c0f18cb90d1e1a2c0a185e519d609743884157804e0e1c1018cca804f00940f18cb9004e1a443478156804b32e467886910d1600940ca906319aa14b40f58cf509aa15ba101c3510d9506560288025197241dc348868b1815009665c80270d221a3c012815799aa0d9c676852502fe05e4387875906f631d42208449089e33ac3898cfc804b065467a8cf10a5a080c3d680511972009c34884e106b20e0419f8ced0aea0b0c49b914d0f22)) (q (ReplayFast.packedGroup 6 0x1fdc3fc85c106961434146865d0d1a129c35884731326074c309428d867a14d45b841d38b321fcc8a987f902b6059c25386510d620b642388a990b662a9a0bbc16502ce04ec3f18683026e02c4075888f111612f4193809509ce0d1c2c391130a9a143408e866d0d1a18f43fa87f90ff6129c68a910102ee14744c9417782d6059c501815b052211cc2fc86b10c9a0f945908aa504161584549413b826e05ac0b380b101d6280c447888b097a0254271834302ca056c273834702762ab42c391130c9615742ad811d15262a9404381770d1a082c03583e518823144342867109b231343078c4b132617bc2f886c8827704dc0b380b101d6223c4458327012a138c1a183350276074c14689930dce2a7c0628c8d0ce2281a146c54d02d6059c0758a03152601ac1f582190d12223407884bd064e056c239828d0d621cf439287b30fce07cc1a58beb0a1e031459b428d82ce0cf42538ab1056219720e9c0b101d6059c09b833503a504ee09b80b101d6059c19a813b03a719fc33e85c903a6264c14684a715620ac63138176851b02c41938473052205ac0b380eb14060fac10c8689026e12f40ad833d068e1d0435887d50bea166432f81d91515074e19a867f02d6059c0758a0307d60864344888f111612f4193834302b60cf41a386e714262a7c55480c5050631f42368c810aea31e42fd865f190641c4346413b82d6059c0758a0307d61a24447888b097a0c9c0ad854d0aca159c552806d02ee04ec4c986e714262a7c55480c508da040a09dc473027505de0b3888f11160cf425384a315622a9c09fc3a90cbd04ee0b5816714060fac10c868909c6056c27386b10e7a13743d9875f0e660d2c1e6809b0a1a0dd4191413782d6059c05880eb1406223c446888b01e20c9c04a8165064a0c2c09d8137060e0c0c3f18a93153e192c3738aad13260fac362801f0d461c3c0bb90c5198e19c434540b182ca059c1598af301622ecc09f830b060e1f8c3258b76827f059c1598aab02ca2bcc4ca899109ce0d1c0588bb30b0e444c08e81d305be12d42a6816914c20a345da847305221ce40b58a29012a056c09f87e3099219b43fc87fb0d622c841f2820b175a15845bb413f89ce0d1c2c3816b14520594579815b0c9615745bb8bad0416131c1f28740827b13242bb41398f9a17e208ec33d0f2102c60b482b314c20a345da847305221ce40b38aab02d628a40b28af302b60cf41a3821907d602c40e9865d0cbe04e408e82db03b22d4a09cc991132a05a4530816b145205945798167061604ec09b830706061f8c3628b77172e0ae400e801f17aa2c6a08ec13907d608643a0832d023604744c386e1130a04d406b4139843204e2058c21908e60a4416f80b1027304fc09e8139065a261c37082b081630b7c25a83eb043211cc148874109ba04ec09b8733130a0464058428d8e720acc4c8899502d229840b3816b14520594579809509c629141f3828d05060a2458d8b97171a431c3738bb30fc60fac264873502d229840b38aab02ca2bcc0ad85990b6616bc5d781d3095e11c45ae4739856626444ca816515e602540b3833d09ce0d1c34486830d0a2fdc5d987e303a6189c3a4911287cf0acc5578a45146605a45308167155605ac514816515e60254271834302b60cf41a3832d0e72261c3709153147e2c6c00f83e7175e28ec32f861303a6147425a814517660fac2a1809d16a6078602181e0947f0acc5578a45146605ac5148095218e28fc1f58bb2955f26444ca816515e6059c18583030fc61b9c5cb4a4582ce0acc555816515e60cf416b82df171a1dd40e94a3f82d229840b38aab02ca2bcc271815b065a1ce437091530e6a28ec5d784af08e202f43a0813901ad28ee2cc85ad03a612d43284a3382d628a410a82191636431c5d94a1389c60d0c19a85db140f18443bbd0ab0c1d1dd62d7865e8dcf138c1a183350bba18448558cd88d170d0c19a82728c97139c1a3855f0b0d10c605e80e518b210c230bc54303b21392247c4e7068e185a245c0db023202721bbc04301390c8e00e83aa85730cd43138b1921550ab60b584e702d2148c1ce90db0061025619a861506ee19ec15685dd0bb6025415c816502d20cf430a865d02d6056c0b384e7068e2bcc5148bb7155629845d88b970d0a12d416f80cb08da130c141830318fa191c64185fb22262ecc10c83eb0e81025630a83350cf6172433e833d0cba05940ad8169091612442478323064e1a34342809501d61a2c3738af108da19263bf877508a10256342816502d6056c0b38a7314062a7c55480c505060c0c236845118fa1ddc3b9864b0dc61cdc39e809501b10c8e0b281670c910ab61bb833d0c2a19740b28167055a0c8c324c0f301de187454043238c2a0cd433d85c90cfa05ac0b389930646192434580eb14060fac1f28aad0aba2a92324c32708e60a4419e86150cba1a34342848f091605ac0ad816709ce0d1c34786b10a1a1f5488985f50c921d043da80eb1406086455647b582d60594507821915e90c8e19e86150cba1a3419383350cfa153433d85c90f6a0c8a4c9c16502ce2bdc0758aae8d1b05940b3868c8f6b05ac0b3868b01d60c1c5018a9307d6157c556468b82d6059450783eb07ca2bd42ae8aec864f05940b38169146603ac51f4323864a0c8c193848f091605940ad816709ce) (ReplayFast.packedGroup 6 0x172466c41d382ce02c407680f302ca03bc19e865f15020b4c253811d02d627fc0788a7d07d61a2404a815b068e05dc39f91530c2e194a0bbc16702ca21ec0b48a2f10ee11b42398a7b142629fa09dc11d02ce02c407680f302d6059407789ff01e229f41f582190d1221ec0b48a2f10ee02540ad859902762a0425382d30ca21fac358847108da11cc53c8a7b14fe16cc5098a6f0fc60a24269413b823a059c05880ed01e605ac0b280ef13fe03c453e83eb04321a2443d8169145e21dc0ad833d0cba163c09d85af0b7216dc53f8a790a060a4423984a30c4e1ac43f182ff05560cb209dc33d023a059c05880ed01e605ac0b280ef13fe03c453e82190d1205a4517809502b6139c1a3833514de0b34144813b0fc60bfc1968b21130e1fec336855314da07fc033898500860efc0ee8a750092139209dc16702ca29bc19e865d0b1e05ac4ff83eb10f605a4517887702b60cd433f86270b92140c1d485ab14f229fc25180bf18ca1a3c2ba8c68823b02c407680f302ce05940778335096e12ec24684b914f61f8c53b811d055904de2db85a8823b03b405880f301de05940b384bb0fc612e453b84b714f621e407a809506fe0b5c8418ce281e302c407680ef01e605940b384e7068e161c07884bb09721f8c2ae8a7681e302c407680f301de04dc078816502ce21ec43b84e7068e161c889811d15020b4c2538685012a056c35887eb0ca216640b2816710f621dc27383470b0e444c08e8a8106860cf409d8a7f0b3a096c537413782ca05a40b38a2f08e604ec53f40f181da059405880f301de059c43d887709ce0d1c2c39113023a2a0416986850a9a05ac4ff8169145e02540ad84cd07ca29dc0e9856102761f8c5368a7f05fe082c1488d1081db02c404a816b02ca056c0b3833d09ce0d1c19380f1116229cc50788ad056204dc4c9829101da13341f583e515ea2bb42c381d30ac21e542a687e315b21a34184820b05be3442076c0b1064e04dc4c9847305220ac40b2816701e229cc254816b141e02540ad84e7068e05dc3f184bb0d6213743fc80ed0b0e153433683250646007c2478ac881db02c41938137132611cc0ad816502ce03c453984a9056205dc3f184bb0d621ecc3f587f901da05ac50788af012a0cf457a86a3057207842a6828d0cda19a432e83210bda194434642b98a9e30320f0c16502d603c450780b1064e059c5398137132611cc15884a902b605dc3f184bb15ea1ac407688af012a0cf40f0865d211e2dc20f0c16502ce1f8c346863d0afa15d468c417781620c9c09b899308e60a44158816502ce03c453980ed095222bc04a815b067a139c1a3833505721ac43ea87eb02ee161c33f8af50b9217d42cc865f0d1a051429c86a482ef0ac40588327026e264c239816502ce03c453984a902b60ae426e87330d621f5414888ad02d6283c45884e7068e0f3457681772226192c286811d15b217e4346820b00de166c04c81e115dd05de0b280f1079a2bb42a682b101620c9c09b899308e6059c53984a902b60ae426e873d0ebe0a440b58a0f09c6139c3da8177064600741d5837507910f362a682b101620c9c09b899308e605940b380f114e612a40ad82b909ba1ac43d9829102d6283c1a1834703a62bd43da81770696143c5648323003a0682191c6e30e66122a15cc0b102ca059c0788095067a0d1c25b848d09722bc457681d315ea0ae41bf82d70cba345430b868c85af19c4271846285730cd4156c67f09ce0f5422d8ce682ef1434078816501620c9c09b899308e60a440b38a73095222b44588095023a1a3416f81390b3216740bb8ade83a7139c1a3855d0b0d04de158816501e222b445880b102ce074c1568137096e12ec5788a130fc50ac60b280f1115a22c404a8167067a139c1a386890d061a145fb8af50fc62be488982b90cbd0ab60b280f1115a059c53988b101620c9c271834308e211b45778af114261f8c09d87b503c20ab430886132146177c2d68adf15ca1a3416c80bb05120c143d142ad82761ed40b28af503a605ac5078347066a14342918ac9003e02744c387b3069615342a981fb15b107860b2816b141e059c53984e70086011c88a8aea8277139c1a3813a83a705940b58a0f09ce0d1c1f581d2826f02c40b2816701e229cc254815b09ce0d1c358873f0fd643943c3813703a72bd409dc51d222504de058816502ce03c453980ed09520c9c04a833d09ce04dc2cc865f0d1a05142a0854315d6139409d8aef02ee2b7c5848043222905de1a1833d04b504ee0b2816714e60cf41a380bd03c21df209bc16502d6283c0b38a73115e0cf462f8af90cbe16b42d78aef15be0b5c21840f181620c9c0b3833d01d604dc32f80f1132616b42d78aa7153202fc62e40f182ce02c407584e703a6059c05880eb02ee2ab425e816502761f8c341816b14060fac19e81370cba2dc419384730a4e2234078809502b61ac43fc86cb027a1aa42a981c083a712942518aa312462a9a09bc1d302d6059c05880eb140605dc55683eb0432059409d87e30d0604dc25e8327012a056c346863d094e345468c85410aea2a8c68782ad13260a4423987410d6219343ea85f8855b05ac0b38a03055a303c00f8523150d074e0b58167016203ac5018177155a0fac10c816502761f8c3418137097a0c9c04a84e30686056c19e854d0cda)))) (q (q (q (ReplayFast.packedGroup 6 0x42743988173035608da5bbce611d4e2dc6224852d17c52d7e79380b71da52d767ce80b71e9129f653e8ec096a740dc28290428ccb199464b4b379f2e14147c8435f86be39c2596c35f1d452c6e815850520612c267b085051eb92c1675585051d492c0e1258236960300d40e5908895f30f14684470994fe061c384909d15892bde75985051d612bd6338864295e7072c898469f86a61a7a577c6cd0e512a1e2138a8695db089c88946e38dc61fb2575c2471b612ba629e90a714fd2b9639782368f23092c3c84ae38356000a0a1c24b02852b860f4913495bf061456ed07315892b663c1851495931c1c562435f885a0d7a562c24702e12afe1338410957b41cc0b84abb80721a92558c72f0f212abe1a98a72955b14b465747f38a5a1fca555c52d039a1f42554d00d0a0a402a553c2b31eb12a96159824720c52a8e1238680953f091c5e94a7f830e29fa204d0b708111e56296879495372fc43954a9995323a5c2838eba953314142848e929527027c0184a8b813e016a543c4251d752a0615981be94ff099c0bd4a7d8a0a3ada53dc52d1dcd29e61358ae894e714b4519c2470fe51d1e0e68b928d733a8c6c18f1720563fe4816818f14ae1adc35c86ff0e8e1e745198b9894e311ec06f4a6f813e001c0058cc30a9129a6507803094c3422c5d24a3f801628fa52cc4ef0ce22d7c2694a57831e2d52522c6450c7128fe04f8c97010628f618d81548d3f1a7c5c84a3b884e22ba519c3610a8a144a517c44906f528a62968a139a0a1b2a507c48501c1281e23a84389407449402d49af87da0eea4c9c227045a017a49cc16702d6016a491c475087d22be5de8b90911f073471f488d87f20eea43dc35122651fce34a909d17a51af627886bc8fe342dc20247e38a621b2a3e8c03b056642423e6c2b320c51ede18e85e48f6b0eec03147b1861a0b1a3d1c4f10f451eb62f68afa82ef1eb40bb8a6f01de2b8a0bbc0f302ed1eb654c8b8d01d62b7a3d1c45508fa10723cac2b321351e4615982368f1b032406147878ce218e23becb8b15ba031c52b474b8d4208da3a1c74315c2031452c4749856638223a1c0cb019228f23a0c05d05de017a39dc31b02b11ce61248e528e6b087c05947338492091c703472582e21b9e5c187028db70c7433e46c9974e169235ec6710bc91ac623f860a8d1f09bc0bd907515851a2e12490ac8a7f17ac245416f830e0d4429f816f035206d466e416f8d961a9438381a702dd14fe0c38bbb21c21c3c38486a3213a06bc0b7453d8492050a208c235030a1044394453b849205c21b2c24906bf0d9429d835f0e9e1d2c38387990a7a05ca29dc53f0a7605cc34585a486cb0d443c986cb06ca1e6438385a50a8e05ca346c44917c51a2e3cc87028d030ad4831466980760acc326c6a12131192e2d1844104ba18962f585e68c2f061433345f18d02168a2f7c5330a5a3942078c16101e116de1aa87f08b5f1a0c3e841d382c2074a04ac161012901e601c80788b5712cc5d045a980762fba2bec03f0db507760b181dc8af300ec5e3404d806a01322bbc2df0f6d156e0b087b085af086416b42ad841a0ab22a7c353000514e629a90f285130a244d7451d85ba24e2272c50918d9078623981e081eb0fac07a419f896a317a0cec19f06820672269c535195513362398bd0891f0a5c070448d8b2643aa245c5931589051625a814488630c543a143e7862e055202cc2ef00b10f3618f867a875b0c7c0ac434b86a62f2a193c2a50f590c8e1898b7a84b70b8412d432186660d0413842d787d6026454180f48573113c1bd42b1843607e2156c55506950aae18a81f8851b0d0419d825083c30a442fb41dd859e084459041d388e60a4439d417781d22a6a09fc5310f1904ee83c906f17ad04de3128be0823b165422d842081eb08642bc40f188e6304a076c357077502c6253861d0929027628285fb0a49013e0b281670222013c64a4095852211cc896404f89c60d0c0b5816502b6059c19e8169012a02c407680f301de28bc4ff80f114fa1a2410c83eb023a04ec2a6804f0fc60a3417f865d0cda2a043f987f70fde129c16991530b821cf4328834b08e61664286861314fd013e09d854d023a059c05880ed01e605ac0b280ef13fe03c453e83eb0d1221ec43b815b067a05dc0278c0d0f661ac425384a3150229e432e865f0c4e0ea2027c0b101da03cc0778177027604740b3816b02ca27fc0788a7d07d61a2407a809509c60d0c0ad833d0a1a013c2e486710cba345454084a705a6150c39f877f09ca454c88086510b32184c53f850f124e29a45968a6e809f14340bb816702ca21ec0b48a2f10ee138c1a1833d066a19ec308853514fe0a440e9804f094e128c540813f14f1013e0bb854d02ce05ac0b289ff07d60864344887b02d228bc43b887902b60cf43bf87810dba1abc2e080db013a15e434d86bd009e2a0432f8137075229bc05f8a78809f244c2a0804e83a7059c0b5816513fe0fac344887710f2138c0ad833d09ce00741d686a31412197c54084a705a613b439f853922a6194a09dc11d02ce02c407680f302d6059407789ff01e229f41f582190d1205a45178095067a139c09d865f1502129c16981d30fc618f417f8d150a8229d40ee8471124629e20eec16502d2059c51784e302b61cf43a087ef05060a443358a7114fe) (ReplayFast.packedGroup 6 0x2992032c363056a019262fc1eb20f5299615a8a6498b31cc415a823698a73c8c2978f1c98a314c478e4bf7979a17d25e5c26b179529ce133826b1fb5284e21c8bf68dcf1b9c562416f82de284c1a88a72989b1c1c54f416f94260d44555816e981f09245c3416f82de2dea5cfc037026a303c85d416f82de0d447428e610a5a42c436586a521ae06c45fa416f82de3ab4509801106be004c281858d0b263abc75587d984921a020b7cead1d0a149c5098351039a1f640b78b9f02763aa41e98e0282df284c0e684f7084610940b747d983d641e43c7869520de41a484e81bb0fb205f20b7c35f1cc23aac133816f170a3a9411d8bf681f300dc09a80f9217531062de82ed04a12e8e2f58ba2981f1b540684b8b88961fc48654b078a6a445a509ce791716284c1a88f95181e0f4c5838e20987f16345fb4b8b971639e259ac52316692c1e583836498271acc3fd4c0f884e2e7a5fbc5fb0b852fc62fd85e297172e2c5094bef8f9e16fa5f1c4390b85284e2968a1297af1a848654bd58f1e09bc834910e97a70ad47a94a1394262cb2581c5e71606178a5e8c3130cfd2f2e76c82671ea12f1e322823b0b892ef6159826703d641b25dbc26719392e0e76680b71e1528a61258f888e97109c5c1435f86be398451482470e962e9e1b28731046e1c1c0b981ad031929be18e85670cf928a61af8ee08e971d2c1af8a6e8e9728a4753835f14523b9c12382b300760d443a54a1386a2284a514c35114512c16154823886cb109c5c6435f974e0d7c1b280f706a22c147c080b71e8a2ec601d82b316bb099c6294b0586be0d945d88ba704ce0d7c1b283510d461cbc5ae8ba706a21a8c1af83650a5a3e3c596872f0e3a0acc66690d920ce3e647108b051f292ec601d8b2c96bb41945ae4baf86a21a825d3c35f1ed12e86298904080f304d41598078971314c4331407983de14c403c4af7839a06f238ac52d17410d7e1af871506a219a21afcaf706ca0d7a582c45b16152bde38a8a7d0e2a2ec405b871b1e99030e06980c294fb099c533c1cd17111c5657b87150076099c1a886a30e1e1cbc53f8ba714fa091c15982328e2b3f3c57b8baf154a380401d852d0e2a2c12530ccf5187d1c56073835114c21c5469a83af076a299c6d54bb5831e2b125d7cbaf1f9d2ece22d8380975f00dc5d3c3510d461c7435cc52d0d712c264a39140879f0f3c16447158d722e9c38a4af797662bdc5d787091ce12bde5d9836504ce2bdc12382350e5641a453f8b0895ef02dc1b2816f15ed2ece5d880b71e992ec61b28fca975f0d945844b8386a22e0a5d6c33303b11c2e3858be886cb2eb45d88bb306ca2ebc5cf83d3208214c41b2818d1d4d2ece1b28e3e97632e5c5d7c365084e3a9a5d6c36501ee404a5cbc351172d2e9e8428360974307345fd4b8380062e32372c2b5047103e637280f896370acc8334afb83f215b2368c5ed08962bea1b2c6d106ca092c3a6872f046a099c5c18f688da30d4407b8b1b084e1b447bf8b8b173e3e541e98e21172f2c1c5c6c74f06c51b4658d84270da11d36213874c8da3091c0e68a9f17261c143688769018603242024b8b8a5206361a8818c86cb39e421283648e9b1d341b14b8384921c145e94b5383d224fa1e4cbe707912cde0f5893e8d73073435c4b1b960a39e41a8852d0d96435c53f8e8496070c6433e4ac98936190a557c5092085101e2148406955b0a643094795862205521aec18719b903de1ae8f9306ba1e5407b83531cf22ab459640f781ee14241ae8f968f6b137c3da479586ba1e547c94aa989a629642c0858a8f2b1e541ae8ee08f2b0d7407b850908923e5c29685b7085239e207bc35d01ee3de23afc75f07950d761ae87951e351c6e296871a889b2b24365435d86ba092422647f395521424283905c8f2b1e541a98aaf0fe619a41af4aaf955e1e543f98a5f1f9d1fce557879501ee2d4c38487f2955f1e5475347f39fa614247dc471b839a1c6a3cac35314e60d741a9852d0f2a1e3c5bd907d145d1f462948fd08e370acc35c871b21310d76557835c889b0d4c3f9435d86ba0ece2848eaa86bb03dc74841ab835640ec2839000835714142848ffa81ef03dc0d58f9281ef03dc0d58ee0831b109c89940f786a62c6c1ae803b056642ec8498b0306ba0acc1a98b1b007642ec84990cb1a0a1e7c3a7875b01ce02e429687d109e22cdc1b0836306f60ecc1d88545084610ac220844d0a26144420c8687051e12242fa80f703192cde0d58b3686bb0d740d58b2d9f1e02dc7a34b1b8a5a0d4c5098b1a8e431c840f94b1b86ba2dea380c03b0d7d0d7629681ab089239e421385b683572e0c0d5835d0e023c6a540cf25016e3b42380c52d039a2a7c380906f0d7229be78b80b71d9d295e25f86488d7300ec540435d9706091c1a984f106ba039c01d82b31a0a02e435190bb0eb61d3c39786e504660dec1b184410196108c07c848908310d761ae81ab06bf3d7c05b902c86bb0d4c5c18247160206ac29681cd153e1f4484486ff0e0a00e483e86b70e9a0d745848b2d016e0d7a1aec35d0a1a295c1b08a2d075e0f1435c80b71b7e386c51f8d528d731ae46ef8e3b14de325a584cb09016e2c6a5c1c1ab1d4e14b40e68b7b0fa30d4c3e84b7b9d4602dc7384b7782e606b411b41ab96ee109c55782471e361a7c5c887630ed6)) (q (ReplayFast.packedGroup 6 0x3312578cb15183d2a560c28170928f0d4c4a38178944f289c64f8cbc944f06140c58ca8943b05ac0b28b7515e201ac5134a0182d6059450e44d782d605940b38a0109ae2bf4598804515292bf6035806f15f92a5e54b90d88d8f01043634b05849231aa373c2470dcd1f961a987e495e7308462e8cf715e63292531c1852119199e212866694331d9c35184890e5e2c140274a15867a0cd415f441382ca059c027810d223a09e424d85350826140a502c351199128060b58165140a2864500804b141601dc50a4a0182d605940b38a0100ee27fa50cc16502ce0124036804714d52816502804714c528160b581671432012c5024a77801629da587c279008229da57fc449089e341a573cc0301a631724fdc4e707ae059456b89fb173a031457f4ad799a20f1c6794a97a0d62fa253bc2790d8e2952531c16502ce2a5c0358a7684f30cf419a8278943b2dbc50e806d15ad295619e8335058212640274a21867a0cd465746c782ca059c19e833514c50b1661a8c2f177a30b213cc2c5093e013a0efc1ef09c60d0c30881df14422dfc5878b810a1e30220efc343066a09e40b581650d8e33ec0ef8b72944305ac0b48a551442007c5874a4182ca29045734f2786aa339a657c2bf195d3c961a98cd09dcf08c40be47878b261e1a64fc18f0316327a769c04f067a0cd416041bd8a5a06f2766c2bf009d3afe15080569d6f120406f4eb1807e127a749c331065e0942743c5e70cf53a0e315867a982f18ac1e6484b853a03823bdcf5b182e403a356c4a50e7e12563bd84948cdb1ab43364845843a00c20c9c857108a212c00a4101832604043eb484b908206944234845908a0694425485790aa215c00a48b1915a22c400a4e7185ca0afa681c2ef00a604ba66bc21f03f101561fc8055077d31de66b8c770892340a175c2eb04a1394e17782c7044608940184e5185d604c2703c30702951ec614987b09c070d543514d13a0fa344a671cc8b031644e45aa477d876a338a3a1c7430ef9286e0c28a1b02e138067fc8491200936fe7e78fb9076a37326a9cfcb1fae12447a64d199a323eec7e084291d05346668c90a11d0d346621684271fb1345623b84609a1f05540404d09859a0a1a67ac5cf1dd90a1e1438736987b0cec89247278e4e1fea011c6b5030a30f40114cd98b22107a666c4830c15331e2c785c50b7a120c14f86109923164421b841c8f0f14d43c34c81935a33b42a189a898f30c5c1394c6d85260a642df4c6584b20b04188810e984b0b841284bfb96a20dca3aec25712910d863ae836097170734511478d84ce2e2c3f8878c820b131c08245af898216ba3b3c3550ecd0de61a98378964b14cc59245778d0a15da101c50504051f7628287dc855b0f8c15644e58b2213925f6c1eb0a6244da5c8c1e900722eda5c6c53117f52e2e3528b5d03662eda5bbc359210d1d8e13587629543078c83d4a9b86a2309401d86a5117f14b47e7475585c60afa350c3fb21f916de09a88be840716346484065840616dc3508065084e3c847798447080a1dac3988b8b2159080e2db8e6080cb0d7c009801100ca43cc2db8e610a4e080c3838f1b153e3b82350cbed0b6e3c222acc5590eaa28b234fc03b0d4233322dbc5b714763a142db8a9b08920194133869f084a2a845c68e789543004c0088ea51d561364663469f84ce1fc434f4a9b98f216da3c6c2670f1e1a9484a9069036205f22dbcbed1efe31b42db874d848e1d34382872f16ed16de2db8bed1efd16de636842706a2091c2db47639536432a366c5c50b7a08ec2f582351542175a032c0651e461b343c684270d3e2e4485e8763213a31940328f9a98cb0d441238793035e05ca127c24f01b52e360c3811e8f1b019475746cd97da01947c6835117da01947508427048e31942dbc6950b6e2e1c366878c80cb0ad429980651902080c39882371717091c7704065971632045c68064990711d42f34b8d884e112429385b680cb2fb47bf8c81084e091c0324b8b9902109c5c584490a6616da5c5cc81084e2fb415a8b8d19062e2c80c4c83856a14cc5f6835f002600441a88a91212e3e225c6c427048e2e3411b4c819cc231b42998c7986a213b43ac8a2e98db2fb474c4bc78a5a31e23eec58d0bf616f2310d0930fba08dc5e3862098cb14cc80d4c178922406a5f6c40101712ebe298853320991fc60db81b5127d02e605c8caa81ab0acc5d790ca81731fc42138c6d19020d4463282670172039c06a8c8319b10356133844b080a1d943b590f920d21f043988003182e033c5fa817b0bb242b4865815d05fa035403882090d0631c41218bec98cb0d446328ee099b305bc7d74c2586a22ec2583c31f0cfd1fc61a8835f02de31b467a8cd9184a1fc41338ac7160e2f5475f4b079d5e2c1c7554c2599023ab25eac53117a91fc622584250fe23092636cc6d02de0d446328f6c960f004c0088b0699eb05bc73f4ce3806a433a66ec2b319b915e6298857899bb09a45a94cd982de399a663c5311d51330e06980ce995f126c0274c81990232ae0b7902c991b163450946d38da608d2640c35f0026004464085270a06164c0b78c789907091c11a873106c932060c68c6c98fb14cc81a4c798a66411a5c6c731171931a61338c6898db05bc7534c69856a2cda632c24706ca2b8e383873102e62b8c11b4a658a66) (ReplayFast.packedGroup 6 0x9dc13883190bc5138e0ce88cb1082245448384ff09ea23e42e1859f017e0d1c740818f1d7513866b682691b25136e147850f0bed135e1068c5a8827086404d440f821e0b9416044059a02056a1e7c0351b990dfe0be90dd01a10dc6395876517710dbe689872a869b0bcc8924347868e35941258d2e868f09241238d3a8687164c29a8af4867b127c21043358b2210dc026c04d08390b261f783fb09a501360268bfa858f013456842c5809a1ec215cc04d1ca509ee02683ce84f301346054275809a308a0ffc04d16a1077e0268b1e804b013401241bf809a1bf20dec04d0d21068e02684e882d701341b7412d809a04b20b4c04d151d059e026834c82cb0134163415b809a0b220abc04d1a021e8c1644143989e190a030c0170e89013e026843908b63404164404d809e01340b3816b03be018427383be80c3050c61d8c2100c2050c2738347066a42e41eb81f909ad0186610804d0712300c02690b902ae0e24639808d15ce05ac0b481bd02b601820abc04d0712050c6088bf918e605ac0b490b91852034c13d4143809e05940b380410286043c05b8ce702ca059c02780410286043c0d180b71e4e332c351872f009e01040b5816502ce050c08780810106004408882a91da631cc1a18347066a09c40fd81570d36432c67041a3809e01040b5816501060f14665871918e5050e02786c709ce12240a18375009e01040b5816501060f541e28c731996138c1a1833514aa117c138848d037d055e026838913de0dfc0d141438286055c66841df80362cc20abc44113de0d0c0268389068e068419a887704e2055a0d1c343068e068443b81568287068c027816502ce050c0ef804118ea142c0ff41438346050c668425588b643520a1c04d0712329c85c804f03fe02dc24b8c7315ce050a0ffc76719cd068e5878cd1217201341c4804f14aa02dc6398c3b15ce050c0d18c2100363ac449c41a382d201340b58389180631cc573808d13e6072c6524143809e138c0b5816502ce139c0b4857d146e27f452980451841013e02781df1876050c67d81a31e4a325483b875b19a20ae463941df809a006c01e8b6e809f068c792804d03be07fc3518705009e10dc57941df83fe013c21181a303be33420ffc03b0b5d077e0a18c7315fe068c79290bb217a1014673404f83be285402741df8286138c0d18463009a0d5c88e849b03be142407b8cdb1926328438d8cde83bf013427383bf081d068e0268387009a0e241a1834703460cd40a1827510ee055c1bf833d066a0afc0278143068609d4026816b071207fc1a381a310ee055c26d801b03ae0024003800506ae059404181f906e2104c33f86fb04f2077c16241ff867a0cd4766833502860d0c13a8169009a0e242718167067a0d1c0ff849f13de18442708a0904aa068c43b8693150a2c5c5248b110176188a349cc7304ce2bf20abc7df02ad1386026833502860d0c13a838918e60d1c00684e1033242e449c887715e2099c46b41ff89de0cd40a1834304ea01346398165067a139c0b4849f093614d40ff83bf06e6321426d838704aa1d0c3498247160907fe85c8535066a050c1a1827518e6139c49c803d03fe0f6465b82c504ce07a450049ef870e01323efc7df18e521de5138c0917fa061c600415798e605940b481568fbf1f7c06580c914711f7e639816502d2292c0628aca8df7139c1a3858684f3309c64d8cc104f2311235dc52d17411a6e0268357067a14e43c385090cbd1a4e1a384e722260d0c0b3833d066a32b46478ca9196232cc62b8c1b0aea092c08c8a9c89c331cc0b2816702d2222441b80c510ed09e61a3833503f631cc0b5816502ce04d40f48a0d14da0114566414394420d0c19a8271009a0d5c19e8595057e09e4027814309c2116c2f4911d0d3618c40088a0889c3326479280030eb61384220837b19a1138613c8343066a09c40b5816509ce0d1c24681fb07aa021c34982c5858a31120a1c33d066a0afc02782790b2a0d0c138804d02d605942738347086e138424681fb0d360f5404381428d37013427183430bce0e1c3094143809a332c79286a30e5e0d0c19a827118e610dc2708693186a30a40a18c4a881f001c20783728d272b5c27383d918e605a452089fb0196031c52d462398c231ac2f68c6e8b5f00d460c404d89ce0eec026427b837a0184023815b809627ca030c16b02ce05a40de8a31009227ba026ccc900c2056c02683b519dd056e0218c74809b16bc0ad8c73009a42e40de827b018e031464a835102ca059c020850b1432339a13dc62304f506f60b381690df628d2026cc3b21720d4434d906f0d261aec67781d1037a0134035827a8df705ac0b48a4f008a27da311c16b02ca059c3118a75008a2842311c16b02ca059c025804913fd16be03090b902ce31746778119076a0744546427b82d605940b38ad314d6011c50541cf806a072c13d8cba80c305ac0b390b900c230820adc15b14a906fe57f86fa82b70cf419a82c1009e05940b38a7704f204343638eb1184242e467f8a05187614cc15a8c73009e332c244815b09ce1a8c38e872f0fbe06fc0e086e5219608dc31181c7039e078c0f785af09ae287467d845b07ad07fe0b58167217201842738347066a14d40ff83bb007a006c49c4b6fa17224e2598d0b9220d2c562c985e68ab314a42ac4afd84d6))) (q (q (ReplayFast.packedGroup 6 0xa64401884d14720ff440e4299854a0a7c1518b0f0ebe213414c894909be0f7c39c832309f60d0419883fd07f620744b08215162e07ec16185690a1a182c2ed89590192132a58bc81d12a2003448f808502ea01bc69342c386820cc488d81fb00ce15341614b0f80120ff401848038e72003414c82a506720cc457f8803161e446c1fe83f501062c5c3018395166206141348f98966308c4598801f16a12cc600680110012215c598885896a30034004882110462cc615f80fd00ba36fa58bc3fd054a0a6439c8aff09be0c8c0088009001a0ce4198860b059208c41608821003e215a587c80315e713ec1fd856c90070a9414c82a30e722bfc1918341066207ec5798b0f04622c44298800d07fa0fec0428b1f03de2c5c70f8e331006426a58fc847003e206258bc53103de155470f8e33100a426a588cfdd031e3dba587c2a505461ce41a0833103f60a6457f8af306460034301867f07fa0e541c5808506962c3c5658835103238ac2ab823100723f9c3268f6e961f007c42d8847160b01bc7154aff90a6007c1fe881e95e72a140ba801f07fa2062578c4fb0afe15b2433c4fb0afe15a2415c48306ed1ea678f82491dc11d7e19183468e730a8c152883f02c20a7c469829911ae0c8c19c8341066218241f788df0ebe0ff41fa83fb11b623a434487390bb6238c23687a9046223623d4c2bf058218d407386150c46239239cc8e91026237c00684fb11ea15a42a881fb119e021403787391c4d1d7e15182a50c120fbc241829f11a60a64191860b0ebe1d861c584628ebf143446f83df107e235c27d833111c62b4c25f86070ba223d433f854d0afe15b4474911b07fa019c4098c0d0ebe1ea2304c48302b50f2e3b083ca8c0f3bb41248f408bff236c47488130012003402f88cb0092151468e4323864618241bb44d184d6099c6b944cb8996351a1f2c3e509c2132e6a081871a850f961f28edd08bb063c77b43e5830a219a1bbc3ef02b50c8e2ff860909fe13d4151829f06620f940ad832311be131425f84b911ea238c472867b0c521714205845d070610e2191c60907ca056c26884cf099617fc2cc829f053209f419883771292254426284b912d6257433d83230c5218544a6896905f20b4c32887ed16420ff410a881c86ef0a642ff83e50c12056c152829f0c0e20ac1fe83769057007c56584c509720ff440f8835105608c4191882095970ff44124867831609a47d44607802200240068853109a216c26284b910ea219c191823110ad0f9615283e51596181c42c860902d52a3e739818b1cf9181e15282a3107e0a7c4268009001a0ce41a083af0c0e16b442f8a8f03b2210402f816d026228d46d4460790120ce41a088710c0e07644204607875e002400681c302da01242a3805f1b8d0f9656585ff0c120a8c14f829906720d0430388d711a6237c40983e515e2075c46582d502d6236c0248af30b5a23c42a38dcf04d237e2579c8d311c204c423880bf095621f460a87c295e30a8c3038acb0c122bc40b588da95e30024006833906820ebc57f460795e22b2c30386090012003414f83390682007c579816b15ff076402f4af3903a075c40b816d15e6208c57ec3f5077d2bce40b858b105a15147d2818b1ed92bc65658376958325ec4ae8231132115de0c38d5a86ef2b042ff86070c120a8c14f829904fa0ce41a085770b5a0ddc46b8af111a50dde1bb8af115fa25d405f8d37030e34ba1bbc949103a2544579895507ca08546b98d3108e209ac05e80d9110e1b7c09886af06ed15de2cc8009001a056c1fa83fb03b2017c098857715e635aa2bbcaf112e2207c4c0888912fa1a4c05d85410aed2bc657e826915e2359a57ecd55048e34c257acd591ace357413484471a260dc2579c94911a6138413481871acd2bc612382691a792b9e0c38d3095af099c1348e6c95a7235c06488e295a32b444bb80c511712b4606380c911552b360c28d2c912b02fc05d88949597182454e4ac18c12002415182a500622a761fe815a951f010c0eb81311082012c41b4a8d9de23bf42238ef4950b20fc0ba884694ef0abc26482b3056a29d60a48c130cd529b626184c913a529ae2cf828b0be9296e224905694ab00440068259061e103a529c2671241293e609866e949313fc0088a4894970a3474981fa949311f423b841c948306144a34a39803a007c469852303391b0e290819c87d30fa425880990ca6454c361417382e6452c1b14a3787da017a51ac0c1017e20da518c9e5138e167c4b44a2789fe13d412b829d188128860088009001a264407588b0943b270c4dd885f12ea032467a4a198446066250ac2e7058128467d6824b1cfd28364cf85571249268e50289a28d8f1b1c6de4a0b9cfe07446d44a0597363dec7cf842d1cf5280615989ff856a3d8a4fec2471d5527ee1238ea6805300a40cc49f7848e092475d49f385e2089c0ec49ef848e0924760493980220034632487780ba076a3efc3e107951ec610d81fa8f470b8c08a476791e2150c47446c78086074436347658012003454547459582067a3a1c011001a0b846324719839a371237ec6fb03963ec237dc2b51bf51b1e34d8f488d5b26744cd859b13191a6e0e581cd1b811a4e022804712051a4600e80d88c4712e41f086ac8b5f072c7c9457d913a151c44844e99cd6099c74544e789fe) (ReplayFast.packedGroup 6 0x1d4413682610d6a42743c18021173205c42898211130a0b54861400b810628f40424005801600142848334979306140c78e88956f092c7cf4ab59cbe2ad4736442d885a39ac78184271e5110b655b8e63085a3c0255cceeb0496396255bc429084a397255ac4471cc512d655c84b5095a12bc55b44b595722ad425a8bc8957312ac25884b31571300615d863a97f70d6403e83d68eeb0bb43ba4be988f2056a5f2c0bb017a25525b2c22b0335160e27d8b650b052b9e69b8ae71a5d2efe19d813097731a0c68846b18b5a1ac2588cba5162235c25d2c185030e363a5d0d05f1d7210a482a4b819af234e42168d96969f39ec1248eb295d72bac6e54b4d8e32378a295c68305fe14ac6844b47861619aa3a2c74502492d1626f845e96870fdc0ad4b3f886e3362276c35309d92cf6189867c96772f945e24b398016001c02d888d00c52cc61f783fd01051e5e1aa87968f930d646be46d78dae1f22597c45502b5028601e80a0964709bc1bf4b0d8b2e0d6c8744a87950e3fca577c4df07ad2b3e0038a9188b62a2620e8d0117f12a0e68c81851409294604c8bbf17f9293614180c901ad1dc63288771085d285e18781de858b0b8416249e387da056a47dc4830c1d1f0e23f8c828eef08d457780c28e7f0cbc19d81f886870d0c6a9473d8492072c5c24727843a44640cc465583d61952377c03107fa0e8a1b1c44121ce0d8a1b0c18506c11bae790845b1e111ba605280828dbf34040b446c7863e0552309c4c117d118062608b808b8f03ec17e84c3018e1b643f381488b4f19c429a856a8acb16c466644d780fa0eb2080c50f0202136a267c66f0e4e07ca092c4b505be0492247c303098e053221fcad71662396a196c5090b22319a145c31d0cf508066388b4f181906860c2812784d22b72091c1231cbe3a7c73b8ae91d39048e0918f0f1e221c6c76f41239efe1c24808412188ee056a072c35b093102ce6068a830825024e0af84b522420512047c22b0a421612023c28b0bf100ae17882ed00562e94047802b05da0bc447c82f315120b9c59d88fb06720b2c19781a10166133c1fa83ef07f62cf459f8b47008e039426284bf097208643758b4d16862d1435786290eee26142f08b4900ce2ce4142809305f20482059ca8902462d0425781270d1202ca093c3df024e1f0a0d0ca890d8e0ce426f80e0824f011c1fa8b3c82472d04238846914a1023e01582f105da023c059c3fb168d023e01583f505e20bb40598b450056023c25c8122811f0bc41768b3d05ce2cec1798a8901662d1407784a90d1200ac1ef815f0596049c5a4808f159e080450b8047034204948818b4284030ff401541a18d12057c023812506d24394033873f040211cc52641278056137c19c85ad0c26137c1ca843e816700ac26f82f305e20bb454480b31692068432b8629169a0fd459e84b3024e2d0c205843a834300ac1fa82f105da02cc1798a89167a12cc32c85a70b6a2c8c17882ed16921a2401584df07be23e41738b3b11f60b2c1978b43024e2d3433e8e870cf62a442b18565167e2cbc25f82fb041a03c42478a4c824f11ac344802b07be0bcc17882ed1512057c1738b3b05fe172c26091230aa2048e1f78b3e816716b432c83390056137c5dc85ad0c260bc417688f911f618b428c90f280570bc417682f315122fec01540918c02056a015c15b05da0bc40158a1705e62a241738b3b05960cec1978467090611dc242873d16922d0c52682910166019c04889e301b6010c02386df167a1abc2098b4722260e641e140b38126048c37486dd01f60564567409381ce2e82048c2ed05e21214526848316920a44343847716860bcc544873d08ce057c1738b3b06720b2c19d832f00ce02cc0488093024e300409141278dd21bb487286dd065a1cfc07d82fb097e2b3c597807f167d02ce2428a4d003e2c3400e873d024e1bac3578985168e14840d0402b85e60bc41768a8902be0b9c59d82cb06760cbc0158a4d02b6119c24184770e7a2d245a186870522171c00e80b50166010c09386e90dda1bbc36e80fb159e01ec03e8b2f167e0bec26b84bf065a2d1c26e820907c22c3459e85212151171e14885c71803039c0748155159d2ff617e814a8e7b11f424286c6811f0bc417682f31512137c04784b302d62cf2047c3df05e20b9c17682f315121a1c0af8339011e1f9c39e846b08e629465a180571499023e1ef8b3b05fa03a4343815f0296023c872873f08d62d0c09683fd167e01b450b408f96760bf4074814b07be1a1c165812514a22934078808f17492fee2578b4117f311f40ad4be98b9619aa5dcc5ad0c1d2e961fe8a16974303a40a88ace80570ce4242802b01c5294619c8a0e8d8f1b1c52680bd16811b1e06080bb14a11a6e34d86c6813701ac105809a94d711bc5354a2589de28925cec31102b12e6e00b803d0a920bbc02e4b818ba219aa3bbc5db08f21dda5bfc3131d05104e1f5841296eb2dd47c281d11b852dd60e681cb1bb505060a08b73818e03623bbc77713bd2dbe219815a96a3063c5308ba494f329e4865429990560a62598c26b22112c5e54281870492417a542c2491fcd28e626882691a99200e10b820f12211d7e49589b50aa626e20c9c011001200340c9473992e605d4495460b950a214a191c2cd05b22672161c55f03f50a66304829f054a)) (q (ReplayFast.packedGroup 6 0xa243b6842f017e0c9c42942898c2a1de4249423b84ee1014156823d0ba2227c11d87f70b320a6427f84f509f6185431c85c5130211fc0708b2913f2214c444819f0dc60a2244fc5d1080a0ab414c8c25129108f613b8405055a0a6427f8011130609a4135843f12d6096c2d9841d047a2a3221fc43f1db9201e0e2813f04ee101415684ff09f618ec3ba88071306267c118896a900f071409f8277080a0ab427d84ff047a18ec3ba852b002217443fb85ad083a0c9c13b8975129227e442980bf15691fde14c88fa8eab1d5412382491d3d1d565148e768d6b2d3c55b8601848e2d3a202c5cb0b9e260a156c9e90ba225fa11ec483080907961ff8568838b14ac09f81c5055a1ad4154801109fe1074536861504ee18044c1897713f22d1c3fc86f903ca31c43aa8449047a2d4c7e4475596a63f6a0f2ca6d0c2a09dc4c1830b0c020aa400884ff083a057428080e70fee3f6c7d08bbd127e07943aa8949223a0b84892897b01d622223fbc03b055208e4701872e8d6b04fc790861384ce3f5215ec0cb0566263a156c13f038a14ac15682bd131e032c79042bd84623c8406280cb10c625641938a26855b04fc15690451f3207345c242ad827e3e641238eac847b121420241c58a5629b427f84fb0c2a071411e863b055a260c4bb8b470ff21fec3f786f912da29dc4fc86b512920b34185868302ba0acc6388067210209f4150911b1642079c60c423d855207142958a6d02ba04fc30a8277130625dc341830b168e1fe43fd86f90c0227e435a89490c2631c45a980671ee63d4411e8241057a2c8410281e703f22482309c1c5027e09dc295897713f21ad44a486130f4b3dcc1238e8c8c2704fc01d86128eab08f41208bb88c2709dc4008b5c8c0329b413b8983168e1fe437c830b1dfa29d40a680e700ce07a43098920838b14ac0ae813f06061fdc4e980cb1dfa097c403889f01ce1d5448e81c50c0e18044b541c59dda07340e28c890c2a166446389eb05ba43d432747559dfa0034171875506620ccc18781d7128a05d40f488f51c321e940cc48c79dda0b9c15f8f39066607345ee489f8552274c2118a6d1db2052486a86f30dea3cac8a991011192166444f85ad118e27a244fc4ff09f6185431c89eb020e067c44f48c99dda13fc27d8f410c0e2c7457584891489201e27f84fb0c76267c11885b912d51fde2118a6d09fe13ec30a8b470fea44044038efd1dda29d43fb825f14ee18ec4c7864515ee3d042d6899b118f11ac2fa4807818a032c13388631ee61ad421f89588fef29b45a387f90df20c0c77e8eed14ea0534073806703d21804309843f123d184e187873f057d180617082bf06620942295c13f0c2a22e4464827711560c142e886010fea1b74309852b10762b442368283149a036477e8eed030a091c45088a705363092295c13f119214ac45b86131172185413b88ab060a18043fd85d10d061ad445387f704ee22ac13f8c871dfa3bb41208b2103ca07140c088a5114622841508a168fef22e413b88ab0ba2099c7b9843f848e10fa309c13f0a5622dc27f84fb0c7600440068009116209dc4558231114e16e62dc82568a57232445c813f09fe0044211841d0c2614ac45e840304ee22e445585d11fb6099c7954613919222e409f84ff09f618ec46387f705322f2445585d10c2616642d0825b114d184e21184ff09ea184c61285c48fef231c21188b909fe13d42de88c30b36172c309cfeb04ee3d0413388aa8a57004427f8423083a22e423488c9027e002400686150c5e22c417f852b1186172c30987f522021b7453588a70fee20ec13b8ad1099a0a44795842901ad1fde2118a268a571dd44538011001a002431788b1055a08c445542ad84ee04fe09f882b220904fe882829909fe17a427d813f1822190a09fd10518261dd427f85e90b920044004800d09f618543178c1b05ee0ccc18a8571011204fc45888b9119222d445388a5098219ac2ab87f70b820ab445082090a56310c0f48cbe855b0a640cd850d0a3e0ab4460413f853204fc291819a827f29b40ae84fb0ae21dd460f8807133e26e44b588f5128a082403b813f1a121f9c5fe80e701d20d3444f413f986630dc623816d036204fa60fc15d0d062d1c3fc87ef0df2307c60c80770aae30847138e31129a23641208181047a1cda60cc91f119e306410b820f126e27cc47b4c2180ee0acc5fe4c1f9316254446f892b0412342260dd105053213fc13885e89833249468488ce982b041c7384c1389f613fc88285e9053218ec608c30d04e129d6536830b14e9151e2a2854713b928464f78a108ebf1d7c89585570aaa27821dace4f1b4a0ed471b4c0b872e056a510c3d102b5227625884b3113903be51080ef01d222f2604c6890d0e276a247c06d091d2b3672d8acd1cb12f26186827295cf0c7c04446cd84d61b32547cae717922a3a4fcc13308822b44065885293eb120c1d149f1889609bc4bb47898f1227e44f8807713e9300e7c0901d1d361c247e34771895a1dc23f2cedb0ce23b52364c6c9046d1d3e00b8b7686c71f943a78362962b367c0e88e2495ef0acc575c2490d92426251ecaeb049609246d447838bba2d9a09bc627026d1ad614e9080866b00f404f8d0e85ab099c671426d8bf62fc458a867304e10986894906b0ca9047e01c8af68043062c2248a2f023e) (q (ReplayFast.packedGroup 6 0xa2654682890896113c7e34289851240ca162c4492031024613f8090851311247e440d7951a09a47904091827e035c048838f0dbd0246304813f0512035c048850d01d60b0c30a843f058a18a431a815b08ce11f41cc83a1084a214c4bf8975130225b414882d3095a04e62cd8138884b13fc27a85bd151a0bf451c842f084a270c50e89c70b9e06142ce86671e09109617e842504d23c12217c2691e810b1607582890586035c048843f151a3c8413482c512f50bf61348f2a858b056c23e897508063c5a0c1c1eb1c2d050600681fb03fa087c041409189fe02442f340d78c1203ac14482c309fe179c0c18141033a235c45088ed107e0c0c23585cf050a353477e8eed058a1b643e580d70bea091c2cc825711a50b1626187e70ee60534229803903d229020a0c28901d60b0c77984ff0512179c07582c305fa3ccc0c1842f003a04fc21f845d1e563c4c22184450282235c45088ed107e097c1628b7282831114221801d005a050412f848f118620ec06c86e10faa17d42cc8249092a229a247c25f088a110c249851510da20bc3ce8b730eb21b6451687e7091d124e12f8263058a2dcc40484930dea44042fa85990492213424ac29b219a066a249c14d17d601b44238b7910b50b1612f82630db21b843f387d5029a05242fa81e9056609240bc90a7046d0506455885312fe0b14148814085fb00740c184ff0512179c07582c305fa04fa22ec3910dbd10fe524815a885f007427f85e701d60b0c09f8eed05fb09a4455885312fe235c261846d05222dcc36c87e7005a0b16455800d103e2fac490831d16f2087404181f8830713fc14485e701d60b0c09f8009001a05fc0f68031058a060c7768ee504d225fc287897d045a16142ae855f124202240f48e0a83070b0c0f6801d09fe179c0c381831e6609a4455885312fe11b45b986e10faa17e42cc82490eb90b16075815b0722292454641ed899607b416242c393f22b4441d428981d604fc18c8289068209f414c829505260a5c13b85c90ce2056c0fd8a4909fe13d4161839908fa0e842e182fd085a25544708ab9048e2b3217ec409085e281468c81eb1702061445080c7107d0b0e23384ff09ea16241618095073611f42e182fd081210bc68c81eb1742061c502442f916e031c42f42fd89ea13fc2e1842d12aa270c4e08ab90a1e27da04ac2fd1622025426581ed830a117204acbff1812102410481ed085e031c46188a71182143c1208094885f3024426886d10d2136c3eb82411641102645280c7108d0bf616283e5018e230c45282fd11810f964368869108e0bf62878fa703d63daa162c4cb1dba062c77242c3914220fc46780c705863ba40f58edc8587234c47684ff09ea11f42e188e1048e167c7354289827e0c64138427f890a056a107c3fb0e25074e0e9818b031e387a0e9ce23030a38b20e2c00d04fd03ae45c813f09fe074c0e2867304e225dc2f3820f01d509fe052808084b7003459881fc81d707140e9813f0ce609c44bb80eb131e22e4118895904b603a4175889684b703ac4c781c503a604fc339827112ee08c44ac86710022003430a8ef305d604343f281eb149624c2107c0c5085d07160e980eb041e09dc4bb898f038a22e413b8977131e004400682eb021a225c0748bca841f074c075827712ee263c45c8011001a08c44ac82eb021a225c07481e79d9609a476c41d3917203ac4c782fd02ba04fc27f800909ea0cc41a0833904fa0a644e681e710c6083c4ac8293053625dc56885e711c608ec0e982d1059e0b4c44b890b13a2075c02989f3006214941f2423b8412085c49882c31395074e23986871642074c3eb801d07ca143412b85990bf1083e0f38863053227343438341066222e4075898f05fa04fc166820f04ee0a542e4867111c607ec4988209012a143428785851395083e075898f046225da0f3c0eb131e0a5c14e8977038b08c44ac40eb827e18ac4e8823b01d610245688863038a0a6414e8288838b08ec09f862b13a203ac2048ad110c6166412d89590b4242044dd40eb917204fc1898635139203ac25e862b13a2129c30a81e7139a0a641388977060630944ac82d904fe07120f3c23b117204fc1898635139203ac25e862b13a2129c30a82c512ee2b44181828510c6083c0e282cb05b209444ac41c58d0a057432887e10fda1f9c590814b040a019c0f381c4841f1a140ae829d0542256447182d90ca21f843f687e71642052c104820f00ce24c4158890a858b18ac4e886850626057413b832104e20a542e48671058a07ec13e829711c62564498886305b20c1c1048bcd099910be1938862881309dc19085dd058a0a264e6859d12b108ee45c813f062618d44e480eb0c562744144823b12ed03ae07380eb057e0b9444b423b860612f4253861504750a2631a89c90c562744253831302ba13fc27a861504ee0c8413885dd0ce20b140fd827d139a25642df89310b3a0b641838efb0d0a194479d87ed03d62c84498820503f508ee0a484950de507160b2873f126104fe27f801109f604fc0e2823b13a609dc4bb826904d617344e68299051225643ba863b0c720aa412d84890b66107477a8409046d0a2613b897704d609a421f423d933e172c4cd423b838a14ac536813f04ee10141568807047a174444f87f70b3208ec31785ad12f625d423484030946) (ReplayFast.packedGroup 6 0x15145ba823b9bf2111c6f541dd89f60fcc66b856c820b0be40ee409589be184404a802f063e09cc583854d07be019c1e8813f033605941658181180a01ec157810512ee273447189cb104e0a1411d850f0926058c132410598121114082897f136e276c41784bf091e1142132c26521c5123e0b18217050226dc1ef83cb04ca1a9a228c48f1faa058c10b82810316104c13190c2820b0f7c228810512e612544da4451851e207c41685cf0a1e085c68686ab1fc104161fa810512e212544d4410582c612fc23583df0c2a0b8425286290936100422885cf12fa04144c0445188d6192422884b10ee627743e584da894b25ec4ea84958b9e124e287848f9fc23ea4229c1850165111660483df0c2a23b446f88e9102611ac25f816307ea236c08288f105c218a447242e18fbe12945f342af80ce137c3088d0121aa096c15780d711ad0abe26f81ed01c22c3a12dc9cd11c6272c41381ed0a1e071600e80b283030f4400684fb010a0ffc2b6413f87a200340c04095805e2c1c18f8d0109be00340aa83ad07a20254308813f02ca06060fa80a7010904fe01790d5063e09cc19d82cb0576066c081897704d6184a081c28901d643fc133897f12da235c343846b051e0abc0c381810bee31dc5e640eb93e2113c1348f81203a061c46b409587a200bc0aa82730a9a137c30a850d0afe2bc403d81f502ca032c3078599037e195c07f809501d3272c41389d1181a225c3d59153033d032e2bf84f50a4a0e7c0cc4095a1aa340414482cb034615fc286854d09be00bc004800d0c2a183c2cc81bf0cae03fc1fa839f00ba1eec0ed82f50b6612d404a86510fd21704133897d181a207a04ac981019221c2017c0eb01d2025401782771e420c9c1614091801a08740cc86e903f100be0488d01027e19cc338802f0196040c0e2821f843a07ea0e2c14707b9041625886890a82448432941038282051c08188b512560414412806b0307060c706410581162b2a081c141028e384c1fe80d981b22294037881081b301dc036881881970254048813f0ce2177401783fb01960c9c58740cb8f760ff40068b3107de07f406580d90206351400f8b1f104a155441641038c161e2470640d99df23ba40c28d4a819707f4450881311d2237c467855500da385a04dc299019500be09f80950bba19c404880eb05861eec12d802f0135032e28f8b648137071400e810307f6026c065892112fa0ff41f7881f12e601ac2aa80b31c56061c713409b915622940ba83fd07de204458288b4812b03a404880eb027e13fc06c8105013619cc33885e703fa09c414a827d05260a5c1078b0f043e031c23680951141087e587820f107e21b4235809587f6025204dc10501b203a404884df01d604fc13b82c3013606ce150802f01c5040672681e91241026e13b81030366007404d88ab11860a14235821f114a05d4104810107f6230210fc285063a07f40fc855f040a230413381008137007410780cb12fe11ac170809b12420c740fe81f916f215342af821f12e625f440f850f00da02ca04dc28f003a078c104809b0596110c33f83330b0a25f4287810103d23932221c4fb0cea05942c0842587de15b204dc209060e0a3c343815d07be1a9c59086af0fae026c26d881f07fe25f2170c34106720a7488d82e0836709dc081820f09be038c1a08339053a446c0d980cb05c324844a481d911fa05b47b981e91c5106ce45588a509a205d409dcf73031e3f82082c4250121040e46b80cb11410366048800d166203a4048813f01b20c740fe81f90916159c10e821f1dda3bf470c820f1e66061c45088df00da204a06cc10301d2024468084df01d6041413b8eed1e263bf470c84430072248449288a5127a0c0c14282310566130c2358a41123e052437a884b0dba0364423410582060244075813f09fe19cc2f38271052a09f41498297041e2c3c0f688a1107e236446988cf0ffa06cc0d282b30b8e091c76e813b1c15040e0748091027e13fc18982e10206041449e84430bce09c414a8297041e23b458781ec88873bf40f48e18820b0b84074810485c3024409f831301d2051c22184ff0cfe07ec19085e6828f003404083f30111040e0748103020b110c0fe410381d6051c048813f0c5603a468083df020a0fd42358687096e26b44598f211252129c0ae8671060e0f74081807713410416075846b0d0e051c048813f09fe0c4c0748d01094a3c8433885e707ba09c414a8297041e2c3c0f688a111be04144674147827e18d4189862b01d202441ef80eb0022003445e89d713b20574261868708d611144d384b109ba1dfc3599101124e257417082bf01ce043c0a4814705d60c1c18180670526446c490444587ea0242221c48b1e410b4e2aa806f1c8103a62e480911a0203ac09f84ff002209dc16990d518c6107431a84430586113c222826b115625b444480e91eb5111689283392101110e2e4844304d23bca221c277001a22ac4b6844312e62de41f98921103e02040358748888722ac212874900ee1112212c00d16610b4e2e4827701223404075813f001a0a2413488ab084a0b4c223844312e6114c04180a316ea076c47e44539c2207a4222c06d1242207c18e8cd6888709dc0068b7907e6248404081e91c210b4e13b88ab001a2cc41fe83ef05a63852212c8010f190b4e40f806d12e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18541798165014e07f45be83dd01ce2b041278689015a08940e382af00b209b415c8163033e188c169893108d224ba15cc81f04622082136c959103a253c4aa8469045f058c31140ad9a02011c33883fb014613fc2f380a707ba00bc18f81fd05320bcc0b280ad04520b5a056c299063e0bcc0b2822f015a04c2053c4ff008e179c14c802f063e028c1798165038e04c4193865f04da0fd405382991a02002427a800d00be0dcc15c83a6838f16b432f40a3808e19c4017831f038e0b745be82f50652028c095432980120034194805f02550ca600683ed010a30f40fd42f5805e27b416ec4ff09f603fc16e41c7801200341fa81c703b60ff402e426585c2208a12dc54704b507266e78dc7030a34720e3c00907f60fd4006806307fa071c0e482651019072600681c70012018c17081c9001a071c170800900c62d3400681c70012018c48885411bc50b86349804b102d0b5e14c800d0a46066c10e809484cb21fc0248b4c83932d3448c41c78012003402e81db104622446768693169900a61148028828b0c7c006834103f6025604283ac808f0fec017831f160e02541a084fb008e019c17a4047812a0a640238339068205140ec8914828b025414c804713b6071c0178b070a9a04141fa89aa820b01242a282d6808f071c0b1809505323024017831f160e041419c834107be0044004800d03921ecc2e08987028a0ebc194806707a20d24023846b21aa318c31481d900be04bc44e8424808f02540e381c90f66261c0a2832900ce0d240178b0707a20ebc2e0829918120c7c082804706720d0468084df07be0024006834504ca010c02f898503860b82132c3af02c6075c32f8265096210963c084bf120a26d4024898486930ce41a089cb130a010c02481d712150d16235846f087626ea194c02f063e2c1c04a834109f60bd60fc8424828b072404a833906820ca43d59153005e0c7c5838105008e025419c861507ea051216ec0fd0c8105160e18009001a26a402f865f135a150c16e81450ca6224425390af134d0726017831f160e0414023809506720d040e482f5065307641fa890285eb0ce42a683df05ea244c32f83f513590bd61fa89a88393071c04a802f063e2c1c082804706720d042a683df0012003430a83af05ea070c10880490392017c3f4865f0d5e151c04c80f51b9e019c0f481f9126d0bd619c834105c203d42a081d90cbe2462170c3390682076448841c9875e002400681c30092017c32f854701ea371c4ee81c90962194a12dc9110a8224620e3c095005e0c7c5838105008e0ce41a08615038e076440b41c7853220bc41683390a9a0f7c0e3865f1065071e2a182dd12261eac8a9864f0b3a095c40e410587fe123a023c3fb0b32025414c827d06720d040178b070a9a34041ef84ff0022071c314842103b2011c413882d105e205c2358213020a143c40982950542207c404823b8192035a082c3490bf1011e04a81c7002213fc3148421005e305c14c859909be13d4023852505360e545f14047812a0ce41a081d9002213fc2108299005e2c1c2a6831f1a0208ec0238293053a0a6c58783ad00ce06fa023c6150a9a0ce41a081d90476058c00884ff08420a64604827d1a0200bc023825b08d604144be8997122225842e782cd05f208445fb4105847609f414c825b08d6058c60482e10b9e17d43e987d70b8203d417a88f9020a253217ac21902c60bd447f82cd05f22c8217ac2310a8a0fd44c442e1853230244bd815501ce0fbc1fa82af0c4625c212dc97f133608c44b2424f92fa265c1188960808f0ce41a081d9052a0a5c587804711d224444b0886902da007c6ad4047852a0ce41a081d9053209f42a6824f04b625944cd8915059a05b4023425b88d6143c12d85f8849f0a6447688e508d612dc0b18299181215341ef84fb049d011e14a8297161e058c27d8299181209f42a683df008e23b4472846b096e093e1f7856d11be446c1fa806705c2236a023c04710da11b400f824f15ea3552023c46b0a1e011c12dc345181908ee0b1829907be27344e5898f12160864167823b12b208c44bb8295052e238c58788630a1e05b400f8d5e84770a644e6827d05260a6c4bb88e305f2143c87141c7812a0a640178b070a9a0c7c68084ff09ea16fc149829d05362c3c0aa820f075a435403380cb037e25dc12d88e310c6007c26841bf81d623b446b883f0b9e032479040eb851207b4075826712fe124c4be40cb904e207c4098809019207b204ac02f063e05541fa802f160e025418f857f091e002400680cb01d20594092c2ef10ed03a610d8124819700bc583809501960c7c2bf848f0012449c07480ff177e06fa0cfc971131208c44a740e9805e2c1c04a80cb0b320c7c22880e8824b0fbc57840cb8afe137c27a84fb0c1e149406583ef043a15b2074c009001a018c2bf90d501ce00bc247850d0a9a34041ef861501d20994092819f1122203443f857d0475067e3a2819f0d261fa45e0882c824b039c2bf850d0a9a137c30a8205065205940d180cb05ea183c2d984b50ca21fa43f585c10dda12540928693038e205a24ac899181a2032247c4fb07e6077403d856c88a300440068c170c520452132c9dd106626b4132891884772dd4024823a888b25a44a788f90a3a221a157c973131608c44a84095805e02541d642658092) (ReplayFast.packedGroup 6 0xd040659113087e161c245802d067200bc27f8615180a15740ad838108ce11f41cc813901ce03fc16e865f0776170c14980eb037e218c3058288837f0e040b08261139a27244d981bf134909860b082890e7208ec4bf897b12e206fe343862282730ce489240cb805a0ce401780cb0cbe0b7489240cb819613d427f8299053604e2065c599005a0ce41a081d905320cc4023802f09fe098414985e7224a435420280fd0cfe0eb40ad8b0b08ce032c075c83f11ae238c56980d681970cc427f82990bce19fc604827d1006032c4e6886312ee263c48583790bf2058416782f91799032e1d680671616153427f85e70e2600240df84d7006203ac06541bf80ce2c2c2a684ff0bce1c4c00484fb0ada01ec01881bf01950de64e6850f1395098627a84ff053204e62e18093808e2fe2016c3390532011c01784ff09ea0984149815b06f2024c1308293005a0d04023802f0c2a0e9c09c855d18a904e60ad847d0672197c233834103b20a6413e83c311f2259444388d312d225544b082db0a1e04e21e1c2990e260ce432f834103b20024508857b068e2a3c26b8030874f011c0ad826105260a6427f84f5068909b613688da812709841498299008e13fc27a809317f2170a049c02f0672024c32f86c7084904e62578138868f28d444a885e828b0034004805b11f2221c469896112d2207402285430391024e1308293005a0ce41a081d905320cc4023802f09fe13d430a80e721aa056c23383a7220a19c40a283ad055e07ec2c385bf18120f0c1a3895911f22544443896112d212fc1f1854301250d1e3898a111572096c2bd83e5068e027c1cd83bf08fa268a1a3c34701a62a3a1e1c71309fe13d42df83c3077e027c22289f7068e10ec0c788ca888b254448f88d312c21554588443b942205b43b343c38e2613fc27a85bf088a28444fb825b135626a428788da874f09dc1304379884a197c1a2c47d0b850986023815b08fa0cc40178159068a01ec0aa8261008e00b414c82a709fe179c1a084f509f6095c2de8451055a15c479085870ebe1c4c8308fe91f661c247614345805e0cc40aa8261070243540ac804702b60a6401683390682076400484f5001a016c0188085077e067c23e837309fe179c27a83a70a4a30141568dbb1b6637b46eb8a3b1bb90986016804702b60a6415384ff09ea095c130832788fa16f2130c02d05320024198802f02b201f4018800d06720d040ec805b00fe0f140aa804702b613fc2f38451055a09841e1819f1ba636ec6d98d2101a6182a130c3390682076427d8399070a444c2b5834504c23dcc7c58fb31f5e07ac2ac426189f615ac1bc8327039a09821bccdfd204a00d41bc4345868a4182016c00906720d040ec800d005e011c21d802d00c60cc40ad8159013e0eec1cc819c805b0d0401680b488770a6c14a800d00120ce41a081d900b6011c1df800d00120ce41a081d900b613fc14c85e7005e067c21d82ad1bcd10ee27f84f50c2a1b1c0738451088a16fc51e404787f6011a212c339066213fc27d863b0c72042c15f404787fa011a170cb1105c23dbc0c58fa687bb10141a6424f867607ea023c3f5008d085627f84fb03be088c31d82f102c9071e1978bac808f00bc023821505ae0a6426f84ff07ba17a430781c7084a093a194cdc9039a37d2127c1db033e2d3427f85e9123a242c48888fd0ba237f41938551065224120cfc19f049e240a212c4ff09f61014097865705ca18ea0e3c009001a017c02e82ef080a0764199821b038e0542202c4ff09f603fc07e864287bb085414c802f062e09c216bc4fb05ad085602384fb042a0b5e1f78568842b011c01784ff0bc6085416b82ad07fa412c1f7875f06361ec410f871307ea40f4004800d00be09842ba882d13522444024871884c33ebc7f28df9030e09821a4c9b70a1e26d21a2cfe11f52364c6f9818504c3072c130432980fe07f2193c91d1222154c47b42d7862e31ea156c327055a273210ac3fd008e00bc27d821506520e7c1f78569043e0b5c0ac83310666066a194c4fb07de15a410f82d702b20cc41998198864f10144e985cd12ed087e18d821e842b13fc02385e309f62c3c1f78569068a085447a88e911c6237c2e58551209508560238b0f07de0d1438984ff0bc60ca44f089cb105a21a42e58215003e0c9c6b381871ae50ca60238b0f07de0d1427d85690e2613fc2f182170a1e0f74193887506520d2442d4327803e0c9a1eec835104e2b2c2e583498aa241821a2c4fb0ad21c4c4f489db105e21b447689b7003e1544170432990c621d42e5886c864f364c0238327106a172c41343279b261384193827712ed0c9e6808d7f008e0f7c0178405089e111c18b86c51b1a019c86a815085eb36142bb8d6a85c3358c5d28d7085af00340e342d38a1e0d9a15cc3ad005d08be4768813107e236c4728473045d0abe008800d0c5218ac08a40bb951e2d3443f88f901762102136c8e90a8a232a02ccdc103920acc46c404787fa011c02c8671005e0c7c1f7814504e1099612d8a10849f067c170887e83a316743a241c787de0212051c8fd11fe08c447c4059805e0c7c008800d014618a43158059022a05520cfc19f008a09920cfc80d00922242056cb4d03a216ba053ca0b039607346d64059814618a427f80470bce1dd4315829907f619c4017831f1a02)) (q (ReplayFast.packedGroup 6 0x12438c81c8808b008423b80e302b6083c004800d07ea017c07384ff002213d408a8497168a34541c1804f17c6138c02283dc8127008423b80470682038c096833302b210ec0068085043e056c10783fb181200241fa804b00be05540738615021603f4078819f0175011e010847702b60fd41fd812d008e110427f800909ea003427d86150196118c230838d0716067406b808500160c6c06080e7092e15a40498b7f057603f40d1805d053207640cf80a10b7e0514075825b1b6e37e46fb81c91bde1a3c6e740eb935622440e889ac8143067c14c8c09033a0a7405080f1053a0a6412b8599057203ac23982f9037d03c611788de81d721c43a288368127008423090fb092e067402384ff0022003427d8641022a1ac4049816501be16e415340d789fe13ec0a983ad173a42d2065c02108ee056c1fa83fb025a13fc004800d09f60b24060808502a60eb40ac8b9d080a1d7c197864300ba125c0eb8b45033e0e341c58db91b5e37c468f82d51ba1030618d81fa808f00840068b27062e0c8413b812d08ee056c16483fd03f60212017c795159100b64b989210aae260a010c4fb09fe00bc01086c70f2a190c023815b0a02004423e911c8043011c0ad8483005e008401680c105ba011c0ad84ff09ea032c67c834481970bbc32f40218182011c0ad802d005e13fc27a80d7090611f467c85c3019600842458c7904c20eb415640218196011c0ad847d09ea13fc241802d018233e42e1802121aa0f6c1c783850722067483f83c28197011c0ad847d09ea13fc241802d0182035c67c85c3005e053c13880eb01960984585867f0559035e023827e8183035c86a80e7008e056c01684ff09ea040c23e838f070a0e442428483033a139c07885c301820f741308347169e2a3c225842d11c103c627f84f501e1040e06b804702b600b427f84f5090a120c23e80cb01e3095c12886570b79032e016802f01e2053c13890d509fe13d42e180ca81e3008402383d681d700b427f91050ce609c42f340c189ea13fc2e189cd12ee225c4dd89590182167c27440d7808e056c016802f09fe13d416e809301ae121c24082510b86197a06bc02f080a0eb4023815b08fa120c0178405063e00b40498165040a03f407f802121aa13fc03e807f04e2179c33f8b0b0aba04e4604819301ae08ec485898f034a24c206bc97711fa25b4490897d12f6207c4ba82cf05f612dc25183eb01e102860b1816110110086023815b09060082049c2f305b9012e006822504360212010c02f0126053c016827121aa039c023815b08ce002430a80d7004203ac202810302ca02841df804b139a225c4e989b3121611144d2410389fe13ec32b8c0081d7035c27f802f0126053c01682710bce011c0ad84f50cfe10ec0b28657064d008606b84ff005e024c0a7802d04e2179c27a80210cfe10ec0b282f105d216fa010c4ff005e024c0a7802d04e2179c033838121aa13d400684fb055a08540af8c090ad214943d881db010a1d7c021809f1fd2409479e8fb31a2e415c83080211b31035e27f802f0126053c01682710bce0e0486a84fb01d60ab406b90f10206057c2b487b10ebe409452d8f3c82bf13fc27d89f3044e068c31d410389fe179c156897712b2184c30340d7805e024c0a7802d04e203ac1568405008e056c233861501ae27344bb889713a626cc4858687050a057c18284c505b619ac3fa87fb22022c842fb82130a1a160c4e540d7805e03ac20284ff0126053c01682710bce0e0486a80e7008e056c004800d0c2a012c1dd83bf01421d9402d81a302ca066403d82cb0732040c06b404b870213fc2f38289055a119c004800d00c61144157819f00f6081c48a889b009626aa103c009001a018c1c08289055e119c3438285040e241443f88f712062474262815f0602155c1f084b32245081e1c08207090a08ec41b420782be0b6c02589a1125226c426283010aae081c5dc445192fe25cc4c1888911fa25c4222c687098a0f842d540eb84ae03aa157c2671b75035e06b896d1242069447e40d7870213fc2f380d6827324f44cd81a5122903ae023815b090a024c017814f005a09c415782dd07024354023815b08fa032e27f85e7019603ac09c443b801a13ec0fa8d0a855f0abc217c2f30cbd0ae64f287451135024e15c8092878711f40fe83a70785024e023815b0126120c88243e5868e2f94426409387ca00bc202804702b600b463c8159065e1214049815b09fe13d41288483084b170c13043e5805e011c01685c918f21824156402d808e09fc01643dd92ca213446988f912aa221c54182db0f3501161a38a8f11da2384409887d0b3e01146d843c388fa234c48f89551506281468c818703d62e841d08b80874f1c4c1d388e1138624bc4e0850f13ee3dac0f48e22874f281468c89f70e66061c0f488ce85f30a6413e8a8f03da1344069826b10da20dc3dc887084c313fc2f3813904c221b4426885f10a6167c1a384e884c309844bf894912ea167c05f8ec484c3032477e8ad70c0e2f944434139939a25dc4dd89590b3e28d427440eb847625fc4a489750b3e02fc74f8e6b089e3b12065c4ff0bce218c436884d10be214c144859f0b9e409c82c8449085d00b61a08047005a032c88981390a4203aa0dfc97f12f625c4343862312e504e601783dd084903ae023829909ea) (ReplayFast.packedGroup 6 0xe45c642d586aa1b420f3cbcb03cd0a462ca85e6816312e4058423b884608ea08fc52d023d074618581d0851f0fdc1dd428d8b1a2fc2142c43706590a0e28c856484e7141461f426d8b2a2b3a0eec47d02d506fe2fd858d0a0a16f41768c3e825f076c1118cb481e30d443be40ad80763d72051c03b1e99015e2f485e500a32d145f44045848e389a010c02108ee0112023c283052225fa022c051008a002400680f1037e011c02b815b07fe017c056805880d32684459806d10450166451890500da205a02bcb43008f056c0df80f100ce014402280210012003427d80570a9a0a3c269856922361cfc33a81f903ba09cc1fa805f008e0e345f98131033e142c14682bf050a028c38c80a7048e371a023c1bf00ae134c0108761037e015c269802108c206fc02b800909a60fd4028800d01e2019c27d85690cea077402f8045051e446c139873f00d2038c0238131033e142c68d82bf00b209b40f6801f15fe031440840f1804204b407881c700af015c0348051008a00840ad83f5001a2cc409742c98b5e0722097c1fd11ee24ac49489370a8a0b541c680d9009d03c60b580450042003407880d9013103c60ad805109f600342a6804500120f7c1fd84d30ad215b433a911b0e7e335c139805f040e228c48288fd098e0f2c07883030dee067c0a580e7025d081e58a81cb039a368a027c009001a017c46788f71252013c40c405789f6078c0df80570ada071e1fd815a80af056c006804503c606fc04481c700a20fd4004800d00ae0ff402f405780d60b6c7208397072a015c0f5820716a238ba0e3c1e3008a00840e3815b025a0a3e27d856d07fe08920e3c1ef01e707a47e8408f83de03ca034c021025a01a402282c903c6056c0a38051051e0084004800d01b20fd4112805f1c82071c2aa8905159601244d04069808a0b240ad8051051e0b64047806885b701ac4478903076a0b3e0f58e2a80d3078c0a3817f001200344608911100a26a416783f300be01a441642cf936a01dc16742d983c6051c5ad83f707f2244411282cf911e01aa164c05105920a3c022815b07fa0b3a16ac2d520260f1c82042d5911e3892167c147114a23dc1678b5b044a223c71042cf90321ffc47b817f0012003402f892900d3012419480490e32368c6e7806916110b261478045001a07f415dcb3102b50a3e010812d051e01140ad84fb0ad215c400681e510ce446c5b242b991f2210405f8906847708ec518859b12c907961e881e501310a3e02280210cea0a3c0ad42af883e3452147c4fb051e160410e812d0ad90a3e00684fb025a11dc06c815b01060fec57d4285914e23e440e896112a2253c036810484771684518422f814a077210ac3f10ae1084e4a88557123d0746264814c838f07bc0f58da0827b08740cc833103f503ce0f48f6e80d701ac71340e9923e254403b88a680a3008402880d988ee2a72050c8ab12e601dc490405783d6349a028c02108ee03644f982f100a2015c61884fb0ad605a407481d880d707ac70f4057804204b4028850d01b20bc44f98045001a020c0fe822500ae1d7c7138e31038e07645ca8341044602741398e5504d2207c4be845311ad015e06c815b00a20bc44f9839f00ae008450c8713038e028202bc34103b1014606c82f100a2088c0ec405180a201ac0df8045040a002406c82f1006200840ec834100ad014606c82f113e6076c0228009001a13ec0e38099056215b42b581d102d20fb402840999442020a035c0d905e227cc0ed8043102630c447483eb043201144508615119e01ac04c86c10fde1f9c09e862b0c52236447284bd01e6381a09ed12f027a23d2103ce2d03d6392206cc1db001200340ad80d907ee264c65a4205801a020c0fe82e1042a074c1038d25030e349a06cc22f03b6071c0ad83df008601140108009001a185402e82ef03b208141a0822304360abc10980a105d60362109c4ff09f618e460a863a81b30a14006808109fe13d438985bf01b2084c147823b1356253c28782b8851f302446089db105a25844ee815d060e0a3c04c82d9218508ee27f84f50b7e08ec4b489650a82143c723423b8572143c417823b13c90ae671182491c95084e48f89371282206411d892881b313fc27a85bf01b2084c096821484271c4c0968212855f00340ed800900ba0bbc0ec821b0682056c27d84430ad50a164508813119e23c446d88e911a601ac11dc2d90a820fa2117c1ff0041089e22c815a844b036445a882500d624aa10fc8ad104201ac492421581b207bc495421392a20d2458b8fa6840f074c69441d1808a0044006862b0c52045a0dfc12d004101160108477153a01120afcdc7049237da0a2c81d16662582081c5db08c503c66d082691b4d03ae27f84f50b7a095a06bc20d0432206205dc9051222154448e4093873e066a023c1db108220fc42c804f10110116023833b06820944004800d004211dc0ad83f5008e04b419981590096017c27a843b010a087c0aa8341067613fc022809301c6028420284d50cbe16b487d83731a2a284c05d80cb868e0f9444340bb951e029c46540a18bb619fa049c0210012024a022c009001a0084023812d0666056421d8085043e0d04022809380ae09d2022c02108ee056c004800d07ea011c096833302b2012c02f843b010a087c0aa83410676024c0988044809f))) (q (q (ReplayFast.packedGroup 6 0xa7e1a885091ef2400c77f8fb9030e1162053c4950b1e0b4427780a721f6125c2da8638814f0d4414f8f570b320b447bc81ab01ee12541a5845b20063bfc0538021088209ac1a68e350e9e35d40c784718dce3a421a6c13501a21b5438690b31f710b4614f8351092a0d2c22d90031dfe029c01084411d220b44135831f076d0b4614f83511d220b441a8829f1eae12541a5845b20063bfc2208471053e1254053858f00420d441a5845b20063bfc22086cd04d6103418f8b7685a30d341a8829f1eae3a4424a834b08b6400c77f80a708820d2c010835104d60b440e18b39063e2ddc238ce3506fb04d4240431f86a2005c6ba8f791986091c36942d1800213ac5b4429f814e125400d8c8507720482053c4950b1e0c7c2848437094e17142de829f014e309431e40a7892a0c7c21b85090b1e129c2de84790b8a43ec010841502b604ac026801906fa029c31b8a08814f166430a835303b6029c440838316e9029e0ed8355014e2404484891b10860b4405e84710ee1129e01084a70c5a2822053c69b169a046405344a795fa0a12251c1db0232220218fc49506a23ff41a5845b20063bfc6ea83511ef20754135831f1709125624a802106a23124214449586aa0d4c80783550946125481744a58706056a24ac355205a0e241aa8d83070e1252251c3510851126e0c38126892b40ac5a88f8e8927008450440cf86a24004801838b07fa3fec66685ed1586033c41887bf003e2b62247c5ed01a621ba046c3551bbe360c0468e3a89030acc3b140cf819e1b5c2eb4473875a015a237cd01071d069e8708695034e1dba236c33f171e110a234c2b5154d118615a8ae088a709bc2298bf488b309bc8778453a0ea1762228d0a915da0cec50144458f821e2c2f685d30a2219842b985688887062c289438f871e056a0f0c2471601064604f8b9a81b711cc88086dd03c2064406d442986aa3fe2203c52d039a1a721eec0f707b910162998269056a2a5a1ffc13516450fde15a893e87d30d4457143e5804214e21eec45b02ad0d96562870706c90f6e0e58026876b2344467801486ff0d6488f437d853a038a1b8c041011101d623b845e80e700d4352407186a601c41bf80d115aa1b5403a90ba80e30d4c038875b06fa01dc0398c9c80e3435c2a7807102f90db62f685d4868b0d443f14327879a0b5624c811682470dc406740f781ee0d1477040f781ee0f74193834502463e042848f890a0e3e0c1b683b51f0e14a43cb82d5217a1e647c58e7706aa13c412584290a96192c61543b581ee0f74193834502463e042848f890a0e3e0c1b6852d05aa3e2c1ed8e77049610a41da82ef1f190f6e1b68327068a03dc284825d1f1239dc3aa842917560bbc39787291f1a1da43c283da82470d1407b83dd1ece0d1407b83dd064e02dc7a285090a0e048a1eec32707870e0c1c2815a87670e246ad436d868a3e4a1a3c34706da2d842d08b6a86db167c2ce8b62868f2d2c5a4859b16810d161a2836d07860ecc5748249068e03dc0e6852d0e3628ac1aa8b82868b0f0c1d9836d0492061c19385090a0e0d141ee87070d761b2c12b88d507c30e240ce43dd86da0f0c0c3853b07650d161e183b306da061c5748345158a39821a2c36d07660f0c5748249030e0d141348f21064e0e0c1a385070dfe41a45dd81e90d02384c79183d314b10db61e183b3068e1c6c193850701ee0f747868389064e142428383dd1cca095c1d98a81085209240ce8d47030a0db458943dd876629f41a343b3864e142428380f707663f7c8108f311d76099c3738185071236421d9c3c3064e14241d987091e3d0d1e1ee83e507c20f0c5748187068a09741348e67049213c42148ac50e0a1c0c3b487991856168c1a38f3887cb0c9c28383c3206e0f9419385090a0e417476087091e6d0f9657481871cce2d7c562909f0f210f861938507206d0ece1d98326836f000436581b7035e2db21eecaaf064d0f6e2148c2b0b46110429f43c39d0a0c9c284825707863f3c19385071f9a091c1ed87d114650f6e19385071fa22b6c2ba89628787091c19385090a0e3f3c7e68fd307ba1ef41e18fcb08520f6c5e28fd487bb31347e743db88521dac3de84070b4a122432286470f0e3f5a1e1cfcf048e02dc3e68f4c86bf061c1af43b58852123435e84410bd617c461543738a5a3ff21afd08b15890d1e2208624864f0d7c7488eff064e3ee43848346869309a40c38345a14a2f7a194c26908210c9e193850506be03dc19480b7068e0d147fa8ff70e363d521a2c35f06520c9c1a3839309e21464009801109de146c1a4838f01be141412b80b70a0a0d7c1b983451af63a5c0698185148d0d161af82490e4a06146a882490a0a0d7c392818506890dce282835f1f7e3d2c38d8fc086930974133826b21be3f0a1a3c35f1ef10ca6194826706be3ee2194c3270a0a0d7c1948347200e299c804434786520c9c1af80f70a0a0d1c1a48a670e8e3a5a1a4c7f313de35dc74a84290eed0d1e1a383931fe90d1e1aa852d039a2e4c6078a98868b35ec38d8d76865b09242084329864e14141af83291aae3df473a8a0504961dda194c35f01ee0e4c7bb432786be3fea18fce91048e3de2174c24905d103d633680f486070fec30442f9819e43740be42ef856a191c36442e9831e05c216ec309099d0b6e2828c8c85b3) (ReplayFast.packedGroup 6 0x3bfc802826b018615bc1fd80870266034487c872b0dc9021e0448087007a08b405a83930b15030e1a88b67079a19ec1b8831308d225ba046c08d0736302a053c021161902361e18353011a0e546be80cd02b502361e183531afa033400283ab20220fec061802b014e404c7bf818f0119030e1e183531afa40441a9800506aa403c27290171efe063c17482490dfe1c943c5825d0a2a17ac06140cd86aa0d4c80780051efe11dc1cc848309ca404480b818f05d2092437f87250f16097428a80c38bda0a4480c408d91d623742a0854511e61f3c4664055824a0762002c0c306aa01540468353201e00140b38380811b0d541a980c3201e015400280a702420ee41fc8387071240ac6c1808d019e2052061c055063e0d4c069802b2036404c02a80cd016e030c59f901706a61f647bf40d386a6404c1a98055019a02dc0618b3f202e3a64125841b0846435408d40c383fe030c0668353016e077420e8595203209ac78440c3819a02dc02a835303fe324406190170b2a107474c8bab04961ca43c280d281870d4c80c80c3019a042402a80b7069e0dac0b58a490029030e1a98055019a02dc6489017000a0e9471c811902d60e64241839b090a404412685ed0185034e1a980cd092e034c80d411986a63c22069c42302321692066c35305de3a6402a80cd000a0d4c1778e3902b62bbc1cd84851afa3c240a980d3049904663239012819b0bbc1a98055077237641fc83ed1eb6001471c8e9902560464449880f00da01bc06687a111050bbe0ff82ee863f0e140b542ef870200140b380548187030c4e7429f9b12034c756424d800a217441e834b00ee202c196884880ab0fd41dd4005800a0fb41dd805507320bba02ac00506a6015480883d30499015600283ed024201541a9829f16162dbc177831f077e324420e87a7202e13fc2ca8397203235f42f687551efe095c0c7896711aa0a8c30643bf80aa0d3c00880f7082e43a450f431f86a60b4420c90171d321654241839b090a3c2480c848f1af90bbe4f18004853f0014126c3ed13c60e141ea40c3818e231202ac355000a0d4c807835108520e1413d400586aa0d4c002831f201d0016061831f000a10cc02a83b902b5046e177901a80ab0d4c21b90171e1237641a9805504ce3f1202ac3530e7a3dfa002c0c3000a0e640b5400581860dac1fa8353063e3c246698ccf03fe40441e09017000a324474c80b71eb6404c1df829f147e0eac6be8467090a034c005886510ba21ac02a84bf07c615d441c811b04990f061a9831f1e12030c1e0839b02d50f062cc83f506a60eac6be8483090a3a6412580d310c221bc427859b179e21ca18fc1ff0701030e1a883531fe22ecc80183c908820f0477f803d04d60c7c06190c1111a002a18fc351063e3a421e4c35106a60e047f84397803243021a6c15b08f211fc3d3434b907a01b442e432d87f21cd2168c4370b22106214fd0a9045a1142067c18f1f1d030e13b8800814f030c1a880a7053e0d2a061c477065a0d4c05382d1094a3c246be90130056406c75f80cf01850cb61a982d1094a3c246be901302fe37647bf8cb90dfe1adc5aa8e9885a311dc605429f88b6400c77f817f04d611c47bc424d86a60f22088c4550949033e00d816b1909030e32c90171d32191c0698872814f0d541a8842906a6403c1c3835506a6403c1a883e1085100ae02680a706aa40c40158fcb018640cc06783931b0609a41968f8e819f0d5402680c3206600ac053903117520d5481585ed1f960d442148f8f030e0f8447740c38186089c01540c3809a0d44214838300550136015845502b6116c1a883831dfe0d44801802b014e1104135838d019e35d201fc2a90c7d00ae01f80a706a6013474c8f7f06a6405c809824d0186073401540c38c7a0aa4061404d86a63dfc80981cd03560d4c1a88ff1082a165c20580a7092e04440268507202213bc7bf9017202600fc14f9019175217b44e28917172a18ec4f382a90b42030a14fc1ab06a60d447f884150b2e102c24b8111009a141c8088f7f2026115c0ad812d072e2aa46be90151732063c530411186a63dfc7ad901306a23fc400d8dd902223a620d5c35506a6403a01fc03f18fd044609581d5094503361a98f5b1d323764095811910f100fe2c985c9014e0d541a98441201e404c80b86eb08ae0a7c205840d1d32056c01f8f7f049a073406182a90c8200ae015865e8187000427581cd19f900fe1a983511fe23a648098633049606ac7ad839706a63a642118d7d1d6e034c061884f0d9e43e406681330222045c01f8e5083570d4c0d5429f86a60d5480790fb1eb6029c80b901303571c6c7bf40a786a20d4c053849503563fc421b82d10c4e14d451285db053d0b460d5835306a2124c7f8429f86a606ac14f9011092a0d447f8843721f63d6c80980a7202a19fc5e88575066616141598998853f06ac1a9849506a23fc4053858f00422f8421b8627144a1f7423c846283571254053866100420d44220845b03561414586838705a106ae053849508b616640108351053e3fec0d584371412189c663429f814e125422d866100420d44220829f0cfe31248018ffd1dfe3de413585d90f7e427454f8e90853f163c053849508b619840108351069e1104198867513be0a7c2818627144a10dc168d0031dfe3ee47ff81eb08a5)) (q (ReplayFast.packedGroup 6 0xf344cf80f509f6002c2b8806d011a264425d892500fa208410581810a9a019c00882dd023217341a6899a801703bc036807f00f6002a077c02104b203bc4cf828b00420964077899f0022003400488b101ea01b449280890102051c2ae8169011a2d9c33d899708ce26444b683310666083425e80291796031415e847b10a900a6010825912da249418380f50a9a01b40338011001200340a686f50dee1b7439181f304be05d446c802903321a4442b40ef80420964077811b04ee25b208dc00d0042096433080f500da13ec2e885cd131e266c23c810983ca056a077c001002200340108259001222c418584c901ea153403680670cde1fe437c81d1029609dc4b680c504ce0af442a8fef08f600ec2998aa101dd03d6036802104b2003407a898f021204ac4c581410cf2267c0d5811b011225b42e88f3d0aa21a844cb41ab804209640a08679133e03d44c781ab047a174414c8c7912d906ae0a080210cf20964095898b02123cf40aa831b1419050609580f500da13fc0a085e9024a046a0a0c021001a19f436d8ae6825703d401084ff028220ac01082590256266a0bbc687049209045fb412b8002008412c80f5131e04ac4b685cf0212079c77e8f3d0076314c62f412b81ea0494095414190562c0a095c25d0212008412c80f5131e01b403384ff0022002400688b1098604ac33e899f0616074437c87f904ee1724337833d166e0462095c02104b203d44c78011001a002445884c3021201b403382f7065e0cc41998319062a053449287e70df21fe413b899f0d06263c261815d004213fc2e48b030cde154c4cb8cf101360a3446c82530cb608244a68323050d0426010825901ea263c03684ff00220424133896d04ee0494048811b052e023419e8b0304e22644243831504f624943bd81eb089240ba092c27709fe1b1c18b85e3053209c208dc00d01120c540a04109804203d427f8011067a046207ac47702b60ff4096806d0017003400540ef828e056a059c1eb209502460088009001a049442b407795a20b0c431406d80da0fbc036812d01de0464010806d012229bc03b80f502a609dc4158109055a3c82048c09101de02cc08c40ef80da008427f8011067a2cbc1eb40b381660244036802104b203bc133812b02ee0f5c0ad8455023505de010825900da024405980ef04ce04ac27f8011067a046a095c96d01ea09da092c98f018e22c207ac4ff07ae089c41585e281df008412c80ee81670244046802104b213fc008816908fa107c08c80b301df06ac49281e91c2502ce27f806d011a0044048816915de11f420f811907b215741c2802104b2099c05985e1023625b2059c4ff0022107c03b806d16fa008412c84f5021211bc415845d033a139c19c827d0526170c89283a702ee032c426894d12b2171c453409187de01b203bc1530122386c059802104b201dc0368125043d01de04880768167024403b81fd0a9a01b42b0802114de1cfc04682590022002400688b11322267c4cb84bd061604ac0778125104203d430c80b28257008412c806d13120fb413f412587e609fa077c0210a8202ce32e899c812301b401082590566023413f83f302a603bc4458091043e1cfc892409180420964159806d011a09fc1f983f1132e0fb44c4815301221534077888b104204144f688fe812307f4492821f026501de01089fe80db055c010849f0022003401082590012054c458898b025602cc23d812502b601b44928077012204ce0668e40812311ec579815a80db004400680091162262c01081fd2236157c145831d0a9a265c2ed8cd70122266c107806d1041049609580b308f6008412c8011001a00240a988b10266446c07040b38022054c27f8421024901b646c806d03a6143c0594133804209644c584fb124a15c450680771c8104ae010825900220024006812b02ae215c099849f132104ce0108259131600440068153001222c4099892500ee12240ea896d018a384a0eac02104b2262c008800d02a60024458892500ee13fc21084fb0bc215c45068e4082671224008800d004209640a9800911621cfc099896d018a3b3c0779125111506ae1598021056a3b6a0b3c4091261055e0108a0082670c84155412b82a6049608c8021094209640088009001a046c4c888b1024a04ac2488f1708c238ea095ce45026a3c8a092c1191d9e2b8470d411b8002046401082b3056a3b6c5c88e1c8233008425082591aa626441598bd282132b4413382c314b9034615c81e3034a064c067c98d017e2532046c021093d0136298802b80021a92002c38d02b500061a8808d1f720014275800106a20234015872d04ce3bfa015c351011a00ac15982b51eae401402690d481870e440ad40b58bc62ab42f4402b86aa00ac815902d000a3e3c5c58fca80570d541a9900f06a20e1c21440058212033c1a98f7f01a202d400280c30056095c2728c85003637640ea8b851f8a099c13486ea8187033c1a98f7f048e3a62015c109019e030c05a802b0a9a0d4c4b185550aea254c808839507a9042606783532025034e1f7816881a306ac067c3c3016903360f782ce818702d4015854d01860e1c56d40c380560d4c0f58fc4816b0d4401581eb1f7100ae0f18351011a3ffc0158e3503d23ee2043c0f702ad00ae1a883531fe20d547fc83d316162ecc220802b2006) (ReplayFast.packedGroup 6 0x14e023827709fe04b404d882b0bc60c64138833900420fbc0ad847d05261214537832100a60764068405380fa011c13b84ff025a026c41585e3063209c419c802109ea0fbc0ad847d0526170c32d801100121214581855d052a149453784670b92002c0068a8f003a00c426b810d02ce024409881a500a60d1c07d407d808e09dc27f812d013620ac2f1831904e20ce401084f507de056c23e82930b86196c00484851606157414a852504fa292400580e700fa07b41cd8031085a135c4c688b712aa217c55c82470b8e26ea03ec4f509fe170c470883f11a608ec05f8e6a808f04b427f80471056179a023c12d00160084008800d008e0ddc5248483055a19ec1898326808f20ac02380bd025a01f41bb8a490192052c237839104ce04ec06d40c99dfa3bb407a818707423cca03ec3ef0192056c023817f0012121452483a1072200c479080bd0512011c09682c321fe01f40c3873b0201032602380bd07de04b401080c902b611f4524897501ea0b0c1e68983020e25b40a0849912f5050630f840320b5041e005802109fe13d408580fd0e86109207acefd1dda06146a640c987de09fa023c3ef02b604b406488d70282041c1568f21130602f44bf846b090a292407a885305860584023815900ce01f403f881f1242082c1848147003a0e841c8828921fe05dc4a4823505361cac5b2906912fa42cc19b414784160674361850d12fa154c1f58366820f0fbc010816901ea19ea064c0bd07de04b40108107079a056c0a38f2114921214064883f029611bc1c8819c8297099c1444149800243820a3c2ad0ba2050447a4107817a0fbc09680211056056c24282c31e420ab42e7867b11da03d61988333028d02f61f7812d004213fc4bb80bd13a629bc0b4882b126212142f38e8710c603d41e6833106662b4408388e3028f06641d0819a820f13d40bf817506f2149477b40bd825a198405e882b055902f6096810711c602f427f86610bd20fbc0a3827f00ed051e4e4800b0042004400681150e8624e44ac82e305ce242c4e8816d0c323eda083c0bd09fe04b433085e9020e05041568077090a06ca0a0c299166901de4e484ff0cc217a44bb802100ee263c30f8fef0273099c7a14077939212ec27f86610bd225dc182800b01ce008407e807714aa22e477e8149126207ac527410787de002c0108011001a045449c808b067606640cd83a102b502f627f812d0cc217a44bb83ef1056056c156848508fa218c4dd8107112e02f456b8e8c820f002c08380ff131e01dc53b88b8825704bc89340b38166294a092c4ff0bd20eb403b411b8b5e099447c411984b63202084c0211bf6368c6e784611b6d03460688193125e02fc48f40fb8326156c09c40f58aba19e2077c0210931036e51c84d11a85026e0458c10811b072c592408b80420cc419c82c080f7126489e406d91d223d42a888de8017055c0054029842625aa005c06d0042096400680f5013601ec00589970aba1b1c044400b8042096400584ff01b603d4036807b0302056c3e1898d08ce25b449283010b92019c0088009001a13ec2b9820d0ada02344c8841f0232099c0ba88d90116208403e8229116212f40a680290dea0a6414d9101133629ac4a6408b81ea01b403d800b013619dc006808b1a1d01ee00580f5013619dc010825901b625b42a6806d00ce13fc008855f03ea265c34480ef1d0e0a640b282cb01f6046c03d882102c6042409288d905021a9c131808d08420462092c19b033214340e241098042096403680f5013603bc2b3898b131e12fc2af899707c6153403383ca81f7008407a809b01de002c27f80db0cee3a1c036800d09060aea077c0f50136159c036800d01de036404140ef8d8e026e010825901ea01b44cf809b124a07dc0aa80db09fe002c2f285e908f203d4036800d09f6042206dc00b0b9203d42a6806d004209640088009001a03ec192832b01de266c09285e107ce267c458809b0992249433781f70fea44041388431052e0a4c46c8857129a036c12584cc81df002c01082590bba03bc4cf412581f6002c07a802104b213fc2f585e3024a29bc2ae8925041a265a092c00b01ea13fc2f585e30cee03ec036802104b20034092827101120a542af88d9042e265a08dc0f500da008412c855f00f6265c10c882081f7008412c811b133e1b1c01082590016046c4cf80f50cee09c4008800d0042096400488b10016046c4cf85dd13361a1c2f0898f0b9203d42a6806d00ce09f414b8293052a215c048894d11b203ec18389250ace157c4c5899707c60b4a07dc4c302ba053437a87e70dba1cdc12180fa8237002c2e480f50a9a01b40108259002200240068683013624940fb80ef13360f9c458815d09920c2c33787f50fde4404138827d052e0a4c39b8857129a091426640ef84ba002c2ef802109fe004419e80f5004209644c7809b0cc212744c88d5302fa1c3484980ef02b60fec16b40ef8016008412c847f0bfa263420186b50465026e33080f509f6078c2b8882b001613fc09685e28017008412c80ef00160f9c4b6400b8042096407783cd133e03d427d800b0ae201b404689910976249403e88210416058c0c0815b08ce0c242b586830a9a046c134825f02ea19bc46c87f50ff6026c11591011642266c2fb85f50a1a09140cd829b1299046e010825901de)))) (q (q (q (ReplayFast.packedGroup 6 0x224008801f0052011c0108009001a002c0fe80a501060c6c06087b10676017c32e81191b6e373c6fd8c691be9002e02280890052137c023800d00a60214024800b00d603841a0804e801702f449b80d71032011c495801100520f7c00580e700421d7c04a8b3d114a089449284c714a10126023800d010a02f4008800900910116022801e8093017c47b871902110046014808907ea012c00f80bd0052011c27d80111252015405780a5009101560218ced03b6011c0058021001a067c1de89ad00aa020c07e80ff1312269c30e86fc80ab33b405e8929008e1cec03482068097010c0ed83af00220034023801f003a002c07380210096067c1de85af1232241440b891100aa019c041841301fa03fc36088ff121a1de40584055817a23dc0238e3f0e760162025c4fb075e0044023801f017a00a405780a50b5e23dc024c1fd0e2207e2008c043003e00a40058021002200340ed81190cba0ef4173832f033e04340528158803f00a41fd804b0a9a00a4023800b0042002400684fb0ada15a4145801f033a1c9c218821d0192019c0cc83390532022c14d83f507fa04ac01483fd07ea14342e483df0042075c32e811904060154024811b012221644d48823135608441b3405582be051200fc02907fa00a426f80df0096007c02384fb0ada00a439d83f5011d007e02a8047001a020c014804b027e008427d856d0ad20a2c18e800909ea01b41fa801f013a149414c81650e82076c32c80cf0165007e02384fb009615a42b6831d00160084004800d03da01bc133808d056a007c07e82c101420b8c02e819f0232373a046c021011901be014802115fe026c037801f056a02367f1818f1ee9007e410801f10a901be05e8021030a062c1fb8faa80db015401483f505ea00a4025813f0042011c27d856d0ad20a2c18e800909ea003404e8525053205943a081db0cb204646a48d951ade35840e4826701190156014804b027e019c2a6805507ea013c2ff4055902623a401483f511b6041402780b2809700a4023800b00420024006804b0192022402a83fd07ea01bc0fe86db0106053c06087b10676449c32e81191b0e02cc2d78df5039201b2037c00d008e00a4025808900aa0ff410780c9019602f426f8021119e021458f806f0ebe025433c81030f0608940928d2280ab0224025850d005204f41fe80bd126e011c00580e7004200340498819010a056433e88a5044a1d7c1008944809f00240068054809700a41fd819d017a00a4023800b00220024006805300960b841da881311d207f40338083029e1ec4465810507ea236a025c19d017a011c01080110012003402583b50db601b2025c053033a00a4023820507ea011c04a81fd0182012c0274095808e003404a875e809f011c05e800b00420024893804f01821b6c19d80bb0cba033e08c82c8817b02f4014800d03c6011c1fe808481970e2c01440c98052137c07187bb0542083a05fc69902f502f60f1804709f602242b68029017a011c0f183ad0ebe03cc05f8182817b0ff402381e3017902fe000878d1c6102f6112813280df00846958d711b3611846a5406b8002070c0fe804700420044004800d017a0674170881311be0ed4037806b1c62395c2f782b5034e1a7205ec00d00520fd4004812f161d024e01483310666024c0cc40b39082205c00f88ca811f011c00580210022002400684fb0ad215b439f831d05820ac40869127026102261fd802880a70ff40144045873e00a2016c26904ce3c82014c27f0c1202f4014802d04ba0c5c04d827704e20ce414a8293164e056c022847d00a5011623384f509fe16fc2e4808908fa0112044c0211d163b1c74082b51336215446c81850ab5011606580cf026201140048a92808b0224022802115be0ad46ce408980420ad47da4077875a178a022c02101dd00b601480bd0016008427f84f5005a122407f815b008a16fc03b85e70f86115c220805301963b1c274913f1d6501de0228029005a056c00580ff156602f401083cd00ee0b1c06580da80ef13d427f85bf055a11f41304045805a056c05e802104ae03ac21a8498805b02f427f84f5005a095c5fc85bc805b00a405e84ff008e002c010801102b601141e680d1005a0e0421082ad01fa01dc790847d029643fc05980da808b13fc23b85e6805b13d427f85bf004200441e680d108420ab40898260805302f4023800b004213fc00884f5001a13ec064810f022e295404582e505d60b042df8313061a17942b88029008e13ec2b8800d011202fc016804504d203a404781ef150903be15a8fec819f033c42a40db89fe179427a85bd04ae008406d8ad712fe26044b689831292167430d8ec681b713d427f85bd00423a2c74782b50d59034627f801108ea0aba05ec021017a02840058011001a03241de8114819310fc077407780ee274a050c0211429011605f826b030500b6023800d0112252401680a1008902fe4a2893d0b9a2482059c247129100a6023904b1e4200a405987a4817b0084197865c808b0114702409191fa08c447f4049903a23e4024894e80a708ec029895480fb103c08b4053847628c42ce89c2808f008427f812d07de011c13b809b0b9220ac0ad85e31606121423e8a6f063215741388c0904fa0a54149805311b223b447088e9107e233c469820d02c20bec1668bcd14d5) (ReplayFast.packedGroup 6 0x8e003800301ee004c0328023008e0e1c013809d07ca413c7908a5f1d5902761ce81b6811f4124825811100dd011e80082491ffa07340524023800e000c0118387004e0dbc0e9868b13f9009e0278f08804709a4032900104920dcc02540078166000c00980d1008e001c011839d004e02dc00f813301c5009e00980d1205e009c6c181eb03ce2dea011c0b3000609a4011811b003e2dec05b8add030a360a011c39d000f011c0598003011e001c04e801f016e008a003c0030166011c0478007023e027400f8b7b016e091c8198f1701c2099c6ef8abd013e06940cf409d80260344071809d0a4e1c02047c11b003e2dec05b824701d23fe2023c0b30006023c1c3900f016e011a047c0b30006004c06881c9016e007c09f808f0d760714071413fa02a2ef478440e3a0962ef479040b38166000c09f81e501c502ce001839d00ca004c0688fff0a623ff405980af213a41a454f910f04ce398209fc065002603440e8813f070e064a09fcfff027e35d20e8c39d00ca07420e4c1c91ff1079e1238a1a836f06dc071818515ba099c09f8f1c836f34d409f8ea8832735f409f901481d3040c0c940e3809e3512001c11f00060104074801901c6079469a81550136346a071c003023e038c09e809b070e3762071c041003234d40db82470036038c68d41e583ce079209ec0350279008e7fc81e91b063a8c6748ce5048e0ca4011902c83d3360c08f81851d46403c1238ac506b20ca437f903320d244a481783d307ca145c26941e7830a00040da81af148506de3e48014835b013c78b41a582fe00c414e8a6881d303a40278efe81d3058412380e8833f0b6c23e827281d3040c331808901d206b45724161809e3982081c3e9036d03860cf803502aa07843ed40038006007c08180e10a0e029c01d81e681c3000c1c38047803e3a645529012804f360c817803b02c1000e0018103034a007c08f803b06b6022402380db1aea009c276404780760224397871d0e0a0d6c6ea81cb0caa3ffc06880e08007040c0d2801f0076000a011c1850046091c56e83610c2e011c13383b1095610ac52b40038b2e000a070c0e1031e37920f3c6bb0d7d0796013802a8207007c081803b01121c7435c902c834b079400f81e706b200ec07080890e3a2c6c35c81a483cf35f40c2803b0566101c80941e5803e00ec044871d0d720e4c80941a996161bac78b4103803e00ec15981031c061cbc4fd8236804f009c0d48a40831f00ec0c74119823237520f0c52d1d4d076e1348d1300a61fc4064411f823e075e0278e1283ab091c5d3411f83d200e4044871d023e044c78d401986ae00620e9c36f21590446293811083a30e4c7f841c980ca32ac807400380060d8a0e2c26903870acc04a408d848e02320dcc5350ce208542d341b3a0de2c6a0d5cf1d14fe40e2095c2470255069e78c83491e3d069682080d12085067e0aa8ea280f30f1403c419b8a5a02f2052c52d014906662bc8eec832b3ddc54d8ede832709a4095418f856632ec0e5823902ea06e20a4c1eb0a620522077c1cb01dd05662968158827f14c40f5813e830700ec0154023945a008c3a8418184d2051200cc019002905ee135809482f33b6476881371dad05de15a812482d309ac0954167883a16c42454163a0d241f4338853502f605e412e81e3091a2be42b8416183d629020afc2e90e0e02f20aec08b08b616541c2838101a602d2099c5930bf610dc0df87dd04e6094409982930bc90566059909d0329000600081a6801300241cb415780022cea0aac00103c1053600085f280e7000403940278002009a0a5c00106bd051e000836c828b000438541418002113209fc00117b104f600083da827700043d6413780022caa099c009026d04c600090c8825f0024624412d80022f5a095c00117850496000907a80c30024030411b80021a7a08cc00916ed03e600080f8822700045db4111801243ca087c0011721043600087e2821300045ae410780022ec2082c00117a9040e0008aaa8203000453240fb80022e7a07ac00105b103ce000854a81df00041ae40eb80021c52074c0012111038e0008b0081c3000433440df8002341206dc00919a9035e0008cea81a3002426c40cf80120eda065c00916b1032600086968183000485d40bd80021b2a05dc0010f2502ce00086948163000483c40af80021e3a001c001000502960008a2a814300241d4409d80122c6204dc0090e3d00560048014812b000484a4093800242c2048c0090a05023e004850506b643cc2fd859308b60a342f386730c4e31b4138408d8002298a045c1110089022600086a280df000484d406d84d20122035c18700a501a60c2805280b3000415a80390c9901560008aba80a70004378404f80021e32025c001170d01260008bec808f0dec3a98a94808b13941c289e3070100a60008ac6804318c42f1401f9e9a00043c68ece80231654548400d878a11b2005c671091611fc05a400980520fd400f8029008e0084004800d0112002c0228011073e012421d804f00be046432e83390336283c5874049808a0044023808909f6002c2b68569063a0084004800d0e7e0ac432e805f02310116023808909f6002c2b68569063a007c11780288023011c04484fb001615b4008821b009d00460068011017a0084004805f1b6e1bec89a8dce8017)) (q (ReplayFast.packedGroup 6 0x114023904b00da041c00f4047808a07ac023804d010e3b64159803b0261011e0018046809b15e400f4047803e2ef40cc4045807e011c05b80cb1de601141e7804c80e743ec1c18b6e808f3f44051804c807f00fc0238ef91e7a3cbc734849b1dd101b676a82b318a2024a023c03f1e4201b4023406fa1aa248c87d40479de600fe01f8045809e3f4201fc06f008a013c7ea80070082022405b90d5092e11041358531021a025405d873105521f1408a842f007d01160378047008a3fac7a88fc3068a1cc43c88e8c808b0414022406f80de01cc0448fd518d2414a044c105002309ac0084073a1aa43ec0398441084602247ea826703d60a7c17c40898a62041443d8fb8810f2ef46348f64808b028c0228b891e9501be0378fd5177a007a037c53100dd0116298804480e7164405b800480df09ac0e1801e809300d46da400595121154002403f84d6432c01f85d8808b0acc0bd401180523f5a005cf1f01e63982003c011070e001c71080111c7a04647158045030e390c0448e12800f01bc008800b00220e1c0378007009210147cd4049800e01bc7c88ca30022185407c808b1f2e01cc2a690ed009101ce0828f9480df001c008806f008a021c1c98d89005a01ca043c045207a022c7908ae9209d01be0088387000e004404581a7011609bc0998059800640fc5749050801701147cc40079ed2001c0058011008a414c0458059209d002e00883871f9a3f54005808b07123f3c7e98d6b0fa2057a003c01100de02dc00f8037000e021c06480ad1de5021e754808d1e39001e03780b7000d01be04380110116033c7eb8fd3056a14cc037408780220e1c2a680870b92004406880e10a5e049a070c0f50196072c6f440d18022125c87d8b3f08460342043c01f010e001c7eb8011019f0e1c2cb8a890116032422086bb209240e409d8f1c800f153400f8037000d022613785ef00a5021e01b853300550046008811a80f3099c0144011802203e408f4011810e0044136808900f23e640958f9a811309b406784610111033e087826d01c23f5a03ccf7921f6108c5cb4011821e0042039c1850dce3ab2008c087016e01e40398011011304ac7ea4073816e004404480cf1bd22f1c03940899faa43542208497016e0222070c0390239022613585350b2e0d6400a8033011204b43e382a90285021e00f80e11ed2021c0848f9a810f01e4070801f014e021c1ee844106fa3e62070c01f01de0424001803701121c3c3978a7f0a7a40fc82880e1015a414a077c01f006e03dc15b80890e5e03ba07bc07901f603dc053900502de411a07dc0790022044401b80890e5e03ec5ef8441010e2a24053859120a104ce2998144824f00e40934109806e0adc084412b856a00e409640ef824608da03cc07901de384c08fc11f1e45049e7e880cd02ed03be03c80ef1c5639146348e4081df01e40774123848e3a12077c0ef023f14cc02a40ef809e3f5a056c0890e5e05a48658247056e3aba03cc0ad016e007c07c811901de116c03c40ef823203bc07c411d80063f540468e84823338ac0018e2081f33b840018ef281df0dd405b801f01de01e61c080791ffe05bc82040ad815a095400f8119023603e408e40d1823e3f547e88fcd1fa614c406840ad8d76046c0568f9903023da2056c11b023e3f440568fce8237075c71540f989120acc07c41199dc2047c77940ef888203bc3758cdd1de503be07d80ef022309ac7ea40ef80063e547cc8ee103e20ffa060c24b1ee102d673982491d1501162ca845b06b20e1c022801101ee0e1468083810122030405a40eb84d200a2005c0a701ee165c1ac845b02ce002a071c5370121038622d828d0b2a116c1ac83dd01220e0468080c081a309240ab40c9814e0e0c07b8b6f037903062b183d8801716541f2800b01ee1072005c593001502ce1f98bfa815b00e407540a58c420302046c26b02550126134804b012a04dc0a38053048a08fc17f84c103122ee2023c2670091009e0018ee100063e3c73c80651ef2099c0138f7f19c60eca013c267000639e4011c449145e1d5c83e86d50245000e0118003004e40ac1ad811f1d4a011c05b8f1904ce2b740c281550165011e12380270006007c05680891561009e0b0804f023e000c011818709362b1437f802720d23c840d5816303523c22013c7070219008e0118027009e061c07b80131cc2049c0a085311e420f9478e402780063c641338ea5048e08d4394909d153e40da011c023004e061c0748089128e451401540278046011c001802703ca3612013c3570006047c00e8019016600cc0208089003e1c1438e872f031d008e023811f0136011c0138023030e0564070813d1b0d008e1ab811f0032036c019814b0045009e0238003023e404404d80271bc1011e02780a5023e03440c380e901c63754046804703b60524064900302c63ffa046c0171aea023474840e381c603a60c38001035e06d451140e38e963982070c1591bc503460018ffb03aa3a92052c0a50006055475240b39bc2036c6c240a5806a03ba04ec017013e29a2047c03b003d011e08c8ff0804f04f41c48d848047061c6d581e10299001e35d802a8007008c00180270006004c07b8023008e0274003808e813b029c1f29032811f0acc07b8013011e14c45de806f1e3d011e01180030236009e00f80b70359) (ReplayFast.packedGroup 6 0xde1ad84fd06b200bc06080750bcd00be15182a500b100b6027802d06b609dc0178ee3000603ac796402f80420d6c1ac8465007a3b7c13489790096091c55a402d9e420d6c13b835908ca099c0178978802300841ad8359006e119413b8011005a3c84020901f04ce028a020c359203211241338978805b0d6c01b827706b21194027802d1e1200f6223826912f100b6010801106b600dc1ac8f0b05fa028a008c35b006e004413b835908ca00b44bc8359005e00f402084471e1101061ad8e15080a3cb201ec35b06b2113c225900e805f0d6c790903306b20b12008c021006e02d4001803d003e004419a81e3011e0acc39685a90111004601e801f000602d41ab8359005e00440ca402f813e0d6c27e800f09f207dc33a802f010100f605a809f00060d64007803d029e02040fb8046807b02d4001803d013e0244020821b03b206441fa809281230fbc05a809101270d5c1dd8190812302d4001803d014e059201ec35706b2005c2a4809302520274023809102ca30741e883ba806f0d6c1ab84fd06b2003c06480370176015404f8c970102053c1388057019619c401e40cb8026003c00b80e5019502ee01b80c906b6004c27e8359001e005c00180bb013e325c040814f04e2039402b80cb819e19f41e8835702ca027411183bb0a9102ee001803706b6004c00780bb04e20c3418b82d48177000c01b835b002613f41ac800f08e602ec072807c81770d6c27e835908e6000c01b8013001e0b541898056806f032403d80b5006d01ee1ad84fd06b2003c04f8335010202ec3638056806f0d6c250801f006e0964037c2b301962652028c35b002601ec028403786ae00dc03740cb80420d6c1ab86631c010326064805183fa005c02881f901520874534405186b613f41ac83150cee025402885e88193078c1ad80130192032c03dc0d101aa02940a7807a814b02940fd40d5861e093c16040d186b6004c007801703ea07dc24c8165019f04a43d1809281970d6c27e83590006032c008867103ee09c402b40cb86b23dfa064c02106ae0d6400f808f0566070438b871d0192000c0ca800320d20d6c27e835902fa004412e867100ad032600f835b06ae128412c899518723802061c95f11ce05b448740c1852e0a5402c40bf853a0a6c02c40bb801e0c5418b8080817300843314035806a00aa05ac00300a900ae010802a81633f2c0018f8e8043008445f408588ca346414489bc801300244ab404180820212012c2b5004902be7c18003204500f601e8c97015b0fbc1ea403d814a027c01e81fb065e0c6c0ec8083135e1522053c223013902961a0821d0139028e057907d20d205f40f18664814300fc01a80e91bc1025618a87b6812700f45454091807a027c0fb8081029e280a046c267017d00ee01c803a811706e41eb408984ce3bb2005c18b06f6002c28a844109ee189202ac0551c41011621b8044810f00e4092403b80763822039c533056a0292037ce13153638d2011c53300450156876805480db01947bc4061989a066a02cc09f002e00c2026c0291d69011e0088f7e808b1f740df865c802301140088f951dc2011c5de8f68808f02dc00f40459f2a00440228ee1009a165c023801f011e037c1b14047a1aa1104023837a809b3e6c6348f68808b01147bc4011808a3de47c78ee1002222ba023c75901ad01167ca804508023da4770826718d22ef48878f9b003e2cb43868497212639e459f8bab1f2d01167c78f9316e23b8201fc0351b89008e62c80bc801b099c011400b801a28b2003c389007e3de4003801f0016011400280b906b201846e28e79084e03c47c9403f800e007c0058045000a0d6401f80b900c2011c1c98ea502aa3782023c187009e0d94730403f807e002a022c00506b23fe47c780b90006018481a8c7d1bbe0ad40e78187072640aa01fc03f07263fea01fce910e123bfa005c03f000e007c00283591f723da405c80611b9a072c742800b084e05ca01fc0051f9500960138f9a800f0e240038182804343b40018bc6800f43b400383730a5a1d347534011884e39e2003c005002200147e580071f1e00140019035056e024c0028375020e04040d48e3a802314b48164007800a40bc2988005205e3f2c0d980b0800b001c002845b0b2a2c2c010800508b634041c7800508b63404061801080430d641ee80e2802316541ac83dd0122116c0ae8c0708fa120c01084188017048c7b44005804a0012004c0b5048e0302002c009000a002c008800708020dd40d4826900523c8a008c04f0017001477980111fa9001600480c9000a01bc0058007161611040278045017600fc8498ed91e821e4473640458a5a3c6a01fc26901260acc0bc400b81923bcc037800701923f540518535161611041e9800b1f7a03547a7400b9fa6007c22282b30e56432a002c009000e14d4585845507a609dc0ad83fb0ada078c002801f001600ec00181131dda29ec2d44005814e43ec14180048017002400383d30a6a2c2c22a815b07f615a43308441003e0acc7798a791fa9001629a90fb092e029c2cb80b7000e010458583d306b202842dd800501b229c4320819d010a0a9c0fa81a2801300fc0038045008e0024039808b175e002c0278f3b1e5e352c0af8ee8801707ac02680af00163ccc6a69069067d002e134800a809b31a402c8f9a808f))) (q (q (ReplayFast.packedGroup 6 0xbc6994021803a0084009c037016e004a01bc0370022007413380b1009900de00e801104ce006c00e8011016201e47d1403184ce006a016c247003a099c016401d9e363bcc77080031e462a8c730401b848e00b2005c00b03fe0072005c01d086e14241428489190a006c005859102420e5401880a100e500c61e78072803b0b440058615192202dc24f400b802200140058003025e011a005c00500163e34750801d015e0e746c08045034240a200ec0051f1a1c2478a400b9f36002c7918d8b073a40fc3848eae80173e6c0058045007a3aba005c185003a16442848437006201041238add04ba099c79a8037176a1d6c3cf8a2d0886286c37f855520d2002c79f40419d7a39bc13387af17461042018c03d1d923af41348030807b06140d0813915b900de01b8d3f1ad21c246a74037a1ae1c1c64582671cde2ed4777402180421a32018c02100d500be010806880030084000402d8042012a00fc0210375005e010818c802b008405e4013811e00aa008cfcf1ed2018474240098012036a007c017002a002627e84f900fa00bc02d803700ce00242b88569044207e41818094801301f402d86710cee00dc033801106b6004c007800906720b041d682d506b6007c250802c8013016c03e8677006202a40b2801701560d5c1ac800f0012095c02b81dd037e27d401e400980b601f433b80310152059400b8009015613e401780430ada19c401b806700aa00441ad8357001e0104049806305e2444c1d0820300a634640918956808304a46818076801300c405480ab00fa13e401780430ada016c338867700220d6c1ab800f002e00240cb851f02ca12641dd805700a204a46818d53008201c2028c35b002613f4279800f00c62fbc028405799f22d5a004c07d09f200bc021856d00b619dc00884fd16ca0a5415180090bcd00c603e84f9005e010c2b6805b06ae13f41ac801707f6015c02c8031074627d45b28477052a179a028c1df00a1015e03e84f9005e010c2b68485038d014608a8084808701f402d8677006e019c007801703f2086c02180a900be12140b54037802238ac03e802f192e07dc007809f0106016c1ad84fd06b200dc13880570ce20144363405b80220d6c1ac8ef308ca09dc144897900b609ac7e4405b80421a3453940598a4200c2021c017063a07e40548844805f0164017801f00fe01f40088359008601ec577805d06fe016a02ec35909f209c418c805c80b70d6c27e848d0bd212846a9867700dd010e017801f00fe01f42a6801106b60d64021801d08ca09dc144893300b6019c04f807480b70d641ad828908ca3bcc715813502a622ea02cc02f003e01fc03e801106b60d641988339057e3bcc19a8e2b02a204d402d846500b1016e1ad835900b6022c250405b86b60d0c037402f86b2024402d807f00fa1534008835b09fa0d640078043003a2f6c0338081029e00bc138807500ae19c4065407586b60d642328289105225e4105809706021c84360402f86b60d5c017847d087101762b583f107ad016e5ed801300b6003c02e8115025201f408b80870022005c1e8814f02b611f4076805f005e05941118a68805f02fc017803700e90176043807f00fa0d5c007801717b60f4404080ff07760172043c3590121016e01080110552016c04f80871c55016e03f801700fa016c1ac800f09f2020457780890252026402f809d01a615aa04ec00f1326076204cc357135d016e0738359001e13e402180b30622042c07e881b00b6017449a888505c60fb425482c107ae019c049856b127618ac1b482df1285024e1ab828e81130d64007805d01020e9203fc01701120d64007831b016601fc1588a3707ad02261ac8089012302ac04f83d681132f6c03e85670022003c1e881f503ee02640498165017e11f427e802f0182179403a40859aa601c203ec07d06b202b203ec01106b2022471581fd00fa02144964089801e027c64b808306360292042c0cd1fa101f67e283c71fa101de1ad84a11aa6030a016cd5300dd0026016835b06ae346412b843d001101d61ad835709fa0d6427985c3010901c61ad83571a3210f44df406f9c563bcc0a885b680b30a2445d405386b60d5c21c404186b60d5c007820305b60bcc3da403d89fa13cc2e182ed0b7900ee0108052805b0d041ad8357140e09e2008c01700220cc419c802d006e02d401e8041164e039405a8013001e01f4160801f007601ba020c021008201541a0833109fa179c1bf80dd0f8609d413c817f017a1c1c3d48170807b008400b8011005a010427e803d0bce0dfc06e827502fe099c029403d8042005c008802d008200dc02a84fd09e609741498297164e00f41d0847d08ee170c02c806b13ed00f60088017052e0a5401880ab02420d5c0088297002e0a5401880ab06b20e8c0168037164e0a4c12e803d00b201541ad835705b61ccc03884490c0100f600b8011005a010401b805509fa00f412e8293052e0a5401880ab0112048403b8074811300841ad835709fa0d6427983a108fa170c3aa8c0300d62a1c4ab4075802e00dc01e8297052a00c4055829306b60d5c1ac83a302420b6c3aa805992b622a40638850807b01041ad84fd06b211cc01e404186ae0d6415182a50c0a180c377403d86820cc41ad84fd06b2179c22f847b08ea09d413c829b0eaa252c45480c510a1) (ReplayFast.packedGroup 3 0x383a004c009002a01242a7400f817200e408182471bfd001e003800e8027001c00c4009800e0022006c09b000f004400d801d001a1c2401080070026100401380791f19003600d8021001a001c0168f82800f006c0178031004a001c0068d84805f00940068f90804b001c00d801d0e1200940c58d5a804b0074009808d00361c2420080248037006c00e82670075006e010800d151e006c0c380071d39006e01080071ced0036008800d0036004c0328e908037003400e8267003600ba018c247157e0072017c06d00250036006801d006200ba006c38700260074017800d1efd00be1c380211cee0e7400e838704ce)) (q (ReplayFast.packedGroup 2 0xa4354800d82da003a001c011000600160028055001a00fc0154005802e00147c740179ef2005c73c400f82ea007a004c0150172435c1f481b11dcd0016008804f001200146a2801103ca3b82002c0051e11002e000802a801300147848009001603e43d480231e450026008800900aa02d40078f070202) (q (ReplayFast.packedGroup 1 0xd400a86a90e6200ac00180090206003411c40038066004c6ea40018056003c00280110006000402781851a9d003e002801100560ad400a80010046) (ReplayFast.packedGroup 0 0x8003005600cc0034003800a004400580050022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30558 : (runProg 6 (evenMask 217) (s30558,get4 s30558 0) p30558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6693 := (m.poolC false [54, 58] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h25 h37 h50 h51 h57 h67 h74 h75 h82 h83 h85 h89 h100 h101 h110 h111 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s30558 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3927,(R (R Z7745 u37 37) u101 101),(R u1 Z14 1)⟩,⟨(R Z1199 u83 83),Z4754,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2083,(R Z5978 u83 83),Z2083,Z2083⟩,⟨Z3086,(R (R Z7040 u74 74) u83 83),Z3086,Z3086⟩⟩,⟨⟨(R Z347 u67 67),Z4131,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1418 32),Z5071,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2281 112),(R Z6278 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3264,(R (R Z7212 u74 74) u82 82),Z3264,Z3264⟩⟩,⟨⟨Z650,Z4327,Z650,Z650⟩,⟨(R u32 Z1577 32),Z5303,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2520 113),(R (R Z6628 u37 37) u101 101),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3491,(R Z7355 u75 75),Z3491,Z3491⟩⟩,⟨⟨Z990,Z4506,Z990,Z990⟩,⟨(R (R Z1817 u67 67) u115 115),Z5563,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2876,Z6855,Z2876,Z2876⟩,⟨Z3759,(R Z7532 u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z4006,Z7784,(R (R (R Z164 u2 2) u3 3) u36 36)⟩,⟨(R u96 Z1236 96),Z4818,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2135,(R (R Z6070 u37 37) u101 101),Z2135,Z2135⟩,⟨(R Z3130 u57 57),(R (R (R Z7087 u37 37) u82 82) u101 101),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z382,Z4190,Z382,Z382⟩,⟨(R u96 Z1456 96),Z5137,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2346 u101 101) u110 110),(R Z6366 u82 82),(R (R Z2346 u101 101) u110 110),(R (R Z2346 u101 101) u110 110)⟩,⟨Z3324,(R Z7264 u74 74),Z3324,Z3324⟩⟩,⟨⟨Z692,Z4374,Z692,Z692⟩,⟨(R u32 Z1627 32),Z5399,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u100 Z2673 100),Z6729,(R u100 Z2673 100),(R u100 Z2673 100)⟩,⟨Z3536,(R (R (R Z7375 u37 37) u75 75) u101 101),Z3536,Z3536⟩⟩,⟨⟨(R Z1040 u83 83),Z4590,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u100 Z1864 100),Z5692,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2965,(R Z6888 u83 83),Z2965,Z2965⟩,⟨Z3810,(R Z7550 u82 82),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4062,(R (R (R Z7808 u37 37) u101 101) u118 118),(R u65 Z231 65)⟩,⟨(R u25 Z1312 25),Z4929,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2189,(R Z6150 u118 118),Z2189,Z2189⟩,⟨Z3156,(R (R Z7148 u37 37) u101 101),Z3156,Z3156⟩⟩,⟨⟨Z478,Z4238,Z478,Z478⟩,⟨(R (R Z1514 u85 85) u89 89),Z5186,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2407 48),(R Z6434 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3392,(R (R Z7284 u74 74) u118 118),Z3392,Z3392⟩⟩,⟨⟨Z741,Z4414,Z741,Z741⟩,⟨(R u96 Z1652 96),Z5436,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2748,(R (R Z6765 u75 75) u82 82),Z2748,Z2748⟩,⟨Z3619,(R Z7395 u75 75),Z3619,Z3619⟩⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z4658,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R (R (R Z1975 u101 101) u110 110) u118 118),Z5751,(R (R (R Z1975 u101 101) u110 110) u118 118),(R (R (R Z1975 u101 101) u110 110) u118 118)⟩,⟨Z2995,(R Z6941 u118 118),Z2995,Z2995⟩,⟨Z3852,(R Z7594 u83 83),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z297,Z4095,Z7838,Z297⟩,⟨Z1368,Z5007,Z1368,Z1368⟩,⟨(R (R Z2238 u75 75) u111 111),(R Z6210 u74 74),(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,⟨Z3211,(R (R (R (R Z7180 u37 37) u74 74) u75 75) u101 101),Z3211,Z3211⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4286,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1546 96),Z5241,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2482 112),Z6594,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3437,(R (R (R (R Z7312 u37 37) u75 75) u82 82) u101 101),Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4454,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u50 50),Z5491,(R (R (R Z1735 u2 2) u36 36) u50 50),(R (R (R Z1735 u2 2) u36 36) u50 50)⟩,⟨Z2823,(R (R Z6801 u82 82) u118 118),Z2823,Z2823⟩,⟨Z3684,(R (R Z7465 u37 37) u101 101),Z3684,Z3684⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z4718,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u48 Z2032 48),Z5864,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3044,(R (R Z7010 u37 37) u101 101),Z3044,Z3044⟩,⟨Z3873,(R Z7621 u83 83),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3974,Z7751,(R u65 Z22 65)⟩,⟨(R u32 Z1206 32),Z4767,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6006,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3094,(R Z7053 u75 75),Z3094,Z3094⟩⟩,⟨⟨(R Z352 u67 67),Z4142,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1425 32),Z5089,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2295,(R Z6287 u75 75),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7221 u74 74) u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z659,Z4343,Z659,Z659⟩,⟨(R u32 Z1581 32),Z5309,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2556 113),(R Z6656 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3498,(R (R (R Z7362 u37 37) u75 75) u101 101),Z3498,Z3498⟩⟩,⟨⟨Z996,Z4518,Z996,Z996⟩,⟨(R u100 Z1848 100),Z5586,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2891,(R (R Z6861 u37 37) u101 101),Z2891,Z2891⟩,⟨Z3763,(R Z7536 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z184,Z4028,Z7796,Z184⟩,⟨(R u96 Z1244 96),Z4854,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2146,(R Z6102 u74 74),Z2146,Z2146⟩,⟨Z3134,(R Z7093 u82 82),Z3134,Z3134⟩⟩,⟨⟨Z391,Z4204,Z391,Z391⟩,⟨Z1466,Z5142,Z1466,Z1466⟩,⟨(R u48 Z2352 48),(R Z6378 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3328,(R (R (R Z7268 u37 37) u74 74) u101 101),Z3328,Z3328⟩⟩,⟨⟨Z705,Z4386,Z705,Z705⟩,⟨(R u32 Z1633 32),Z5413,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u49 Z2682 49),Z6742,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3553,(R Z7380 u75 75),Z3553,Z3553⟩⟩,⟨⟨(R u21 Z1046 21),Z4606,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u100 Z1868 100),Z5706,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2979,(R (R Z6903 u74 74) u82 82),Z2979,Z2979⟩,⟨Z3826,(R Z7555 u82 82),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z263,Z4067,(R (R Z7812 u37 37) u101 101),Z263⟩,⟨(R u25 Z1316 25),Z4940,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2204,Z6156,Z2204,Z2204⟩,⟨Z3165,Z7159,Z3165,Z3165⟩⟩,⟨⟨Z522,Z4250,Z522,Z522⟩,⟨(R (R Z1518 u85 85) u89 89),Z5197,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2411 48),(R (R Z6538 u37 37) u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3397,(R Z7292 u74 74),Z3397,Z3397⟩⟩,⟨⟨Z747,Z4422,Z747,Z747⟩,⟨(R u96 Z1656 96),Z5440,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2756 u50 50),(R (R Z6774 u75 75) u118 118),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3635,(R (R Z7406 u82 82) u118 118),Z3635,Z3635⟩⟩,⟨⟨(R u21 Z1100 21),Z4674,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1998 u37 37),Z5800,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2999,(R Z6955 u82 82),Z2999,Z2999⟩,⟨Z3857,(R Z7603 u83 83),Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z302,Z4106,Z302,Z302⟩,⟨(R u25 Z1375 25),Z5057,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u48 Z2243 48),(R Z6218 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3232,(R (R Z7184 u74 74) u75 75),Z3232,Z3232⟩⟩,⟨⟨Z621,Z4298,Z621,Z621⟩,⟨(R u96 Z1556 96),Z5257,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R (R Z6603 u37 37) u101 101),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3454,(R (R Z7316 u75 75) u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4462,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u100 Z1750 100),Z5505,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2834 u115 115),(R Z6805 u82 82),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3704,(R (R (R (R Z7493 u37 37) u82 82) u83 83) u101 101),Z3704,Z3704⟩⟩,⟨⟨(R u21 Z1160 21),Z4726,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2045 48),Z5868,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3051 u115 115),(R (R Z7015 u37 37) u101 101),(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z3877,(R Z7628 u83 83),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3982,(R (R Z7770 u37 37) u101 101),(R u65 Z31 65)⟩,⟨(R u32 Z1215 32),Z4775,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2119,Z6030,Z2119,Z2119⟩,⟨Z3103,(R Z7059 u75 75),Z3103,Z3103⟩⟩,⟨⟨Z365,Z4154,Z365,Z365⟩,⟨(R u32 Z1432 32),Z5101,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2314,(R Z6298 u83 83),Z2314,Z2314⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7249 u37 37) u74 74) u101 101),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z667,Z4354,Z667,Z667⟩,⟨(R u96 Z1601 96),Z5340,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R (R Z2649 u36 36) u50 50) u51 51),(R Z6680 u118 118),(R (R (R Z2649 u36 36) u50 50) u51 51),(R (R (R Z2649 u36 36) u50 50) u51 51)⟩,⟨Z3506,(R Z7367 u75 75),Z3506,Z3506⟩⟩,⟨⟨Z1008,Z4534,Z1008,Z1008⟩,⟨(R u100 Z1853 100),Z5648,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2927 113),Z6871,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3769,(R (R (R Z7540 u37 37) u82 82) u101 101),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4039,(R (R Z7800 u37 37) u101 101),(R Z188 u67 67)⟩,⟨(R u25 Z1255 25),Z4906,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2162,Z6112,Z2162,Z2162⟩,⟨Z3145,(R Z7103 u83 83),Z3145,Z3145⟩⟩,⟨⟨Z403,Z4212,Z403,Z403⟩,⟨Z1482,Z5146,Z1482,Z1482⟩,⟨(R u48 Z2362 48),(R Z6386 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3337,(R Z7272 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4398,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1644 96),Z5422,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 (R u21 Z2694 21) 49),(R (R Z6751 u74 74) u83 83),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3561,(R Z7385 u75 75),Z3561,Z3561⟩⟩,⟨⟨(R u21 Z1056 21),Z4618,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1936,Z5738,Z1936,Z1936⟩,⟨Z2986,(R Z6914 u74 74),Z2986,Z2986⟩,⟨Z3830,(R (R Z7560 u82 82) u118 118),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z282,Z4072,(R (R Z7816 u37 37) u101 101),Z282⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4959,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2212,Z6166,Z2212,Z2212⟩,⟨Z3181,(R Z7166 u118 118),Z3181,Z3181⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4260,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),Z5211,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2460 48),(R (R Z6570 u37 37) u101 101),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3418,(R Z7301 u75 75),Z3418,Z3418⟩⟩,⟨⟨(R Z771 u75 75),Z4438,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5456,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2795,Z6783,Z2795,Z2795⟩,⟨Z3642,(R Z7421 u83 83),Z3642,Z3642⟩⟩,⟨⟨(R u21 Z1105 21),Z4686,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2013,Z5833,Z2013,Z2013⟩,⟨Z3018,(R Z6967 u83 83),Z3018,Z3018⟩,⟨Z3861,(R (R (R Z7608 u37 37) u83 83) u101 101),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z314,Z4114,Z314,Z314⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z5061,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨(R u48 Z2255 48),(R Z6228 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3248,(R (R (R Z7194 u37 37) u74 74) u101 101),Z3248,Z3248⟩⟩,⟨⟨Z633,Z4306,Z633,Z633⟩,⟨(R u96 Z1560 96),Z5262,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u113 Z2508 113),(R (R (R Z6612 u37 37) u101 101) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,(R (R Z7323 u75 75) u83 83),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4478,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u100 Z1754 100),Z5528,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2839 u115 115),(R Z6814 u83 83),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3710,(R (R Z7498 u82 82) u83 83),Z3710,Z3710⟩⟩,⟨⟨Z1167,Z4734,Z1167,Z1167⟩,⟨(R u112 Z2064 112),Z5872,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3056,Z7023,Z3056,Z3056⟩,⟨Z3881,(R (R Z7733 u37 37) u101 101),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3994,(R (R Z7774 u37 37) u101 101),(R u65 Z65 65)⟩,⟨(R u32 Z1221 32),Z4805,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2130,Z6042,Z2130,Z2130⟩,⟨Z3108,(R Z7066 u75 75),Z3108,Z3108⟩⟩,⟨⟨Z377,Z4174,Z377,Z377⟩,⟨(R u96 Z1446 96),Z5116,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R (R Z2342 u101 101) u110 110) u111 111),Z6328,(R (R (R Z2342 u101 101) u110 110) u111 111),(R (R (R Z2342 u101 101) u110 110) u111 111)⟩,⟨Z3320,(R (R (R Z7257 u37 37) u74 74) u101 101),Z3320,Z3320⟩⟩,⟨⟨Z676,Z4362,Z676,Z676⟩,⟨(R u96 Z1605 96),Z5362,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u100 Z2668 100),Z6698,(R u100 Z2668 100),(R u100 Z2668 100)⟩,⟨Z3521,(R (R (R Z7371 u37 37) u75 75) u101 101),Z3521,Z3521⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4539,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u100 Z1858 100),Z5662,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2946,Z6879,Z2946,Z2946⟩,⟨Z3793,(R (R (R Z7544 u37 37) u82 82) u101 101),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4051,(R (R Z7804 u37 37) u101 101),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z4921,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z6120 u83 83),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3152,(R (R Z7137 u37 37) u101 101),Z3152,Z3152⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z4230,(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R u21 Z1486 21),Z5176,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2403 48),(R (R (R Z6420 u37 37) u83 83) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3357,(R Z7279 u74 74),Z3357,Z3357⟩⟩,⟨⟨Z737,Z4407,Z737,Z737⟩,⟨(R u96 Z1648 96),Z5431,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2736,(R Z6760 u74 74),Z2736,Z2736⟩,⟨Z3615,(R (R Z7390 u75 75) u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4646,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1963,Z5746,Z1963,Z1963⟩,⟨Z2991,(R Z6928 u75 75),Z2991,Z2991⟩,⟨Z3847,(R (R (R Z7589 u37 37) u83 83) u101 101),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z293,Z4086,Z7830,Z293⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4985,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2223,(R (R Z6180 u74 74) u82 82),Z2223,Z2223⟩,⟨(R (R Z3205 u110 110) u118 118),(R (R (R Z7174 u74 74) u75 75) u82 82),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z590,Z4270,Z590,Z590⟩,⟨(R u32 Z1532 32),Z5224,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2466 48),Z6580,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3432,(R Z7305 u75 75),Z3432,Z3432⟩⟩,⟨⟨(R (R Z775 u75 75) u111 111),Z4446,(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5480,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2810 u51 51),(R Z6797 u82 82),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3649,Z7452,Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4702,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R (R Z2027 u101 101) u111 111),Z5852,(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7001 u37 37) u101 101),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3866,(R Z7615 u83 83),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4123,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R (R Z1411 u75 75) u83 83),Z5066,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R u112 Z2274 112),(R Z6270 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3258 u111 111),(R (R (R (R Z7207 u37 37) u74 74) u82 82) u101 101),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z644 u9 9),Z4318,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1573 32),Z5266,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2516 113),(R (R Z6620 u37 37) u101 101),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,(R (R Z7328 u75 75) u83 83),Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4492,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u51 51),Z5540,(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z1788 u3 3) u36 36) u51 51)⟩,⟨Z2864,Z6844,Z2864,Z2864⟩,⟨Z3733,(R (R (R Z7523 u37 37) u82 82) u101 101),Z3733,Z3733⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4743,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2071 112),Z5958,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3078,(R Z7029 u118 118),Z3078,Z3078⟩,⟨Z3885,(R (R Z7741 u37 37) u101 101),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3943,(R (R Z7746 u37 37) u101 101),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4757,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2084,(R (R Z5998 u37 37) u101 101),Z2084,Z2084⟩,⟨Z3087,(R (R (R Z7045 u37 37) u74 74) u101 101),Z3087,Z3087⟩⟩,⟨⟨(R Z348 u67 67),Z4135,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1419 32),Z5072,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 (R u100 Z2285 100) 112),(R Z6282 u75 75),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7217 u74 74) u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z651,Z4334,Z651,Z651⟩,⟨(R u32 Z1578 32),Z5304,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R u113 Z2521 113) u115 115),Z6629,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3493,(R Z7359 u75 75),Z3493,Z3493⟩⟩,⟨⟨Z991,Z4510,Z991,Z991⟩,⟨(R u100 Z1845 100),Z5564,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2887 u118 118),(R (R Z6856 u37 37) u101 101),(R Z2887 u118 118),(R Z2887 u118 118)⟩,⟨Z3760,(R Z7533 u82 82),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u36 36),Z4014,Z7786,(R (R (R Z165 u2 2) u3 3) u36 36)⟩,⟨(R u96 Z1238 96),Z4822,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2136,(R (R Z6072 u37 37) u101 101),Z2136,Z2136⟩,⟨(R Z3131 u57 57),(R Z7089 u82 82),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z383,Z4194,Z383,Z383⟩,⟨(R u96 Z1457 96),Z5139,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z6369 u37 37) u82 82) u101 101),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3325,(R (R (R Z7265 u37 37) u74 74) u101 101),Z3325,Z3325⟩⟩,⟨⟨Z694,Z4375,Z694,Z694⟩,⟨(R u32 Z1628 32),Z5410,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u100 Z2674 100),(R Z6732 u75 75),(R u100 Z2674 100),(R u100 Z2674 100)⟩,⟨Z3540,(R (R (R Z7376 u37 37) u75 75) u101 101),Z3540,Z3540⟩⟩,⟨⟨(R Z1041 u82 82),Z4594,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u100 Z1865 100),Z5697,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6896 u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3813,(R Z7551 u82 82),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z247,Z4063,(R (R (R Z7809 u37 37) u101 101) u118 118),Z247⟩,⟨(R u25 Z1313 25),Z4931,(R u25 Z1313 25),(R u25 Z1313 25)⟩,⟨Z2191,Z6153,Z2191,Z2191⟩,⟨Z3157,(R (R Z7150 u37 37) u101 101),Z3157,Z3157⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4242,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1515 u89 89),Z5189,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2408 48),(R Z6440 u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3393,(R Z7288 u74 74),Z3393,Z3393⟩⟩,⟨⟨Z742,Z4416,Z742,Z742⟩,⟨(R u96 Z1653 96),Z5437,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2749,(R (R Z6766 u75 75) u83 83),Z2749,Z2749⟩,⟨Z3620,(R Z7397 u75 75),Z3620,Z3620⟩⟩,⟨⟨Z1095,Z4662,Z1095,Z1095⟩,⟨(R (R Z1976 u110 110) u118 118),Z5752,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2996,(R Z6950 u82 82),Z2996,Z2996⟩,⟨Z3854,(R Z7595 u83 83),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z298,Z4098,Z298,Z298⟩,⟨(R u25 Z1371 25),Z5030,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R (R Z2240 u75 75) u111 111),(R Z6212 u74 74),(R (R Z2240 u75 75) u111 111),(R (R Z2240 u75 75) u111 111)⟩,⟨Z3222,(R (R Z7181 u74 74) u75 75),Z3222,Z3222⟩⟩,⟨⟨(R Z616 u75 75),Z4290,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1547 96),Z5242,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2483 112),Z6598,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3439,(R (R Z7313 u75 75) u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4455,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u36 36) u50 50),Z5492,(R (R (R Z1736 u2 2) u36 36) u50 50),(R (R (R Z1736 u2 2) u36 36) u50 50)⟩,⟨Z2827,(R Z6802 u82 82),Z2827,Z2827⟩,⟨Z3697,(R (R Z7467 u37 37) u101 101),Z3697,Z3697⟩⟩,⟨⟨Z1148,Z4720,Z1148,Z1148⟩,⟨(R u48 Z2038 48),Z5865,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3046 u115 115),(R (R (R Z7011 u37 37) u101 101) u118 118),(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z3874,(R Z7622 u83 83),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3975,(R Z7754 u118 118),(R u65 Z28 65)⟩,⟨(R u32 Z1209 32),Z4769,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2110,(R Z6012 u118 118),Z2110,Z2110⟩,⟨Z3099,(R (R Z7054 u75 75) u82 82),Z3099,Z3099⟩⟩,⟨⟨Z353,Z4146,Z353,Z353⟩,⟨(R u32 Z1426 32),Z5091,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2305,(R Z6288 u75 75),Z2305,Z2305⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7224 u74 74) u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z660,Z4346,Z660,Z660⟩,⟨(R u32 Z1582 32),Z5312,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2574 u82 82) u118 118),Z6664,(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3500,(R Z7363 u75 75),Z3500,Z3500⟩⟩,⟨⟨Z999,Z4522,Z999,Z999⟩,⟨(R u100 Z1850 100),Z5592,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2892 u118 118),(R (R Z6862 u37 37) u101 101),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3764,(R Z7537 u82 82),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4030,(R (R Z7797 u37 37) u101 101),(R u100 Z185 100)⟩,⟨(R u96 Z1245 96),Z4868,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2151,(R Z6104 u74 74),Z2151,Z2151⟩,⟨Z3135,(R (R (R Z7099 u37 37) u83 83) u101 101),Z3135,Z3135⟩⟩,⟨⟨Z392,Z4206,Z392,Z392⟩,⟨(R u21 Z1474 21),Z5143,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2359 48),(R Z6380 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3331,(R (R (R Z7269 u37 37) u74 74) u101 101),Z3331,Z3331⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4390,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u32 Z1636 32),Z5414,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u49 Z2686 49),Z6744,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3555,(R Z7381 u75 75),Z3555,Z3555⟩⟩,⟨⟨(R u21 Z1050 21),Z4610,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u100 Z1869 100),Z5707,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2983,(R (R (R Z6909 u37 37) u74 74) u101 101),Z2983,Z2983⟩,⟨Z3827,(R Z7556 u82 82),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z267,Z4068,(R (R Z7813 u37 37) u101 101),Z267⟩,⟨(R u25 Z1317 25),Z4946,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨Z2205,Z6158,Z2205,Z2205⟩,⟨Z3167,Z7160,Z3167,Z3167⟩⟩,⟨⟨Z531,Z4254,Z531,Z531⟩,⟨Z1519,Z5202,Z1519,Z1519⟩,⟨(R u48 Z2456 48),(R (R Z6540 u37 37) u101 101),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3399,(R (R Z7294 u75 75) u83 83),Z3399,Z3399⟩⟩,⟨⟨Z748,Z4424,Z748,Z748⟩,⟨(R u96 Z1657 96),Z5441,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2757 u50 50),(R Z6775 u75 75),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3637,(R Z7413 u83 83),Z3637,Z3637⟩⟩,⟨⟨(R u21 Z1101 21),Z4678,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2001 u37 37),Z5812,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z3005,(R Z6956 u82 82),Z3005,Z3005⟩,⟨Z3858,(R (R (R Z7605 u37 37) u83 83) u101 101),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z308,Z4107,Z308,Z308⟩,⟨(R u25 Z1376 25),Z5058,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨(R u48 Z2248 48),(R Z6222 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3234,(R (R Z7185 u74 74) u75 75),Z3234,Z3234⟩⟩,⟨⟨Z622,Z4299,Z622,Z622⟩,⟨(R u96 Z1557 96),Z5259,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u49 Z2500 49),(R (R Z6604 u37 37) u101 101),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3455,(R (R Z7317 u75 75) u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4466,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u100 Z1751 100),Z5506,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2835 u115 115),(R (R (R Z6810 u37 37) u83 83) u101 101),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3706,(R (R Z7495 u82 82) u83 83),Z3706,Z3706⟩⟩,⟨⟨(R u21 Z1161 21),Z4730,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2050 48),Z5869,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3052,(R Z7017 u118 118),Z3052,Z3052⟩,⟨Z3878,(R Z7630 u83 83),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3986,(R (R (R Z7771 u37 37) u101 101) u118 118),(R u65 Z32 65)⟩,⟨(R u32 Z1216 32),Z4779,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2121,Z6032,Z2121,Z2121⟩,⟨Z3104,(R (R (R Z7060 u37 37) u75 75) u101 101),Z3104,Z3104⟩⟩,⟨⟨Z366,Z4159,Z366,Z366⟩,⟨(R u96 Z1440 96),Z5104,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2316 u37 37),Z6314,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3317,(R Z7251 u74 74),Z3317,Z3317⟩⟩,⟨⟨Z668,Z4355,Z668,Z668⟩,⟨(R u96 Z1602 96),Z5345,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),(R Z6684 u118 118),(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,⟨Z3515,(R Z7368 u75 75),Z3515,Z3515⟩⟩,⟨⟨Z1014,Z4535,Z1014,Z1014⟩,⟨(R u100 Z1854 100),Z5649,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2930 113),Z6872,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3771,(R (R (R (R Z7541 u37 37) u82 82) u101 101) u118 118),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z194,Z4042,(R (R Z7801 u37 37) u101 101),Z194⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z4910,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z2164,(R Z6115 u82 82),Z2164,Z2164⟩,⟨Z3146,(R Z7104 u83 83),Z3146,Z3146⟩⟩,⟨⟨Z404,Z4218,Z404,Z404⟩,⟨(R u25 (R u21 Z1483 21) 25),Z5147,(R u25 (R u21 Z1483 21) 25),(R u25 (R u21 Z1483 21) 25)⟩,⟨(R u48 Z2363 48),(R Z6390 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3339,(R Z7275 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z724,Z4400,Z724,Z724⟩,⟨(R u96 Z1645 96),Z5423,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z6755 u74 74),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3564,(R Z7386 u75 75),Z3564,Z3564⟩⟩,⟨⟨(R u21 Z1057 21),Z4626,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1941,Z5743,Z1941,Z1941⟩,⟨Z2988,(R Z6915 u74 74),Z2988,Z2988⟩,⟨Z3831,(R Z7562 u82 82),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z287,Z4074,(R (R Z7817 u37 37) u101 101),Z287⟩,⟨(R (R Z1355 u82 82) u89 89),Z4961,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2214,Z6168,Z2214,Z2214⟩,⟨Z3182,Z7167,Z3182,Z3182⟩⟩,⟨⟨Z567,Z4262,Z567,Z567⟩,⟨(R u32 Z1523 32),Z5213,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2461 48),(R (R Z6571 u37 37) u101 101),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3424,(R (R Z7302 u75 75) u118 118),Z3424,Z3424⟩⟩,⟨⟨(R (R Z772 u75 75) u111 111),Z4439,(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5459,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2796,(R (R Z6785 u37 37) u101 101),Z2796,Z2796⟩,⟨Z3644,(R Z7422 u83 83),Z3644,Z3644⟩⟩,⟨⟨Z1113,Z4690,Z1113,Z1113⟩,⟨Z2022,Z5837,Z2022,Z2022⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6969 u83 83),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3862,(R (R (R Z7609 u37 37) u83 83) u101 101),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z315,Z4115,Z315,Z315⟩,⟨(R (R Z1408 u83 83) u89 89),Z5062,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2261 48),(R (R (R Z6262 u37 37) u75 75) u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3250,(R (R (R Z7202 u74 74) u82 82) u83 83),Z3250,Z3250⟩⟩,⟨⟨Z634,Z4307,Z634,Z634⟩,⟨(R u96 Z1561 96),Z5263,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u113 Z2509 113),(R (R Z6614 u37 37) u101 101),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3462,(R (R (R (R Z7324 u37 37) u75 75) u83 83) u101 101),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4482,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1763,Z5531,Z1763,Z1763⟩,⟨Z2840,(R Z6816 u83 83),Z2840,Z2840⟩,⟨Z3716,(R (R Z7499 u82 82) u83 83),Z3716,Z3716⟩⟩,⟨⟨Z1173,Z4736,Z1173,Z1173⟩,⟨(R u112 Z2065 112),(R (R Z5922 u37 37) u101 101),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3067,Z7025,Z3067,Z3067⟩,⟨Z3882,Z7735,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3996,(R (R Z7775 u37 37) u101 101),(R u65 Z68 65)⟩,⟨(R u96 Z1229 96),Z4812,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2131,(R Z6046 u82 82),Z2131,Z2131⟩,⟨Z3109,(R (R Z7074 u37 37) u101 101),Z3109,Z3109⟩⟩,⟨⟨Z378,Z4178,Z378,Z378⟩,⟨(R u96 Z1450 96),Z5122,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R (R Z2343 u101 101) u110 110) u111 111),Z6334,(R (R (R Z2343 u101 101) u110 110) u111 111),(R (R (R Z2343 u101 101) u110 110) u111 111)⟩,⟨Z3321,(R Z7258 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z678,Z4363,Z678,Z678⟩,⟨(R u96 Z1606 96),Z5368,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u100 Z2670 100),(R (R Z6723 u37 37) u101 101),(R u100 Z2670 100),(R u100 Z2670 100)⟩,⟨Z3522,(R (R (R (R Z7372 u37 37) u75 75) u101 101) u118 118),Z3522,Z3522⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4542,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R u100 Z1859 100),Z5679,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2958,Z6880,Z2958,Z2958⟩,⟨Z3794,(R (R (R Z7545 u37 37) u82 82) u101 101),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4054,(R (R Z7805 u37 37) u101 101),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1307,Z4923,Z1307,Z1307⟩,⟨(R (R Z2185 u74 74) u110 110),(R (R Z6138 u37 37) u101 101),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3153,(R (R Z7145 u37 37) u101 101),Z3153,Z3153⟩⟩,⟨⟨Z471,Z4232,Z471,Z471⟩,⟨Z1502,Z5183,Z1502,Z1502⟩,⟨(R u48 Z2404 48),(R Z6425 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3372,(R Z7280 u74 74),Z3372,Z3372⟩⟩,⟨⟨Z738,Z4408,Z738,Z738⟩,⟨(R u96 Z1649 96),Z5432,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2742,(R Z6761 u74 74),Z2742,Z2742⟩,⟨Z3616,(R Z7392 u75 75),Z3616,Z3616⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z4650,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R (R (R Z1971 u101 101) u110 110) u118 118),Z5748,(R (R (R Z1971 u101 101) u110 110) u118 118),(R (R (R Z1971 u101 101) u110 110) u118 118)⟩,⟨Z2992,(R Z6930 u75 75),Z2992,Z2992⟩,⟨Z3848,(R Z7590 u83 83),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z294,Z4090,Z7832,Z294⟩,⟨(R (R Z1359 u74 74) u82 82),Z4994,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2229,(R (R Z6182 u74 74) u83 83),Z2229,Z2229⟩,⟨(R Z3206 u118 118),(R (R (R Z7175 u74 74) u75 75) u83 83),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z591,Z4278,Z591,Z591⟩,⟨(R u32 Z1533 32),Z5231,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2467 48),(R Z6582 u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3433,(R Z7306 u75 75),Z3433,Z3433⟩⟩,⟨⟨Z777,Z4448,Z777,Z777⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5484,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2815,(R (R (R Z6798 u37 37) u82 82) u101 101),Z2815,Z2815⟩,⟨Z3651,(R (R Z7453 u37 37) u101 101),Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4710,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R Z2028 u111 111),Z5858,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3031,(R Z7004 u118 118),Z3031,Z3031⟩,⟨Z3868,(R Z7616 u83 83),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z334,Z4124,Z334,Z334⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z5067,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨(R u112 Z2275 112),(R Z6272 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3260 u111 111),(R (R Z7208 u74 74) u82 82),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z645,Z4320,Z645,Z645⟩,⟨(R u32 Z1574 32),Z5267,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2517 113),(R (R Z6622 u37 37) u101 101),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3467,(R (R Z7329 u75 75) u83 83),Z3467,Z3467⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4494,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u36 36) u51 51),Z5541,(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z1789 u3 3) u36 36) u51 51)⟩,⟨Z2865,Z6845,Z2865,Z2865⟩,⟨Z3735,(R Z7524 u82 82),Z3735,Z3735⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4745,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u112 (R u100 Z2073 100) 112),(R Z5964 u74 74),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z3080,(R Z7030 u118 118),Z3080,Z3080⟩,⟨Z3886,(R (R Z7742 u37 37) u101 101),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3959,(R (R Z7747 u37 37) u101 101),(R u65 Z20 65)⟩,⟨Z1201,Z4760,Z1201,Z1201⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6000 u37 37) u101 101),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3088,(R Z7049 u74 74),Z3088,Z3088⟩⟩,⟨⟨(R Z349 u67 67),Z4136,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1420 32),Z5076,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 (R u100 Z2286 100) 112),(R Z6284 u75 75),(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R (R Z7219 u37 37) u74 74) u83 83) u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z652,Z4338,Z652,Z652⟩,⟨(R u32 Z1579 32),Z5305,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2550 113),(R Z6636 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3495,(R Z7360 u75 75),Z3495,Z3495⟩⟩,⟨⟨Z992,Z4511,Z992,Z992⟩,⟨(R u100 Z1846 100),Z5565,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2888 u118 118),(R (R Z6857 u37 37) u101 101),(R Z2888 u118 118),(R Z2888 u118 118)⟩,⟨Z3761,(R (R Z7534 u82 82) u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4018,Z7792,(R u100 Z180 100)⟩,⟨(R u96 Z1241 96),Z4848,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2144,(R Z6084 u118 118),Z2144,Z2144⟩,⟨Z3132,(R (R Z7090 u82 82) u118 118),Z3132,Z3132⟩⟩,⟨⟨Z386,Z4198,Z386,Z386⟩,⟨(R u96 Z1458 96),Z5140,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2350 48),(R (R (R Z6370 u37 37) u82 82) u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3326,(R (R (R Z7266 u37 37) u74 74) u101 101),Z3326,Z3326⟩⟩,⟨⟨Z695,Z4378,Z695,Z695⟩,⟨(R u32 Z1629 32),Z5411,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2676 u115 115),(R Z6734 u82 82),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3542,(R Z7377 u75 75),Z3542,Z3542⟩⟩,⟨⟨(R u21 Z1044 21),Z4598,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u100 Z1866 100),Z5701,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6897,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3821,(R (R Z7552 u82 82) u118 118),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z261,Z4064,(R (R (R Z7810 u37 37) u101 101) u118 118),Z261⟩,⟨(R u25 Z1314 25),Z4932,(R u25 Z1314 25),(R u25 Z1314 25)⟩,⟨Z2200,Z6154,Z2200,Z2200⟩,⟨Z3158,(R (R Z7151 u37 37) u101 101),Z3158,Z3158⟩⟩,⟨⟨Z518,Z4243,Z518,Z518⟩,⟨(R Z1516 u85 85),Z5192,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2409 48),(R Z6442 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3394,(R Z7290 u74 74),Z3394,Z3394⟩⟩,⟨⟨Z743,Z4418,Z743,Z743⟩,⟨(R u96 Z1654 96),Z5438,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2750,(R (R (R Z6771 u37 37) u75 75) u101 101),Z2750,Z2750⟩,⟨Z3632,(R Z7402 u82 82),Z3632,Z3632⟩⟩,⟨⟨(R u21 Z1096 21),Z4663,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1977,Z5792,Z1977,Z1977⟩,⟨Z2997,(R (R (R Z6951 u37 37) u82 82) u101 101),Z2997,Z2997⟩,⟨Z3855,(R (R (R Z7597 u37 37) u83 83) u101 101),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z299,Z4099,Z299,Z299⟩,⟨(R u25 Z1373 25),Z5053,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨(R (R Z2241 u75 75) u111 111),(R (R Z6214 u74 74) u118 118),(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨Z3226,(R (R Z7182 u74 74) u75 75),Z3226,Z3226⟩⟩,⟨⟨(R Z617 u74 74),Z4294,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1548 96),Z5247,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2484 112),(R (R Z6601 u37 37) u101 101),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3446,(R (R Z7314 u75 75) u82 82),Z3446,Z3446⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4458,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5503,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z2828,(R Z6803 u82 82),Z2828,Z2828⟩,⟨Z3699,Z7488,Z3699,Z3699⟩⟩,⟨⟨(R u21 Z1149 21),Z4722,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2039 48),Z5866,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3047 u115 115),(R (R Z7013 u37 37) u101 101),(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z3875,(R (R Z7625 u83 83) u118 118),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3978,(R Z7760 u118 118),(R u65 Z29 65)⟩,⟨(R u32 Z1210 32),Z4770,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2113,Z6020,Z2113,Z2113⟩,⟨Z3100,(R (R Z7055 u75 75) u83 83),Z3100,Z3100⟩⟩,⟨⟨Z354,Z4147,Z354,Z354⟩,⟨(R u32 Z1430 32),Z5093,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2308,(R Z6290 u75 75),Z2308,Z2308⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7225 u74 74) u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z665,Z4350,Z665,Z665⟩,⟨(R u96 Z1599 96),Z5314,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2628,Z6665,Z2628,Z2628⟩,⟨Z3503,(R Z7364 u75 75),Z3503,Z3503⟩⟩,⟨⟨Z1002,Z4526,Z1002,Z1002⟩,⟨(R u100 Z1851 100),Z5603,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2921 113),Z6863,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3765,(R Z7538 u82 82),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4034,(R (R (R Z7798 u37 37) u101 101) u118 118),(R u100 Z186 100)⟩,⟨(R u96 Z1247 96),Z4903,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2156,(R Z6106 u75 75),Z2156,Z2156⟩,⟨Z3139,(R Z7101 u83 83),Z3139,Z3139⟩⟩,⟨⟨Z395,Z4210,Z395,Z395⟩,⟨Z1476,Z5144,Z1476,Z1476⟩,⟨(R u48 Z2360 48),(R (R Z6382 u82 82) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3333,(R (R (R Z7270 u37 37) u74 74) u101 101),Z3333,Z3333⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4392,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u32 Z1642 32),Z5417,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u49 (R u21 Z2688 21) 49),(R (R Z6748 u74 74) u75 75),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,⟨Z3559,(R Z7382 u75 75),Z3559,Z3559⟩⟩,⟨⟨(R u21 Z1051 21),Z4614,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u100 Z1870 100),Z5727,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2984,(R (R Z6912 u74 74) u118 118),Z2984,Z2984⟩,⟨Z3828,(R (R Z7558 u82 82) u118 118),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4070,(R (R Z7814 u37 37) u101 101),(R Z270 u2 2)⟩,⟨Z1327,Z4953,Z1327,Z1327⟩,⟨Z2207,Z6162,Z2207,Z2207⟩,⟨Z3176,Z7161,Z3176,Z3176⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4255,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z5208,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2458 48),(R Z6552 u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3412,(R Z7298 u75 75),Z3412,Z3412⟩⟩,⟨⟨Z749,Z4426,Z749,Z749⟩,⟨(R u96 Z1658 96),Z5442,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2787,(R Z6777 u75 75),Z2787,Z2787⟩,⟨Z3639,(R (R (R Z7415 u37 37) u83 83) u101 101),Z3639,Z3639⟩⟩,⟨⟨(R u21 Z1102 21),Z4682,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2002,Z5813,Z2002,Z2002⟩,⟨Z3006,(R (R (R Z6963 u37 37) u83 83) u101 101),Z3006,Z3006⟩,⟨Z3859,(R (R (R Z7606 u37 37) u83 83) u101 101),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z309,Z4110,Z309,Z309⟩,⟨Z1377,Z5059,Z1377,Z1377⟩,⟨(R u48 Z2249 48),(R Z6224 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3235,(R (R Z7186 u74 74) u75 75),Z3235,Z3235⟩⟩,⟨⟨Z627,Z4302,Z627,Z627⟩,⟨(R u96 Z1558 96),Z5260,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z6608 u37 37) u101 101),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3456,(R (R Z7318 u75 75) u82 82),Z3456,Z3456⟩⟩,⟨⟨Z894,Z4470,Z894,Z894⟩,⟨(R u100 Z1752 100),Z5508,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2836 u115 115),(R Z6812 u83 83),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3707,(R (R (R Z7496 u82 82) u83 83) u118 118),Z3707,Z3707⟩⟩,⟨⟨(R u21 Z1163 21),Z4732,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u112 Z2058 112),Z5870,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3054,Z7020,Z3054,Z3054⟩,⟨Z3879,(R Z7631 u83 83),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3987,(R (R Z7772 u37 37) u101 101),(R (R u65 Z34 65) u67 67)⟩,⟨(R u32 Z1218 32),Z4799,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2122,(R Z6035 u74 74),Z2122,Z2122⟩,⟨Z3105,(R Z7061 u75 75),Z3105,Z3105⟩⟩,⟨⟨Z372,Z4162,Z372,Z372⟩,⟨(R u96 Z1444 96),Z5106,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2319 u37 37),(R (R Z6318 u37 37) u101 101),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3318,(R (R Z7252 u74 74) u118 118),Z3318,Z3318⟩⟩,⟨⟨Z669,Z4358,Z669,Z669⟩,⟨(R u96 Z1603 96),Z5357,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),(R Z6686 u118 118),(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,⟨Z3517,(R Z7369 u75 75),Z3517,Z3517⟩⟩,⟨⟨Z1015,Z4536,Z1015,Z1015⟩,⟨(R u100 Z1856 100),Z5652,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2933 113),(R Z6877 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3773,(R (R (R Z7542 u37 37) u82 82) u101 101),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4046,(R (R Z7802 u37 37) u101 101),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z4912,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2165,(R Z6118 u83 83),Z2165,Z2165⟩,⟨Z3147,(R (R Z7129 u37 37) u101 101),Z3147,Z3147⟩⟩,⟨⟨Z405,Z4222,Z405,Z405⟩,⟨(R u25 (R u21 Z1484 21) 25),Z5158,(R u25 (R u21 Z1484 21) 25),(R u25 (R u21 Z1484 21) 25)⟩,⟨(R u48 Z2364 48),(R Z6392 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3351,(R Z7277 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z735,Z4404,Z735,Z735⟩,⟨(R u96 Z1646 96),Z5427,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2718 113),(R (R (R Z6756 u37 37) u74 74) u101 101),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3613,(R Z7387 u75 75),Z3613,Z3613⟩⟩,⟨⟨(R u21 Z1058 21),Z4634,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨Z1943,Z5744,Z1943,Z1943⟩,⟨Z2989,(R (R (R Z6924 u37 37) u75 75) u101 101),Z2989,Z2989⟩,⟨Z3832,(R Z7565 u82 82),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z288,Z4078,Z7819,Z288⟩,⟨(R (R Z1356 u74 74) u89 89),Z4971,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2217,(R (R Z6172 u74 74) u75 75),Z2217,Z2217⟩,⟨Z3184,Z7168,Z3184,Z3184⟩⟩,⟨⟨Z568,Z4263,Z568,Z568⟩,⟨(R u32 Z1530 32),Z5217,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2462 48),(R (R Z6572 u37 37) u101 101),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3427,(R Z7303 u75 75),Z3427,Z3427⟩⟩,⟨⟨(R (R Z773 u75 75) u111 111),Z4442,(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5473,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2797,(R (R Z6793 u82 82) u83 83),Z2797,Z2797⟩,⟨Z3645,Z7444,Z3645,Z3645⟩⟩,⟨⟨Z1114,Z4694,Z1114,Z1114⟩,⟨(R (R Z2024 u101 101) u111 111),Z5848,(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6993 u37 37) u101 101),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3863,(R (R (R Z7610 u37 37) u83 83) u101 101),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z316,Z4118,Z316,Z316⟩,⟨(R (R Z1409 u75 75) u89 89),Z5064,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2269 112),(R (R (R Z6264 u37 37) u75 75) u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3252,(R (R Z7205 u74 74) u82 82),Z3252,Z3252⟩⟩,⟨⟨Z638,Z4310,Z638,Z638⟩,⟨Z1570,Z5264,Z1570,Z1570⟩,⟨(R u113 Z2510 113),(R (R Z6616 u37 37) u101 101),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3463,(R (R Z7325 u75 75) u83 83),Z3463,Z3463⟩⟩,⟨⟨Z941,Z4486,Z941,Z941⟩,⟨Z1765,Z5536,Z1765,Z1765⟩,⟨Z2841,(R (R Z6840 u37 37) u101 101),Z2841,Z2841⟩,⟨Z3719,(R (R Z7500 u82 82) u83 83),Z3719,Z3719⟩⟩,⟨⟨Z1184,Z4737,Z1184,Z1184⟩,⟨(R u112 (R u100 Z2067 100) 112),Z5930,(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨Z3075,(R Z7027 u118 118),Z3075,Z3075⟩,⟨Z3883,(R Z7736 u118 118),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3998,Z7776,Z141⟩,⟨(R u96 Z1232 96),Z4814,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2133,(R Z6048 u82 82),Z2133,Z2133⟩,⟨Z3115,Z7081,Z3115,Z3115⟩⟩,⟨⟨Z379,Z4182,Z379,Z379⟩,⟨(R u96 Z1451 96),Z5123,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6336,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3322,(R Z7259 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z680,Z4366,Z680,Z680⟩,⟨(R u96 Z1607 96),Z5371,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u100 Z2671 100),(R Z6726 u118 118),(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3524,(R (R (R Z7373 u37 37) u75 75) u101 101),Z3524,Z3524⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4546,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R u100 Z1860 100),Z5681,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2959,Z6882,Z2959,Z2959⟩,⟨Z3799,(R (R Z7547 u82 82) u118 118),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4055,(R (R Z7806 u37 37) u101 101),(R u65 Z221 65)⟩,⟨(R u25 Z1309 25),Z4924,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z6140 u37 37) u101 101),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3154,(R (R Z7146 u37 37) u101 101),Z3154,Z3154⟩⟩,⟨⟨Z472,Z4234,Z472,Z472⟩,⟨Z1508,Z5184,Z1508,Z1508⟩,⟨(R u48 Z2405 48),(R Z6426 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3375,(R Z7282 u74 74),Z3375,Z3375⟩⟩,⟨⟨Z739,Z4410,Z739,Z739⟩,⟨(R u96 Z1650 96),Z5434,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2743,(R Z6762 u74 74),Z2743,Z2743⟩,⟨Z3617,(R Z7393 u75 75),Z3617,Z3617⟩⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z4652,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R (R Z1972 u101 101) u110 110),Z5749,(R (R Z1972 u101 101) u110 110),(R (R Z1972 u101 101) u110 110)⟩,⟨Z2993,(R Z6932 u82 82),Z2993,Z2993⟩,⟨Z3849,(R Z7591 u83 83),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z295,Z4091,(R Z7834 u118 118),Z295⟩,⟨Z1360,Z4996,Z1360,Z1360⟩,⟨(R Z2236 u111 111),(R (R (R Z6202 u37 37) u74 74) u101 101),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3208 u110 110) u118 118),(R (R Z7178 u74 74) u75 75),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z611,Z4279,Z611,Z611⟩,⟨(R u32 Z1534 32),Z5235,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2471 48),(R Z6584 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3434,(R (R (R Z7307 u75 75) u82 82) u83 83),Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4450,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1712,Z5486,Z1712,Z1712⟩,⟨Z2821,(R Z6799 u82 82),Z2821,Z2821⟩,⟨Z3672,(R (R Z7462 u37 37) u101 101),Z3672,Z3672⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4714,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R Z2029 u101 101) u111 111),Z5859,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨Z3032,Z7007,Z3032,Z3032⟩,⟨Z3870,(R Z7619 u83 83),Z3870,Z3870⟩⟩⟩,⟨⟨⟨Z335,Z4126,Z335,Z335⟩,⟨Z1413,Z5069,Z1413,Z1413⟩,⟨(R u112 (R u100 Z2279 100) 112),(R (R Z6274 u75 75) u118 118),(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨(R Z3261 u111 111),(R (R Z7209 u74 74) u82 82),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z647,Z4322,Z647,Z647⟩,⟨(R u32 Z1575 32),Z5277,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2518 113),(R (R Z6624 u37 37) u101 101),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3488,(R (R Z7330 u75 75) u83 83),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4498,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5555,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2866,(R (R Z6848 u37 37) u101 101),Z2866,Z2866⟩,⟨Z3756,(R Z7528 u82 82),Z3756,Z3756⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4746,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u112 (R u100 Z2074 100) 112),(R Z5974 u82 82),(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3081,Z7032,Z3081,Z3081⟩,⟨Z3911,(R (R (R Z7743 u37 37) u101 101) u118 118),Z3911,Z3911⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3971,(R Z7749 u118 118),(R u65 Z21 65)⟩,⟨(R u32 Z1203 32),Z4763,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6005,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3093,(R Z7050 u74 74),Z3093,Z3093⟩⟩,⟨⟨(R Z351 u67 67),Z4138,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1424 32),Z5077,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2287 112),(R Z6285 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7220 u74 74) u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z654,Z4342,Z654,Z654⟩,⟨(R u32 Z1580 32),Z5306,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2551 113),Z6646,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3496,(R Z7361 u75 75),Z3496,Z3496⟩⟩,⟨⟨Z993,Z4512,Z993,Z993⟩,⟨(R u100 Z1847 100),Z5582,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2890 u118 118),(R (R (R Z6858 u37 37) u101 101) u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3762,(R Z7535 u82 82),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4026,Z7794,(R u100 Z183 100)⟩,⟨(R u96 Z1242 96),Z4853,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2145,Z6086,Z2145,Z2145⟩,⟨Z3133,(R Z7091 u82 82),Z3133,Z3133⟩⟩,⟨⟨Z389,Z4202,Z389,Z389⟩,⟨Z1463,Z5141,Z1463,Z1463⟩,⟨(R u48 Z2351 48),(R (R (R Z6372 u37 37) u82 82) u101 101),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3327,(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),Z3327,Z3327⟩⟩,⟨⟨Z697,Z4379,Z697,Z697⟩,⟨(R u32 Z1631 32),Z5412,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2681,(R Z6735 u83 83),Z2681,Z2681⟩,⟨Z3543,(R (R Z7378 u75 75) u118 118),Z3543,Z3543⟩⟩,⟨⟨(R u21 Z1045 21),Z4602,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u100 Z1867 100),Z5704,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2978,Z6899,Z2978,Z2978⟩,⟨Z3823,(R Z7553 u82 82),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z262,Z4066,(R (R (R Z7811 u37 37) u101 101) u118 118),Z262⟩,⟨(R u25 Z1315 25),Z4939,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨Z2203,Z6155,Z2203,Z2203⟩,⟨Z3163,(R Z7158 u118 118),Z3163,Z3163⟩⟩,⟨⟨Z519,Z4246,Z519,Z519⟩,⟨(R (R Z1517 u85 85) u89 89),Z5196,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2410 48),(R Z6446 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3395,(R Z7291 u74 74),Z3395,Z3395⟩⟩,⟨⟨Z746,Z4419,Z746,Z746⟩,⟨(R u96 Z1655 96),Z5439,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2754,(R Z6773 u75 75),Z2754,Z2754⟩,⟨Z3633,(R (R (R Z7403 u37 37) u82 82) u101 101),Z3633,Z3633⟩⟩,⟨⟨(R u21 Z1098 21),Z4666,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1996,Z5794,Z1996,Z1996⟩,⟨Z2998,(R (R Z6954 u82 82) u118 118),Z2998,Z2998⟩,⟨Z3856,(R Z7598 u83 83),Z3856,Z3856⟩⟩⟩,⟨⟨⟨Z300,Z4102,Z300,Z300⟩,⟨(R u25 Z1374 25),Z5056,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2242,(R (R Z6216 u74 74) u118 118),Z2242,Z2242⟩,⟨Z3229,(R (R (R Z7183 u74 74) u75 75) u118 118),Z3229,Z3229⟩⟩,⟨⟨Z618,Z4296,Z618,Z618⟩,⟨(R u96 Z1549 96),Z5250,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2485 112),(R (R Z6602 u37 37) u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3452,(R (R (R Z7315 u75 75) u82 82) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4459,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u100 Z1749 100),Z5504,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2833,(R Z6804 u82 82),Z2833,Z2833⟩,⟨Z3703,(R (R Z7492 u82 82) u83 83),Z3703,Z3703⟩⟩,⟨⟨(R u21 Z1151 21),Z4723,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2044 48),Z5867,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3049 u115 115),(R (R Z7014 u37 37) u101 101),(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z3876,(R Z7627 u83 83),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3979,(R (R Z7769 u37 37) u101 101),(R u65 Z30 65)⟩,⟨(R u32 Z1212 32),Z4773,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2116,Z6026,Z2116,Z2116⟩,⟨Z3101,(R Z7058 u75 75),Z3101,Z3101⟩⟩,⟨⟨Z356,Z4148,Z356,Z356⟩,⟨(R u32 Z1431 32),Z5100,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2311,(R Z6294 u82 82),Z2311,Z2311⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7226 u74 74) u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z666,Z4352,Z666,Z666⟩,⟨(R u96 Z1600 96),Z5332,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2646,Z6670,Z2646,Z2646⟩,⟨Z3505,(R (R Z7365 u75 75) u118 118),Z3505,Z3505⟩⟩,⟨⟨Z1005,Z4530,Z1005,Z1005⟩,⟨(R u100 Z1852 100),Z5624,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2924 113),Z6870,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3767,(R (R (R Z7539 u37 37) u82 82) u101 101),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4038,(R (R Z7799 u37 37) u101 101),(R u100 Z187 100)⟩,⟨Z1250,Z4904,Z1250,Z1250⟩,⟨Z2159,Z6110,Z2159,Z2159⟩,⟨Z3141,(R (R Z7102 u83 83) u118 118),Z3141,Z3141⟩⟩,⟨⟨Z398,Z4211,Z398,Z398⟩,⟨(R u25 (R u21 Z1477 21) 25),Z5145,(R u25 (R u21 Z1477 21) 25),(R u25 (R u21 Z1477 21) 25)⟩,⟨(R u48 Z2361 48),(R (R Z6384 u82 82) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3335,(R (R (R Z7271 u37 37) u74 74) u101 101),Z3335,Z3335⟩⟩,⟨⟨(R Z721 u110 110),Z4394,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1643 96),Z5418,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u49 Z2692 49),(R (R Z6750 u74 74) u82 82),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3560,(R Z7384 u75 75),Z3560,Z3560⟩⟩,⟨⟨(R u21 Z1052 21),Z4615,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨Z1924,Z5733,Z1924,Z1924⟩,⟨Z2985,(R Z6913 u74 74),Z2985,Z2985⟩,⟨Z3829,(R (R Z7559 u82 82) u118 118),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4071,(R (R Z7815 u37 37) u101 101),(R Z272 u2 2)⟩,⟨Z1333,Z4957,Z1333,Z1333⟩,⟨Z2209,Z6164,Z2209,Z2209⟩,⟨Z3180,(R Z7163 u118 118),Z3180,Z3180⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4258,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),Z5209,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2459 48),(R (R Z6569 u37 37) u101 101),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3413,(R (R (R Z7299 u37 37) u75 75) u101 101),Z3413,Z3413⟩⟩,⟨⟨Z764,Z4434,Z764,Z764⟩,⟨Z1659,Z5453,Z1659,Z1659⟩,⟨Z2789,(R Z6778 u75 75),Z2789,Z2789⟩,⟨Z3641,(R Z7417 u83 83),Z3641,Z3641⟩⟩,⟨⟨(R u21 Z1103 21),Z4683,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2010,Z5816,Z2010,Z2010⟩,⟨Z3009,(R (R Z6966 u83 83) u118 118),Z3009,Z3009⟩,⟨Z3860,(R (R (R (R Z7607 u37 37) u83 83) u101 101) u118 118),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z310,Z4111,Z310,Z310⟩,⟨Z1380,Z5060,Z1380,Z1380⟩,⟨(R u48 Z2254 48),(R Z6226 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3236,(R (R Z7187 u74 74) u75 75),Z3236,Z3236⟩⟩,⟨⟨Z628,Z4303,Z628,Z628⟩,⟨(R u96 Z1559 96),Z5261,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u113 Z2507 113),(R (R (R Z6610 u37 37) u101 101) u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3458,(R (R Z7319 u75 75) u82 82),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4471,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u100 Z1753 100),Z5524,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2838 u115 115),(R (R Z6813 u83 83) u118 118),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3708,(R (R Z7497 u82 82) u83 83),Z3708,Z3708⟩⟩,⟨⟨(R u21 Z1164 21),Z4733,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u112 (R u100 Z2061 100) 112),Z5871,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z3055,(R Z7022 u118 118),Z3055,Z3055⟩,⟨Z3880,(R Z7632 u83 83),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3990,(R (R Z7773 u37 37) u101 101),(R u65 Z62 65)⟩,⟨(R u32 Z1219 32),Z4800,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2128,(R Z6036 u74 74),Z2128,Z2128⟩,⟨Z3107,(R Z7064 u75 75),Z3107,Z3107⟩⟩,⟨⟨Z374,Z4166,Z374,Z374⟩,⟨(R u96 Z1445 96),Z5107,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2340,(R (R Z6320 u37 37) u101 101),Z2340,Z2340⟩,⟨Z3319,(R Z7254 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z670,Z4359,Z670,Z670⟩,⟨(R u96 Z1604 96),Z5360,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u100 Z2666 100),Z6693,(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3519,(R (R (R Z7370 u37 37) u75 75) u101 101),Z3519,Z3519⟩⟩,⟨⟨Z1035,Z4538,Z1035,Z1035⟩,⟨(R u100 Z1857 100),Z5658,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2936 113),Z6878,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3774,(R (R (R Z7543 u37 37) u82 82) u101 101),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4050,(R (R (R Z7803 u37 37) u101 101) u118 118),(R u1 Z205 1)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z4916,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2170,(R Z6119 u83 83),Z2170,Z2170⟩,⟨Z3151,Z7133,Z3151,Z3151⟩⟩,⟨⟨(R u65 Z450 65),Z4226,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u25 Z1485 25),Z5163,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u48 Z2402 48),(R (R (R Z6418 u37 37) u83 83) u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3352,(R (R Z7278 u74 74) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z736,Z4406,Z736,Z736⟩,⟨(R u96 Z1647 96),Z5430,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R (R Z2731 u85 85) u101 101) u118 118),(R Z6758 u74 74),(R (R (R Z2731 u85 85) u101 101) u118 118),(R (R (R Z2731 u85 85) u101 101) u118 118)⟩,⟨Z3614,(R (R Z7389 u75 75) u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u21 Z1062 21),Z4638,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R Z1948 u37 37),Z5745,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2990,(R (R Z6927 u75 75) u118 118),Z2990,Z2990⟩,⟨Z3842,(R Z7566 u82 82),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z289,Z4080,Z7828,Z289⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4979,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2218,(R (R Z6178 u74 74) u82 82),Z2218,Z2218⟩,⟨Z3191,Z7169,Z3191,Z3191⟩⟩,⟨⟨Z588,Z4266,Z588,Z588⟩,⟨(R u32 Z1531 32),Z5223,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2465 48),Z6577,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3430,(R Z7304 u75 75),Z3430,Z3430⟩⟩,⟨⟨(R Z774 u111 111),Z4444,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5477,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2807,(R Z6796 u82 82),Z2807,Z2807⟩,⟨Z3647,(R (R Z7445 u37 37) u101 101),Z3647,Z3647⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4698,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R Z2025 u101 101) u111 111),Z5849,(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6999,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3864,(R (R (R Z7611 u37 37) u83 83) u101 101),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z320,Z4122,Z320,Z320⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z5065,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨(R u112 (R u100 Z2273 100) 112),(R Z6269 u75 75),(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3255,(R (R Z7206 u74 74) u82 82),Z3255,Z3255⟩⟩,⟨⟨(R Z640 u9 9),Z4314,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1572,Z5265,Z1572,Z1572⟩,⟨(R u113 Z2515 113),(R (R Z6618 u37 37) u101 101),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3464,(R (R Z7326 u75 75) u83 83),Z3464,Z3464⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4490,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1786 u36 36) u51 51),Z5537,(R (R Z1786 u36 36) u51 51),(R (R Z1786 u36 36) u51 51)⟩,⟨Z2862,(R Z6843 u118 118),Z2862,Z2862⟩,⟨Z3724,(R Z7522 u82 82),Z3724,Z3724⟩⟩,⟨⟨Z1194,Z4742,Z1194,Z1194⟩,⟨(R u112 Z2070 112),Z5951,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3077,(R Z7028 u118 118),Z3077,Z3077⟩,⟨Z3884,Z7738,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4002,Z7780,Z158⟩,⟨(R u96 Z1235 96),Z4817,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2134,(R Z6050 u83 83),Z2134,Z2134⟩,⟨Z3121,(R (R Z7082 u82 82) u83 83),Z3121,Z3121⟩⟩,⟨⟨Z380,Z4186,Z380,Z380⟩,⟨(R u96 Z1452 96),Z5127,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R (R Z2345 u101 101) u110 110) u111 111),(R (R Z6350 u82 82) u83 83),(R (R (R Z2345 u101 101) u110 110) u111 111),(R (R (R Z2345 u101 101) u110 110) u111 111)⟩,⟨Z3323,(R Z7262 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z690,Z4370,Z690,Z690⟩,⟨(R u96 Z1608 96),Z5372,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2672,Z6727,Z2672,Z2672⟩,⟨Z3525,(R (R (R Z7374 u37 37) u75 75) u101 101),Z3525,Z3525⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4550,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u100 Z1863 100),Z5686,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2962,(R Z6887 u82 82),Z2962,Z2962⟩,⟨Z3800,(R Z7549 u82 82),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4058,(R (R Z7807 u37 37) u101 101),(R u65 Z225 65)⟩,⟨(R u25 Z1311 25),Z4926,(R u25 Z1311 25),(R u25 Z1311 25)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6148,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3155,(R (R (R Z7147 u37 37) u101 101) u118 118),Z3155,Z3155⟩⟩,⟨⟨Z475,Z4236,Z475,Z475⟩,⟨(R (R Z1513 u85 85) u89 89),Z5185,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2406 48),(R Z6433 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3388,(R (R Z7283 u74 74) u118 118),Z3388,Z3388⟩⟩,⟨⟨Z740,Z4411,Z740,Z740⟩,⟨(R u96 Z1651 96),Z5435,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2744,(R Z6763 u74 74),Z2744,Z2744⟩,⟨Z3618,(R Z7394 u75 75),Z3618,Z3618⟩⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z4656,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R (R (R Z1974 u101 101) u110 110) u118 118),Z5750,(R (R (R Z1974 u101 101) u110 110) u118 118),(R (R (R Z1974 u101 101) u110 110) u118 118)⟩,⟨Z2994,(R (R Z6938 u37 37) u101 101),Z2994,Z2994⟩,⟨Z3850,(R (R Z7592 u83 83) u118 118),Z3850,Z3850⟩⟩⟩,⟨⟨⟨Z296,Z4094,Z7837,Z296⟩,⟨(R u25 Z1362 25),Z5001,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R (R Z2237 u75 75) u111 111),(R (R (R Z6204 u37 37) u74 74) u101 101),(R (R Z2237 u75 75) u111 111),(R (R Z2237 u75 75) u111 111)⟩,⟨(R (R Z3210 u110 110) u118 118),(R (R Z7179 u74 74) u75 75),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4282,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u32 Z1535 32),Z5236,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2481 112),Z6590,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3436,(R (R Z7311 u75 75) u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4452,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1734 u2 2) u36 36),Z5487,(R (R Z1734 u2 2) u36 36),(R (R Z1734 u2 2) u36 36)⟩,⟨Z2822,(R Z6800 u82 82),Z2822,Z2822⟩,⟨Z3680,(R (R (R Z7463 u37 37) u101 101) u118 118),Z3680,Z3680⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4715,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2030,Z5862,Z2030,Z2030⟩,⟨Z3035,(R (R Z7009 u37 37) u101 101),Z3035,Z3035⟩,⟨Z3871,(R Z7620 u83 83),Z3871,Z3871⟩⟩⟩,⟨⟨⟨Z346,Z4130,Z346,Z346⟩,⟨(R u32 Z1414 32),Z5070,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2280 112),(R (R Z6276 u75 75) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3262 u111 111),(R (R (R Z7210 u74 74) u82 82) u118 118),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z648,Z4326,Z648,Z648⟩,⟨(R u32 Z1576 32),Z5286,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2519 113),(R (R Z6626 u37 37) u101 101),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3489,(R (R (R Z7354 u37 37) u75 75) u101 101),Z3489,Z3489⟩⟩,⟨⟨Z989,Z4502,Z989,Z989⟩,⟨(R u100 Z1796 100),Z5562,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2872,Z6850,Z2872,Z2872⟩,⟨Z3758,(R (R (R Z7531 u37 37) u82 82) u101 101),Z3758,Z3758⟩⟩,⟨⟨(R Z1198 u85 85),Z4751,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2076 112),(R Z5977 u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3082,(R (R Z7037 u74 74) u75 75),Z3082,Z3082⟩,⟨Z3919,(R (R Z7744 u37 37) u101 101),Z3919,Z3919⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30558 ok30558)
