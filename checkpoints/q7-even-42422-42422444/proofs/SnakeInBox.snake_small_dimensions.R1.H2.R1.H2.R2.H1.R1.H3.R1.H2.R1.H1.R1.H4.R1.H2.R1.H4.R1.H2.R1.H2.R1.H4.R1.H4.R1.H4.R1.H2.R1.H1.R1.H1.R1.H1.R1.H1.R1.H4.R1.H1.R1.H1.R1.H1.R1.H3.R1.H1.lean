import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s18555 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 7527091322972686172188) (lf 2113546) (lf 2113546)) (node (lf 134153036562613) (lf 107762206408726) (lf 134153036562613) (lf 134153036562613)) (lf 8255135771) (lf 3424567)) (node (node (lf 25840603766799) (lf 7600842279266732589100) (lf 25840603766799) (lf 25840603766799)) (node (lf 12684992669) (lf 137452107808836) (lf 12684992669) (lf 12684992669)) (lf 66528037642313) (lf 3375481)) (node (node (lf 120407194837147) (lf 9298077846437966217268) (lf 120407194837147) (lf 120407194837147)) (lf 99135754527527676485877768) (lf 1135041812513849524) (lf 954870335466537012)) (node (node (lf 15637881001) (lf 7896161338824648720460) (lf 15637881001) (lf 15637881001)) (lf 14027399313) (lf 3227907) (lf 7895990173451506008088))) (node (node (node (lf 22541666230281) (lf 8043735265026314502172) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825655833) (lf 134153572876356) (lf 3825655833) (lf 3825655833)) (lf 6241820701) (lf 3293511)) (node (node (lf 9346855575561) (lf 819749698637578284) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819325087) (lf 137455463252086) (lf 12819325087) (lf 12819325087)) (lf 1958123) (lf 3359103)) (node (node (lf 1279072875734867980) (lf 7527109351664846848054) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 8560262138234951729288) (lf 66528440393833) (lf 963882483530252364)) (node (node (lf 97318390243469) (lf 1135023662786642004) (lf 97318390243469) (lf 97318390243469)) (lf 134154915848388) (lf 3244301) (lf 7822257240352062128152))) (node (node (node (lf 900812294652502148) (lf 7600878300367170224158) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16711622809) (lf 137455463252086) (lf 16711622809) (lf 16711622809)) (lf 6376087631) (lf 3359063)) (node (node (lf 47830836387863) (lf 9298140892434703007788) (lf 47830836387863) (lf 47830836387863)) (lf 1630403) (lf 69826438094895) (lf 918841536836894748)) (node (node (lf 122606218076303) (lf 9298086854736732602422) (lf 122606218076303) (lf 122606218076303)) (lf 44535523106831) (lf 69827377979451) (lf 6420151563962208682000)) (node (node (lf 16040452239) (lf 134149546344456) (lf 16040452239) (lf 16040452239)) (lf 135804653068439) (lf 3375389) (lf 7896134288639582126104))) (node (node (node (lf 42334217805837) (lf 7379508369780556333096) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094124077) (lf 9076680874462378754074) (lf 4094124077) (lf 4094124077)) (lf 778321) (lf 3342691)) (node (node (lf 1261056277933662230) (lf 7896026217641687826484) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 179225630408775) (lf 16577896691) (lf 981891932425502760)) (node (node (lf 98967322140804) (lf 7896161328929044070458) (lf 98967322140804) (lf 98967322140804)) (lf 5436465225) (lf 16980598973) (lf 7822122132363240767512)) (node (node (lf 11879686289) (lf 108861046964236) (lf 11879686289) (lf 11879686289)) (lf 5973286937) (lf 3309861) (lf 6641602571436743295004)))) (node (node (node (node (lf 1204363) (lf 7822257242551085383708) (lf 1204363) (lf 1204363)) (node (lf 7986405399) (lf 135249997512726) (lf 7986405399) (lf 7986405399)) (lf 137453853442267) (lf 3440961)) (node (node (lf 9961593105864873598986) (lf 7527082324569524437036) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1564735) (lf 134153707094086) (lf 1564735) (lf 1564735)) (lf 136905372803273) (lf 3506553)) (node (node (lf 102815008776331) (lf 927840487741177908) (lf 102815008776331) (lf 102815008776331)) (lf 110514274869385) (lf 69827109511223) (lf 1135014320695902262)) (node (node (lf 3959791627) (lf 9298122895628379537484) (lf 3959791627) (lf 3959791627)) (lf 22683533396) (lf 3293443) (lf 7379508360984463310872))) (node (node (node (lf 1188972293469110281) (lf 981870489130188828) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 3825541145) (lf 127556637229126) (lf 3825541145) (lf 3825541145)) (lf 14832853205) (lf 3539277)) (node (node (lf 10035389073414974177288) (lf 7896107278036934131756) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 860289795624386718) (lf 16175161517) (lf 3473791)) (node (node (lf 103364630364300) (lf 7527172402059630149686) (lf 103364630364300) (lf 103364630364300)) (lf 44535388872717) (lf 136905775554777) (lf 981897981551394894)) (node (node (lf 12684992677) (lf 78074452492296) (lf 12684992677) (lf 12684992677)) (lf 7986683991) (lf 3522833) (lf 7822320290746845429784))) (node (node (node (lf 106507) (lf 837756400565698590) (lf 106507) (lf 106507)) (node (lf 483355) (lf 108861718052886) (lf 483355) (lf 483355)) (lf 8523604055) (lf 3375457)) (node (node (lf 1252047979033116695) (lf 8043699246124900122670) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 178126521434181) (lf 131957436268718) (lf 878304192522305566)) (node (node (lf 999886538786652302) (lf 8043744286519220420662) (lf 999886538786652302) (lf 999886538786652302)) (lf 100949364644900102929432590) (lf 139105067229371) (lf 7379508356586416799760)) (node (node (lf 3288719401) (lf 78074720927756) (lf 3288719401) (lf 3288719401)) (lf 1108007568621101206) (lf 3490077) (lf 9298113859841822457880))) (node (node (node (lf 112709673787525) (lf 7896026211044618059816) (lf 112709673787525) (lf 112709673787525)) (node (lf 4094074909) (lf 7305793448880598712356) (lf 4094074909) (lf 4094074909)) (lf 1827033) (lf 3309929)) (node (node (lf 118759605084310) (lf 7600896326860307644468) (lf 118759605084310) (lf 118759605084310)) (lf 113263121064130) (lf 2007157) (lf 900827139401121836)) (node (node (lf 1425576) (lf 8043744288718243676218) (lf 1425576) (lf 1425576)) (lf 5436448785) (lf 1139548161054572732) (lf 6641539518842936737816)) (node (node (lf 16174686353) (lf 135249326424076) (lf 16174686353) (lf 16174686353)) (lf 16711885015) (lf 3309867) (lf 7895981168451274506268)))) (node (node (node (node (lf 9463472261) (lf 9298059818845317169180) (lf 9463472261) (lf 9463472261)) (node (lf 12819292311) (lf 135250265948186) (lf 12819292311) (lf 12819292311)) (lf 137453853434010) (lf 3178821)) (node (node (lf 113810124955787) (lf 8043591158634331406380) (lf 113810124955787) (lf 113810124955787)) (node (lf 8523341883) (lf 134155988795496) (lf 8523341883) (lf 8523341883)) (lf 136355549880520) (lf 3244411)) (node (node (lf 8043492070650799079562) (lf 954862085505450036) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 119310502125705) (lf 136905775538391) (lf 963877535123947578)) (node (node (lf 7181131787) (lf 954876379156611150) (lf 7181131787) (lf 7181131787)) (lf 6241820741) (lf 3449251) (lf 810731504266543128))) (node (node (node (lf 92919001325701) (lf 7600833264370896437278) (lf 92919001325701) (lf 92919001325701)) (node (lf 12416639145) (lf 1998964) (lf 12416639145) (lf 12416639145)) (lf 14832804045) (lf 3195219)) (node (node (lf 79724190736521) (lf 7896125292435443646508) (lf 79724190736521) (lf 79724190736521)) (lf 1564861) (lf 138554573144268) (lf 878294295977984016)) (node (node (lf 17044242358287) (lf 9298059833138968330294) (lf 17044242358287) (lf 17044242358287)) (lf 14027432133) (lf 136905641107641) (lf 116561319805012)) (node (node (lf 1433647) (lf 134149546344456) (lf 1433647) (lf 1433647)) (lf 7986667543) (lf 3375385) (lf 900803496814116888))) (node (node (node (lf 9597722763) (lf 954849990877544478) (lf 9597722763) (lf 9597722763)) (node (lf 138001394393243) (lf 127553416003606) (lf 138001394393243) (lf 138001394393243)) (lf 14967070935) (lf 3490145)) (node (node (lf 118209782210711) (lf 954858786970566702) (lf 118209782210711) (lf 118209782210711)) (lf 954875284611965122) (lf 1657386792662138960) (lf 963877533244899358)) (node (node (lf 1351717) (lf 981884782781349942) (lf 1351717) (lf 1351717)) (lf 122609439662223) (lf 9298289549712696230074) (lf 7896161305839299887120)) (node (node (lf 3288702993) (lf 127552744914956) (lf 3288702993) (lf 3288702993)) (lf 5973401685) (lf 3440927) (lf 963853891597418520))) (node (node (node (lf 95118293049477) (lf 7822338313941447966760) (lf 95118293049477) (lf 95118293049477)) (node (lf 8389107741) (lf 130852890460196) (lf 8389107741) (lf 8389107741)) (lf 1777873) (lf 3457393)) (node (node (lf 32437673631771) (lf 7822320306140008218676) (lf 32437673631771) (lf 32437673631771)) (lf 44535120453701) (lf 136905641320661) (lf 900827139535339566)) (node (node (lf 57727112224777) (lf 9298077857433082495048) (lf 57727112224777) (lf 57727112224777)) (lf 14027448525) (lf 14093884496544902529086) (lf 7895918115857467949080)) (node (node (lf 20535787574) (lf 90169483231246) (lf 20535787574) (lf 20535787574)) (lf 14564368537) (lf 3162419) (lf 7527082315773431414812)))) (node (node (node (node (lf 13221601413) (lf 8043699236229295472668) (lf 13221601413) (lf 13221601413)) (node (lf 1107989974287310998) (lf 108864805060676) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 8389369947) (lf 3342661)) (node (node (lf 927837190414786698) (lf 7379517379178834346028) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8523341871) (lf 135255903092846) (lf 8523341871) (lf 8523341871)) (lf 1925227) (lf 3416479)) (node (node (lf 8043618172539877081226) (lf 9298140896832749518900) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 128107132035209) (lf 136356019716278) (lf 981894683016511560)) (node (node (lf 1342130966965354506) (lf 9298122900026426048596) (lf 1342130966965354506) (lf 1342130966965354506)) (lf 134705007206597) (lf 3178761) (lf 7822239225953552613400))) (node (node (node (lf 110512261243017) (lf 7896017198347805163550) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416622745) (lf 137454523727976) (lf 12416622745) (lf 12416622745)) (lf 14832738461) (lf 3342675)) (node (node (lf 10403111059) (lf 9298113870836938735660) (lf 10403111059) (lf 10403111059)) (lf 1548465) (lf 138554572898476) (lf 918841536568459288)) (node (node (lf 87421577519247) (lf 7896125297933001785398) (lf 87421577519247) (lf 87421577519247)) (lf 13758931085) (lf 1121531562716496056) (lf 1135026965952036954)) (node (node (lf 11879702671) (lf 8560027915313891016712) (lf 11879702671) (lf 11879702671)) (lf 119311441649815) (lf 3490073) (lf 8043699234030272217112))) (node (node (node (lf 1155085) (lf 6641602578033813061672) (lf 1155085) (lf 1155085)) (node (lf 137451571470490) (lf 137449020801046) (lf 137451571470490) (lf 137451571470490)) (lf 14967038111) (lf 3195235)) (node (node (lf 963870386419859607) (lf 7379517383576880857140) (lf 963870386419859607) (lf 963870386419859607)) (lf 954875284410613892) (lf 16175194321) (lf 878304193193394216)) (node (node (lf 160532187676709) (lf 7822338323837052616762) (lf 160532187676709) (lf 160532187676709)) (lf 999913480378695822) (lf 14020088513050675216444) (lf 6641530511643681980440)) (node (node (lf 11879702697) (lf 84671790792716) (lf 11879702697) (lf 11879702697)) (lf 5973385289) (lf 3178789) (lf 6641539521041959993372))) (node (node (node (lf 7527046286980976582794) (lf 8043735271623384268840) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16980091067) (lf 127556503011396) (lf 16980091067) (lf 16980091067)) (lf 1925315) (lf 3211639)) (node (node (lf 50029859659787) (lf 900818889976905780) (lf 50029859659787) (lf 50029859659787)) (lf 48933166964745) (lf 139104664330421) (lf 1135014320159031342)) (node (node (lf 15637749925) (lf 9298122893429356281928) (lf 15637749925) (lf 15637749925)) (lf 14027432137) (lf 3162371) (lf 7527046284777389129752)) (node (node (lf 11363716799950966136868) (lf 130851414065166) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1794139) (lf 3309875) (lf 9297969746852769595420))))) (node (node (node (node (node (lf 1138821) (lf 7822239228152575868956) (lf 1138821) (lf 1138821)) (node (lf 1098981675520925860) (lf 108861718052886) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 12765696389844770185242) (lf 3522871)) (node (node (lf 43432789811215) (lf 6715425585324827770924) (lf 43432789811215) (lf 43432789811215)) (node (lf 16980091053) (lf 9224416979728653418564) (lf 16980091053) (lf 16980091053)) (lf 66527500509225) (lf 3424633)) (node (node (lf 102814874558611) (lf 918833288486420532) (lf 102814874558611) (lf 102814874558611)) (lf 114912455614661) (lf 1135043461982617780) (lf 981891933230809140)) (node (node (lf 15637749897) (lf 8043735291414593568844) (lf 15637749897) (lf 15637749897)) (lf 16174948497) (lf 3252619) (lf 8043564126041450856472))) (node (node (node (lf 40133852274697) (lf 9298113862040845713436) (lf 40133852274697) (lf 40133852274697)) (node (lf 8120639543) (lf 135253084520516) (lf 8120639543) (lf 8120639543)) (lf 8389369933) (lf 3342663)) (node (node (lf 26939175854093) (lf 7896044227642150830124) (lf 26939175854093) (lf 26939175854093)) (lf 12819292335) (lf 2056427) (lf 3383707)) (node (node (lf 103914386186381) (lf 7822257256844736544822) (lf 103914386186381) (lf 103914386186381)) (lf 8560262142083443769480) (lf 13872496543863466033208) (lf 981896882039767116)) (node (node (lf 11879686309) (lf 9298140915524447191126) (lf 11879686309) (lf 11879686309)) (lf 134155184283844) (lf 3211535) (lf 7896044216647034552344))) (node (node (node (lf 1138699) (lf 7822239229252087496734) (lf 1138699) (lf 1138699)) (node (lf 1531963) (lf 90170020102166) (lf 1531963) (lf 1531963)) (lf 8523604059) (lf 3424599)) (node (node (lf 47832447000599) (lf 7896017207143898185774) (lf 47832447000599) (lf 47832447000599)) (lf 1613893) (lf 13503584176538449985582) (lf 954870333855924252)) (node (node (lf 122608365592731) (lf 7896161326730020814902) (lf 122608365592731) (lf 122608365592731)) (lf 61028197523471) (lf 69827243499579) (lf 7600743184681767469072)) (node (node (lf 131404458745999) (lf 135249057988616) (lf 131404458745999) (lf 131404458745999)) (lf 135804116066455) (lf 3391773) (lf 927825094578389016))) (node (node (node (lf 9887797121270329483274) (lf 7527082322370501181480) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 4094124061) (lf 108861986488346) (lf 4094124061) (lf 4094124061)) (lf 761937) (lf 3178857)) (node (node (lf 10330573028832560988168) (lf 9297978767246163886132) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 179226167279687) (lf 16846332147) (lf 1135014319756378152)) (node (node (lf 98967590576260) (lf 8043735281518988918842) (lf 98967590576260) (lf 98967590576260)) (lf 7583965263) (lf 16980549853) (lf 8043483061248158040088)) (node (node (lf 16174686381) (lf 127552744914956) (lf 16174686381) (lf 16174686381)) (lf 8120901657) (lf 3326245) (lf 6715389547731715719196)))) (node (node (node (node (lf 1597579) (lf 837755301054070812) (lf 1597579) (lf 1597579)) (node (lf 11437512784544570728470) (lf 108861986488346) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 122060556427418) (lf 3506497)) (node (node (lf 96217938927759) (lf 7600869300864496861228) (lf 96217938927759) (lf 96217938927759)) (node (lf 4228341815) (lf 135253218738246) (lf 4228341815) (lf 4228341815)) (lf 136905372803241) (lf 3539321)) (node (node (lf 120407194820747) (lf 7896161325630509187124) (lf 120407194820747) (lf 120407194820747)) (lf 128107132035271) (lf 69826975031351) (lf 900827140340645946)) (node (node (lf 7181131821) (lf 9298140910026889052236) (lf 7181131821) (lf 7181131821)) (lf 22683533398) (lf 3318163) (lf 7527082313574408159256))) (node (node (node (lf 1188989886728896521) (lf 1134992876461064220) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8120639529) (lf 135253218738246) (lf 8120639529) (lf 8120639529)) (lf 14832853197) (lf 3359055)) (node (node (lf 10035389090457605750796) (lf 8043681230626878980140) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 499769) (lf 16980517069) (lf 3506559)) (node (node (lf 120958896808090) (lf 7822320307239519846454) (lf 120958896808090) (lf 120958896808090)) (lf 1495245659191222340) (lf 136905775456473) (lf 963886881576763476)) (node (node (lf 11611185293) (lf 107761266884616) (lf 11611185293) (lf 11611185293)) (lf 7986733143) (lf 3211543) (lf 7896107267041817853976))) (node (node (node (lf 1812062219) (lf 7822338308443889827870) (lf 1812062219) (lf 1812062219)) (node (lf 1007675) (lf 9002902903167637831702) (lf 1007675) (lf 1007675)) (lf 6376054815) (lf 3408225)) (node (node (lf 100615985504407) (lf 7896161322331974303790) (lf 100615985504407) (lf 100615985504407)) (lf 178126521466949) (lf 131957436039342) (lf 900827138461597726)) (node (node (lf 999903581552459926) (lf 9298122883533751631926) (lf 999903581552459926) (lf 999903581552459926)) (lf 131405666967751) (lf 1135045111048913114) (lf 810727106220032016)) (node (node (lf 3288719377) (lf 84671790792716) (lf 3288719377) (lf 3288719377)) (lf 1108004270018969750) (lf 3522845) (lf 954846692342661144))) (node (node (node (lf 95118293082253) (lf 7822320299542938452008) (lf 95118293082253) (lf 95118293082253)) (node (lf 8389107765) (lf 107763145932836) (lf 8389107765) (lf 8389107765)) (lf 1827025) (lf 3342697)) (node (node (lf 972878684850667656) (lf 7822257255745224917044) (lf 972878684850667656) (lf 972878684850667656)) (lf 117661167575234) (lf 68727329169461) (lf 918841537910636588)) (node (node (lf 1491112) (lf 9298122885732774887482) (lf 1491112) (lf 1491112)) (lf 7583965257) (lf 69827243729007) (lf 7379409281792660979736)) (node (node (lf 3959873589) (lf 137448349712396) (lf 3959873589) (lf 3959873589)) (lf 14564384921) (lf 3326251) (lf 774704906270769180)))) (node (node (node (node (lf 11074084997) (lf 900805695837372444) (lf 11074084997) (lf 11074084997)) (node (lf 16577454263) (lf 107763145932836) (lf 16577454263) (lf 16577454263)) (lf 1810525) (lf 3195205)) (node (node (lf 113811198828687) (lf 8855247897879028072492) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228309023) (lf 135255500439656) (lf 4228309023) (lf 4228309023)) (lf 136355549880488) (lf 3342715)) (node (node (lf 8043618172539944263826) (lf 8043744285419708792884) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 128107132035269) (lf 136905775538359) (lf 981891933633462330)) (node (node (lf 1342104577880981514) (lf 9298122896727891165262) (lf 1342104577880981514) (lf 1342104577880981514)) (lf 7852433477) (lf 3482023) (lf 7379517368183718068248))) (node (node (node (lf 92919001391241) (lf 7822203200455068467230) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416639129) (lf 2015350) (lf 12416639129) (lf 12416639129)) (lf 16980353237) (lf 3227987)) (node (node (lf 936845489248256140) (lf 8043699245025388494892) (lf 936845489248256140) (lf 936845489248256140)) (lf 1564857) (lf 138554573144236) (lf 900827137522073616)) (node (node (lf 10551960982613777399830) (lf 900819989488533558) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 14027432077) (lf 1121531563521933528) (lf 981902379597906006)) (node (node (lf 3288719375) (lf 82472499068936) (lf 3288719375) (lf 3288719375)) (lf 65426780905495) (lf 3408153) (lf 7600977376260437671960))) (node (node (node (lf 10403029131) (lf 9298122870339612098590) (lf 10403029131) (lf 10403029131)) (node (lf 138001528610971) (lf 130851950936086) (lf 138001528610971) (lf 138001528610971)) (lf 14967070927) (lf 3514795)) (node (node (lf 819742003801809042) (lf 9298122879135705120814) (lf 819742003801809042) (lf 819742003801809042)) (lf 7822338331541218279556) (lf 13577312605488242360368) (lf 981891931754414110)) (node (node (lf 29140078370853) (lf 1135007170112225334) (lf 29140078370853) (lf 29140078370853)) (lf 131405532684431) (lf 1130536563082215610) (lf 9298113855443775946768)) (node (node (lf 3288670225) (lf 134149814779916) (lf 3288670225) (lf 3288670225)) (lf 5973401673) (lf 3473695) (lf 9298140881439586730008))) (node (node (node (lf 6346382602072256233604) (lf 7896125290236420390952) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12685107381) (lf 134151425392676) (lf 12685107381) (lf 12685107381)) (lf 122060556402896) (lf 3482023)) (node (node (lf 50029859676187) (lf 7896107282434980642868) (lf 50029859676187) (lf 50029859676187)) (lf 57729259987013) (lf 136905641320629) (lf 954870335063883822)) (node (node (lf 11879653541) (lf 7896161336625625464904) (lf 11879653541) (lf 11879653541)) (lf 14027448521) (lf 14093884496544902398014) (lf 9297870665461944008728)) (node (node (lf 1482805) (lf 107761669537806) (lf 1482805) (lf 1482805)) (lf 16711885001) (lf 3195187) (lf 7822230220953321111580)))) (node (node (node (node (lf 13221798021) (lf 9298077833243826683932) (lf 13221798021) (lf 13221798021)) (node (lf 1515577) (lf 1605700) (lf 1515577) (lf 1515577)) (lf 6241869853) (lf 3162439)) (node (node (lf 927837191354318991) (lf 7527091331768779194412) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8523341855) (lf 137454926381166) (lf 8523341855) (lf 8523341855)) (lf 8255299691) (lf 3441021)) (node (node (lf 1279055281468424204) (lf 981883683269722164) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 8560262142083443769540) (lf 136356019486902) (lf 1135017070347386952)) (node (node (lf 1342130966965370890) (lf 963886876946251860) (lf 1342130966965370890) (lf 1342130966965370890)) (lf 1098999269854716100) (lf 3211529) (lf 8043600154838469885976))) (node (node (node (lf 756688309946753156) (lf 8043591150937750011934) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16711622837) (lf 134156391448686) (lf 16711622837) (lf 16711622837)) (lf 16980353181) (lf 3391829)) (node (node (lf 10335994003) (lf 954857687458938924) (lf 10335994003) (lf 10335994003)) (lf 1515697) (lf 1957999) (lf 963877532842246168)) (node (node (lf 105014032031895) (lf 9298077847537477845046) (lf 105014032031895) (lf 105014032031895)) (lf 14832738445) (lf 1121530463204868280) (lf 119859854688346)) (node (node (lf 16040468655) (lf 107761266884616) (lf 16040468655) (lf 16040468655)) (lf 135804250415255) (lf 3522841) (lf 9298077831044803428376))) (node (node (node (lf 24740957921293) (lf 7822194198753371848744) (lf 24740957921293) (lf 24740957921293)) (node (lf 137451705688218) (lf 90170288537626) (lf 137451705688218) (lf 137451705688218)) (lf 14966972575) (lf 3228003)) (node (node (lf 963870386419851410) (lf 7527091336166825705524) (lf 963870386419851410) (lf 963870386419851410)) (lf 1630279) (lf 16175194289) (lf 900827139132686376)) (node (node (lf 99517413531813) (lf 7896125300132025040954) (lf 99517413531813) (lf 99517413531813)) (lf 1071978771065200782) (lf 1711436586065559612) (lf 6715317487938654404632)) (node (node (lf 11879702673) (lf 9076491715581447454732) (lf 11879702673) (lf 11879702673)) (lf 8120901717) (lf 3195173) (lf 6715326497336932417564))) (node (node (node (lf 7527046286980775231620) (lf 8043744278822639026216) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12685058221) (lf 130855037943876) (lf 12685058221) (lf 12685058221)) (lf 1990851) (lf 3252619)) (node (node (lf 50031738740763) (lf 7822338320538517733428) (lf 50031738740763) (lf 50031738740763)) (lf 57729259986953) (lf 1135043461982863572) (lf 878304193998700596)) (node (node (lf 11879653513) (lf 9298140907827865796680) (lf 11879653513) (lf 11879653513)) (lf 16174948557) (lf 3187075) (lf 7822194189957278826520)) (node (node (lf 134702591025317) (lf 134149948997646) (lf 134702591025317) (lf 134702591025317)) (lf 6241869851) (lf 3326259) (lf 810733703289798684))))) (node (node (node (node (node (lf 1204357) (lf 819740902544556060) (lf 1204357) (lf 1204357)) (node (lf 1499191) (lf 1228822) (lf 1499191) (lf 1499191)) (lf 138003542139035) (lf 3350935)) (node (node (lf 43433863553039) (lf 6862999537914772619308) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091037) (lf 127556637229126) (lf 16980091037) (lf 16980091037)) (lf 1621357445551554600) (lf 3449251)) (node (node (lf 120409073885339) (lf 7822347327737772490804) (lf 120409073885339) (lf 120409073885339)) (lf 119310502125765) (lf 2023543) (lf 900827140072210486)) (node (node (lf 8560118009301034107016) (lf 9298113888429124780108) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6107619413) (lf 3260675) (lf 6715425574329711493144))) (node (node (node (lf 40134926016521) (lf 954848891365916700) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825639465) (lf 137452107808836) (lf 3825639465) (lf 3825639465)) (lf 6241755165) (lf 3457353)) (node (node (lf 26939175837705) (lf 837764097147093036) (lf 26939175837705) (lf 26939175837705)) (lf 12819292319) (lf 16846282987) (lf 3408255)) (node (node (lf 121506572230797) (lf 7896044233139708969014) (lf 121506572230797) (lf 121506572230797)) (lf 8560262142083443753096) (lf 13872496543862660726840) (lf 1135019269370642508)) (node (node (lf 11879686285) (lf 1135024762298269782) (lf 11879686285) (lf 11879686285)) (lf 1761367) (lf 3440913) (lf 8043618169236979400728))) (node (node (node (lf 1006739467) (lf 9297978755151535980574) (lf 1006739467) (lf 1006739467)) (node (lf 516155) (lf 107762206408726) (lf 516155) (lf 516155)) (lf 6376087583) (lf 3359067)) (node (node (lf 47832447049751) (lf 8043591159733843034158) (lf 47832447049751) (lf 47832447049751)) (lf 46734412161093) (lf 132507191861423) (lf 981891931620196380)) (node (node (lf 122608365592727) (lf 9298113876334496874550) (lf 122608365592727) (lf 122608365592727)) (lf 12322920488879407095878) (lf 13946306040904549089338) (lf 7822104113566684741648)) (node (node (lf 1071961176731410574) (lf 137448081276936) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 1108007568621101254) (lf 3440925) (lf 7896161310237346398232))) (node (node (node (lf 112709673787531) (lf 8043591156435308150824) (lf 112709673787531) (lf 112709673787531)) (node (lf 8389107771) (lf 127553684439066) (lf 8389107771) (lf 8389107771)) (lf 1585318752055656528) (lf 3211625)) (node (node (lf 1261056277933662216) (lf 819754096684089396) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 179226167328839) (lf 16846348531) (lf 878300894926897196)) (node (node (lf 12282355881) (lf 9298113878533520130106) (lf 12282355881) (lf 12282355881)) (lf 5436465169) (lf 16980549821) (lf 9297861658262689251352)) (node (node (lf 11879653521) (lf 130851279847436) (lf 11879653521) (lf 11879653521)) (lf 14564384981) (lf 3244331) (lf 7379472334386467536924)))) (node (node (node (node (lf 1597587) (lf 7822320292945868685340) (lf 1597587) (lf 1597587)) (node (lf 12416639127) (lf 1261594) (lf 12416639127) (lf 12416639127)) (lf 1126021967399051418) (lf 3522881)) (node (node (lf 113810124972175) (lf 7822230229749414133804) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228341807) (lf 137452242026566) (lf 4228341807) (lf 4228341807)) (lf 132506789159081) (lf 3187075)) (node (node (lf 120409073901723) (lf 8043735278220454035508) (lf 120409073901723) (lf 120409073901723)) (lf 114912455614601) (lf 1684412239320891446) (lf 918841538850160698)) (node (node (lf 7181017099) (lf 1135019264740130892) (lf 7181017099) (lf 7181017099)) (lf 1744981) (lf 3326211) (lf 7896017195049270280216))) (node (node (node (lf 1188989886728962057) (lf 6420241643651337650206) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8120639513) (lf 1900648) (lf 8120639513) (lf 8120639513)) (lf 16980353243) (lf 3539279)) (node (node (lf 10035389090457605750792) (lf 900814491930394668) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 466993) (lf 16980517037) (lf 3539327)) (node (node (lf 120958896808076) (lf 7896107283534492270646) (lf 120958896808076) (lf 120958896808076)) (lf 12249052440094493409292) (lf 136905775325369) (lf 981901280086278228)) (node (node (lf 12684992653) (lf 1114120) (lf 12684992653) (lf 12684992653)) (lf 7986667591) (lf 3277079) (lf 8043681219631762702360))) (node (node (node (lf 122891) (lf 7896161313535881281566) (lf 122891) (lf 122891)) (node (lf 8254873627) (lf 9076689879462610255894) (lf 8254873627) (lf 8254873627)) (lf 8523604047) (lf 3440993)) (node (node (lf 118208171548823) (lf 8043735274921919152174) (lf 118208171548823) (lf 118208171548823)) (lf 117111747322053) (lf 131407344681134) (lf 918841536971112478)) (node (node (lf 999903581552459918) (lf 963870384271835190) (lf 999903581552459918) (lf 999903581552459918)) (lf 114912858267791) (lf 1135045111048913082) (lf 7527091316375616405520)) (node (node (lf 7583703087) (lf 107761535320076) (lf 7583703087) (lf 7583703087)) (lf 1108007568553853078) (lf 3359007) (lf 8043744270026546003992))) (node (node (node (lf 112710479126669) (lf 8043681228427855724584) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094009373) (lf 8560172045895129923620) (lf 4094009373) (lf 4094009373)) (lf 1810649) (lf 3285391)) (node (node (lf 118759605084296) (lf 7896044232040197341236) (lf 118759605084296) (lf 118759605084296)) (lf 117661570228418) (lf 1675405039931916340) (lf 954870334929666092)) (node (node (lf 1491118) (lf 963872583295090746) (lf 1491118) (lf 1491118)) (lf 5436416017) (lf 69827243728991) (lf 7600770210677578252312)) (node (node (lf 20535754804) (lf 1163278) (lf 20535754804) (lf 20535754804)) (lf 14564368585) (lf 3359023) (lf 6862999529118679597084)))) (node (node (node (node (lf 13221568645) (lf 7822338307344378200092) (lf 13221568645) (lf 13221568645)) (node (lf 135802505322647) (lf 1343524) (lf 135802505322647) (lf 135802505322647)) (lf 6241869909) (lf 3260741)) (node (node (lf 783713206245908618) (lf 9150395803058917769260) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8523341879) (lf 137454523727976) (lf 8523341879) (lf 8523341879)) (lf 131957033337000) (lf 3375485)) (node (node (lf 8043618172539944263818) (lf 9298122882434240004148) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 128107668906181) (lf 136905775308983) (lf 954873085252239432)) (node (node (lf 1342130966965370924) (lf 1135020364251758670) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 12544308438262711230532) (lf 3514795) (lf 7527091320773662916632))) (node (node (node (lf 110511187435657) (lf 6715425577628246376478) (lf 110511187435657) (lf 110511187435657)) (node (lf 16711622839) (lf 2048122) (lf 16711622839) (lf 16711622839)) (lf 14832803997) (lf 3277139)) (node (node (lf 936845489248256136) (lf 7896161321232462676012) (lf 936845489248256136) (lf 936845489248256136)) (lf 1564849) (lf 131957100478636) (lf 963877532305375248)) (node (node (lf 10551960982613777399822) (lf 7600977392753112088630) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 14832738501) (lf 1121531563521933496) (lf 1135024766928781398)) (node (node (lf 7449468943) (lf 7231862342004387381256) (lf 7449468943) (lf 7449468943)) (lf 103367511432038939215052822) (lf 3424537) (lf 7822338305145354944536))) (node (node (node (lf 10403045515) (lf 981871588641816606) (lf 10403045515) (lf 10403045515)) (node (lf 104466222637210) (lf 134150485868566) (lf 104466222637210) (lf 104466222637210)) (lf 14967070879) (lf 3539297)) (node (node (lf 963857191877664914) (lf 9298140893534214635566) (lf 963857191877664914) (lf 963857191877664914)) (lf 918844288368394372) (lf 1657386792259289136) (lf 1135014319085289502)) (node (node (lf 160531650773029) (lf 7822320309438543102010) (lf 160531650773029) (lf 160531650773029)) (lf 131406606491791) (lf 68727732084829) (lf 9298122862643030704144)) (node (node (lf 7583703057) (lf 82472767504396) (lf 7583703057) (lf 7583703057)) (lf 8120901719) (lf 3490079) (lf 981868290106933272))) (node (node (node (lf 7526974222789667537028) (lf 8043699242826365239336) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12685107373) (lf 137449960325156) (lf 12685107373) (lf 12685107373)) (lf 2900074) (lf 3506545)) (node (node (lf 50031738724379) (lf 8043681235024925491252) (lf 50031738724379) (lf 50031738724379)) (lf 40136939708425) (lf 139104933028053) (lf 963877534318641198)) (node (node (lf 12416524453) (lf 9298113886230101524552) (lf 12416524453) (lf 12416524453)) (lf 16174948559) (lf 14093884496544365527102) (lf 6641602569237720039448)) (node (node (lf 4094074917) (lf 108861181181966) (lf 4094074917) (lf 4094074917)) (lf 14564270233) (lf 3227955) (lf 7896017197248293535772)))) (node (node (node (node (lf 882795696314450053) (lf 918820094346887196) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 3825655861) (lf 127556503011396) (lf 3825655861) (lf 3825655861)) (lf 6241820749) (lf 3211591)) (node (node (lf 927837191354310794) (lf 7822239236948668891180) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12819325111) (lf 135256305746036) (lf 12819325111) (lf 12819325111)) (lf 909419) (lf 3506557)) (node (node (lf 1279072875734867994) (lf 1135006070600597556) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 7969930299079227113608) (lf 135805928128694) (lf 109964250038344)) (node (node (lf 1417261) (lf 9298140914424935563348) (lf 1417261) (lf 1417261)) (lf 120960776315076) (lf 3326217) (lf 9297978751853001097240))) (node (node (node (lf 900803498022609028) (lf 7379517371482252951582) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12416524441) (lf 137454926381166) (lf 12416524441) (lf 12416524441)) (lf 1826911) (lf 3424597)) (node (node (lf 1237015) (lf 8043744281021662281772) (lf 1237015) (lf 1237015)) (lf 104466222612656) (lf 69826572574799) (lf 1135014318682636312)) (node (node (lf 122606218076311) (lf 918834387998048310) (lf 122606218076311) (lf 122606218076311)) (lf 990906280989720716) (lf 2056315) (lf 138551552360572)) (node (node (lf 12819226767) (lf 127552476479496) (lf 12819226767) (lf 12819226767)) (lf 135804653068487) (lf 3244315) (lf 918817895323631640))) (node (node (node (lf 42333143965709) (lf 7895981175048344272936) (lf 42333143965709) (lf 42333143965709)) (node (lf 1548349) (lf 9224110711864247484442) (lf 1548349) (lf 1548349)) (lf 778333) (lf 3260771)) (node (node (lf 1253401) (lf 7600878312461798129716) (lf 1253401) (lf 1253401)) (lf 47834058006599) (lf 16175145169) (lf 918841537642201128)) (node (node (lf 98967590600869) (lf 9298077849736501100602) (lf 98967590600869) (lf 98967590600869)) (lf 1712209) (lf 1711436585662906428) (lf 7379400274593406222360)) (node (node (lf 16174686383) (lf 9224065668171392303116) (lf 16174686383) (lf 16174686383)) (lf 5973385241) (lf 3227941) (lf 7526983236581629083676))) (node (node (node (lf 7527046286980976582788) (lf 6641611587432091074604) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12685058205) (lf 134153572876356) (lf 12685058205) (lf 12685058205)) (lf 16242262210) (lf 3277175)) (node (node (lf 50031738707979) (lf 7896125296833490157620) (lf 50031738707979) (lf 50031738707979)) (lf 44535120437257) (lf 1135043461982863540) (lf 900827139937992756)) (node (node (lf 15637815465) (lf 981894678385999944) (lf 15637815465) (lf 15637815465)) (lf 14027432081) (lf 3195139) (lf 7895981166252251250712)) (node (node (lf 134702859460773) (lf 135249460641806) (lf 134702859460773) (lf 134702859460773)) (lf 8255168603) (lf 3424565) (lf 6863008536317934354460))))) (node (node (node (node (node (lf 1597573) (lf 7379535384781250838556) (lf 1597573) (lf 1597573)) (node (lf 4228309015) (lf 134150485868566) (lf 4228309015) (lf 4228309015)) (lf 138003676356763) (lf 3375425)) (node (node (lf 43433863667727) (lf 7379508371979579588652) (lf 43433863667727) (lf 43433863667727)) (node (lf 9298010295745849426076) (lf 130855172161606) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1621361843598065704) (lf 3473785)) (node (node (lf 102815008776339) (lf 7896134304032744914996) (lf 102815008776339) (lf 102815008776339)) (lf 128106595147973) (lf 69827109511255) (lf 963877534855512118)) (node (node (lf 3959808045) (lf 954875279644983372) (lf 3959808045) (lf 3959808045)) (lf 22683500628) (lf 3285391) (lf 6862999526919656341528))) (node (node (node (lf 40134926082057) (lf 9298122869240100470812) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825639449) (lf 1622086) (lf 3825639449) (lf 3825639449)) (lf 8389369885) (lf 3457357)) (node (node (lf 44531361882121) (lf 7822320301741961707564) (lf 44531361882121) (lf 44531361882121)) (lf 12819226783) (lf 16980517099) (lf 3441023)) (node (node (lf 121508719730843) (lf 8043618185729653817398) (lf 121508719730843) (lf 121508719730843)) (lf 1679437) (lf 136905775554793) (lf 112163273293900)) (node (node (lf 103915460010125) (lf 1135026961321525338) (lf 103915460010125) (lf 103915460010125)) (lf 5973401671) (lf 3457297) (lf 7527172385566955733016))) (node (node (node (lf 1812045835) (lf 8043618172535514284062) (lf 1812045835) (lf 1812045835)) (node (lf 8254906427) (lf 9076680872263355498518) (lf 8254906427) (lf 8254906427)) (lf 6376054863) (lf 3318163)) (node (node (lf 1252047977422454807) (lf 7822257252446690033710) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 178125984563269) (lf 131957436268750) (lf 878294296917508126)) (node (node (lf 855771350710796430) (lf 954863185017077814) (lf 855771350710796430) (lf 855771350710796430)) (lf 12322920488879407095822) (lf 139105067229403) (lf 6641602564839673528336)) (node (node (lf 3288719405) (lf 7231763265011608305676) (lf 3288719405) (lf 3288719405)) (lf 999917878962077846) (lf 3473693) (lf 8043735262827291246616))) (node (node (node (lf 86321394720901) (lf 6863008542915004121128) (lf 86321394720901) (lf 86321394720901)) (node (lf 4094074925) (lf 137449289236506) (lf 4094074925) (lf 4094074925)) (lf 1827037) (lf 3260777)) (node (node (lf 101165338640520) (lf 7379535397975390371892) (lf 101165338640520) (lf 101165338640520)) (lf 118211393167559) (lf 137455464251635) (lf 878304193461829676)) (node (node (lf 12215238824) (lf 954865384040333370) (lf 12215238824) (lf 12215238824)) (lf 5436448841) (lf 16980353213) (lf 6420178589958019465240)) (node (node (lf 16174686377) (lf 134149814779916) (lf 16174686377) (lf 16174686377)) (lf 14564384969) (lf 3260715) (lf 7527046286976412385308)))) (node (node (node (node (lf 106662426919044) (lf 7896107269240841109532) (lf 106662426919044) (lf 106662426919044)) (node (lf 16577405111) (lf 134150754304026) (lf 16577405111) (lf 16577405111)) (lf 137453719216282) (lf 3547567)) (node (node (lf 113811198713999) (lf 7896017206044386557996) (lf 113811198713999) (lf 113811198713999)) (node (lf 4228341791) (lf 130857453863016) (lf 4228341791) (lf 4228341791)) (lf 136904835670185) (lf 3219847)) (node (node (lf 6862900449933387776138) (lf 9298113875234985246772) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 128107668906183) (lf 1684415537855774774) (lf 954870335869190202)) (node (node (lf 7181033483) (lf 7896161339924160348238) (lf 7181033483) (lf 7181033483)) (lf 5973385285) (lf 3350935) (lf 9297969744653746339864))) (node (node (node (lf 110510650499205) (lf 6641602572536254922782) (lf 110510650499205) (lf 110510650499205)) (node (lf 12416639157) (lf 1949806) (lf 12416639157) (lf 12416639157)) (lf 14832853149) (lf 3162451)) (node (node (lf 10035389090457605734408) (lf 7822338316140471222316) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1441185969646010416) (lf 16174915757) (lf 878285499884830736)) (node (node (lf 1302559) (lf 8043681236124437119030) (lf 1302559) (lf 1302559)) (lf 12249052440094493409292) (lf 136905641238745) (lf 1135023667417153620)) (node (node (lf 846773498580074636) (lf 127552476479496) (lf 846773498580074636) (lf 846773498580074636)) (lf 5839052823) (lf 3293463) (lf 9298059816646293913624))) (node (node (node (lf 221195) (lf 9298113863140357341214) (lf 221195) (lf 221195)) (node (lf 8254873627) (lf 9224263832052555104278) (lf 8254873627) (lf 8254873627)) (lf 8523603999) (lf 3473761)) (node (node (lf 100615985488019) (lf 9298113871936450363438) (lf 100615985488019) (lf 100615985488019)) (lf 112713432342661) (lf 1974385) (lf 954870333990141982)) (node (node (lf 999903581552427150) (lf 9298140897932261146678) (lf 999903581552427150) (lf 999903581552427150)) (lf 131406606491847) (lf 1135045110511911098) (lf 7822320286348798918672)) (node (node (lf 3288703017) (lf 1146892) (lf 3288703017) (lf 3288703017)) (lf 1777753) (lf 3408159) (lf 9298122867041077215256))) (node (node (node (lf 112711552868493) (lf 7600977385056530694184) (lf 112711552868493) (lf 112711552868493)) (node (lf 8389107757) (lf 108862657576996) (lf 8389107757) (lf 8389107757)) (lf 1810641) (lf 3342703)) (node (node (lf 1269787) (lf 8043618184630142189620) (lf 1269787) (lf 1269787)) (lf 1646665) (lf 139104933028083) (lf 981891932693938220)) (node (node (lf 1384489) (lf 981886981804605498) (lf 1384489) (lf 1384489)) (lf 7583965201) (lf 69827243663455) (lf 7822131139562495524888)) (node (node (lf 20535787572) (lf 82472901722126) (lf 20535787572) (lf 20535787572)) (lf 16711885013) (lf 3522863) (lf 7379508363183486566428)))) (node (node (node (node (lf 11074117765) (lf 7896125283639350624284) (lf 11074117765) (lf 11074117765)) (node (lf 16577388695) (lf 134151425392676) (lf 16577388695) (lf 16577388695)) (lf 6241869901) (lf 3293509)) (node (node (lf 927828394321764490) (lf 810742499382820908) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4228243487) (lf 134156391448686) (lf 4228243487) (lf 4228243487)) (lf 136355079848104) (lf 3391869)) (node (node (lf 8043618171440365453450) (lf 963869284760207412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 128106595131529) (lf 136356019716310) (lf 963880284506996808)) (node (node (lf 1342130966160048138) (lf 8043744303011894837332) (lf 1342130966160048138) (lf 1342130966160048138)) (lf 134704738771141) (lf 3547567) (lf 7600878297068635340824))) (node (node (node (lf 110512261177481) (lf 6862999530218191224862) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416622761) (lf 135255500439656) (lf 12416622761) (lf 12416622761)) (lf 16980353229) (lf 3293523)) (node (node (lf 936845489248239752) (lf 8043735273822407524396) (lf 936845489248239752) (lf 936845489248239752)) (lf 1548473) (lf 138554170245292) (lf 900827138058944536)) (node (node (lf 10551960982613777367054) (lf 7822338321638029361206) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 121509793800333) (lf 1121531563521802424) (lf 117660831432790)) (node (node (lf 11142328850567662002190) (lf 7305649318299359805448) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 135804250415303) (lf 3473689) (lf 7896125281440327368728))) (node (node (node (lf 84671925944459) (lf 1134993975972691998) (lf 84671925944459) (lf 84671925944459)) (node (lf 137451705696443) (lf 135249997512726) (lf 137451705696443) (lf 137451705696443)) (lf 14967038159) (lf 3162467)) (node (node (lf 963870386017198226) (lf 6863008549512073887796) (lf 963870386017198226) (lf 963870386017198226)) (lf 954873085387358340) (lf 16175194345) (lf 878297596123529256)) (node (node (lf 160532187643941) (lf 7896107285733515526202) (lf 160532187643941) (lf 160532187643941)) (lf 1071978771065200838) (lf 1711436586065756252) (lf 5829873772398985314328)) (node (node (lf 11879702701) (lf 9076473701182937939980) (lf 11879702701) (lf 11879702701)) (lf 5973401625) (lf 3522847) (lf 1134990677437808664))) (node (node (node (lf 7527046280383705464964) (lf 7896161319033439420456) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12685107357) (lf 108864805060676) (lf 12685107357) (lf 12685107357)) (lf 1990891) (lf 3277173)) (node (node (lf 32437673615371) (lf 9298059832039456702516) (lf 32437673615371) (lf 32437673615371)) (lf 44535120453641) (lf 139104933028021) (lf 981891932828155950)) (node (node (lf 11342749833) (lf 954873080621727816) (lf 11342749833) (lf 11342749833)) (lf 14027448465) (lf 14093884494345342271550) (lf 7379472332187444281368)) (node (node (lf 7852171301) (lf 127552879132686) (lf 7852171301) (lf 7852171301)) (lf 16711884953) (lf 3277107) (lf 8043591149838238384156)))) (node (node (node (node (lf 1122313) (lf 7896161312436369653788) (lf 1122313) (lf 1122313)) (node (lf 3825655849) (lf 130855037943876) (lf 3825655849) (lf 3825655849)) (lf 8389369941) (lf 3227975)) (node (node (lf 1187857) (lf 8043600165833586163756) (lf 1187857) (lf 1187857)) (node (lf 12819325103) (lf 137455329034356) (lf 12819325103) (lf 12819325103)) (lf 1007723) (lf 3539325)) (node (node (lf 10478164998020038606860) (lf 7379535399074901999670) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 8560226109437932765320) (lf 2039929) (lf 954875284275494988)) (node (node (lf 3020201997) (lf 981901275455766612) (lf 3020201997) (lf 3020201997)) (lf 134155184308437) (lf 3178765) (lf 7527109335172172431384))) (node (node (node (lf 900812294115631236) (lf 7527091324072197799966) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16711622825) (lf 137455329034356) (lf 16711622825) (lf 16711622825)) (lf 6376087639) (lf 3539285)) (node (node (lf 30238650343447) (lf 9298122878036193493036) (lf 30238650343447) (lf 30238650343447)) (lf 1614019) (lf 69826572574767) (lf 900827138327379996)) (node (node (lf 105014032031887) (lf 7822347328837284118582) (lf 105014032031887) (lf 105014032031887)) (lf 1695823) (lf 69827377979483) (lf 5829855753602429288464)) (node (node (lf 16040583343) (lf 130851011411976) (lf 16040583343) (lf 16040583343)) (lf 122609976533143) (lf 3277083) (lf 7822347312344609701912))) (node (node (node (lf 42334217707533) (lf 7527055300772736909352) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094124085) (lf 107762474844186) (lf 4094124085) (lf 4094124085)) (lf 778329) (lf 3309923)) (node (node (lf 1261056275853262856) (lf 7822239241346715402292) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 1468220762757857351) (lf 1085498367650955440) (lf 954870334661230632)) (node (node (lf 94569275629700) (lf 918836587021303866) (lf 94569275629700) (lf 94569275629700)) (lf 5436465229) (lf 16980599029) (lf 7526974227183351070744)) (node (node (lf 11879686313) (lf 107761535320076) (lf 11879686313) (lf 11879686313)) (lf 8120901705) (lf 3260709) (lf 711654511487467548))) (node (node (node (lf 1171471) (lf 6862972516317008347180) (lf 1171471) (lf 1171471)) (node (lf 16980091061) (lf 135253084520516) (lf 16980091061) (lf 16980091061)) (lf 1908841) (lf 3309943)) (node (node (lf 10404369013426501148682) (lf 8043699249423435006004) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 57729259970569) (lf 1117027414004367540) (lf 918841538447507508)) (node (node (lf 12416524425) (lf 1135017065716875336) (lf 12416524425) (lf 12416524425)) (lf 16174948553) (lf 3219847) (lf 7600842268271616311320)) (node (node (lf 103366442524836) (lf 137448483930126) (lf 103366442524836) (lf 103366442524836)) (lf 6376087579) (lf 3359031) (lf 7379517370382741323804))))))
set_option maxRecDepth 524288 in
private def p18555 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15d25cbc2fb05c52e560b7816a972719ec23a4b9185aa0b64177838d05c62e3e2f28386971b16242fc81ec971704e404a4b8982da05a409f8b87846208625c1c251170507ee0fd817502c12e161be80b49707094c15e4b8188760a140964b7f83762df60b98168866f0cdc16c4b5183e607ba5a1c1f309fd2ce617a82e294270e4c5094b0f82e2055257bc1c102d12b0e0b6816b036205bc2c181968b4302842c085a100c505660f68ac302b12b960298019057e003a3bfc2bf160d1a8e124867983de06640f9819d02c5196632c86790a191a3e1c983868d1b1654355468580360b6233dc637070d19de00d81628ce715f4336caab05c519961c38acf0595198e338864a8cbf0a5457b465385222c3a02dc36d00b5111620d84448c8f0f7459c460f88422d0a042c0850efd0cbe20e832e8c0b08dc57245ef8c1e17ba2e5c60f0b95175632985d48003181400045fb8c0a17ea2cec6050b3916be32385ae8c4f19cc31346438d0a190a31ec6850c79180634286008c8b1a8c32246558cda19da2dfc66d0b7d168633d85a08c9f1a3c332459b8d1e166a326c68d0cc511d632f847488cb1954232464b8c9e1192324c64d08c9182e32584648b1b192423242af8c160aba000c58d000117ae15f85ea85af006c16b4b4b84d62d2a582c41b16a11a0e15f8b0485ab0afc16a42d3857e0b4a16cc2bf05b10b4615f82d085d70b0417542e985820ba218bc2bf062d179e0f885e70331183615784650d061832303c607055d2dee157860f0c1917de0f8819b0bcf179c2fb4b798272025a5bbc35305d92dd605c81391639198602a86608bdb1a8c2f645db9556176a348c20503e1126e24d856b0d212dce55585f296e315fc1704b6f87660b925b6c5210a1919f6336867c954f15ac200896e8d2315145538690955f0ebc5574b6b817204e406d4b6987662aba5b3c20515792d961d6865d8cba0e2a330c139013902be330847480b7008c0e8805b015d2d8e0f080b286430e0c0f480b4863f0c7c238832096c30de4215847296bf0e040594b5d89f22d6e219856896b309c42ad4b5789ca2b8a18bc015062d2d561f3845706e611ca5a9c4a109990cbe1628367065d2d4613180f502392d3e1eb80c101c12d3602e842502412d2e20f84eb0ab92d2611683e30b4f11942d380e0968f0fac0744b4582ca254a59cc421166902ae0ea836f015521262138b391092157242ac42704e2157408e88498d3a172632985c89053138423e47df909220a440580fb0fbd212642a884901e625ba2ebc4a30a99165e2cb85d690ab03d407888548a9f128c2a74b4387b608b45a0c0e5167f170c08e4b2d80aa2cb259ec0b91677014c0074609855e038c30485b58d0a16d22d2c609055d02be07280af0b6a1a142d2468b8d16082c301c5970c0517fe35185fe888b03cc22286518ca2047a344c6890b73194c2dc44d5839a135259cc27102412cde23285a78b6a1a1432645938b26169a2e6c6a30b992c86590863c966b0394599c5c30241143e2878b318be619e63478678862f0c5c16a4aad964a055a2d4c5970b511a6655684748caf195c23a45c38b861a642d946718b2619c2312c6730c492cbe00b800e965b02e40074b2b9572186a594c2cd07392c9e0ea836f09a91a5e34c8696964b178430bc6470c2d2c8e25d81c496431a1434d45bb8b2e16ea308c4750c221a3432b4b1f84962b2a58ec055023118d61c58585800218d43368584963704e40884579800200b42bc85998d1a166258cc055001d2c5e245853a962b0abc29285910c110bb616082ec962719440904b1180a601da31dc4650c760e52587c4150a862c2e2328b0b0ae52c36232857716172bcc32446a18d421a8c34a4b0984ee1d9e14e82bc810b02140418766960f138c23e411587da0e7a089c1150012044a582c42908560b623bfc76d01021dfa581c2bf05ad2bd657a82ae9603056c0c24aff8582003a57ec05300e52bee57985c08d07165c32a45918b221a0a328c4650b861a64325463b8c961a6431d45958b2a19442324af988d20d6257bc21d0a160abc2bb8af58c0e2bce35186a08b571a3c2d54af187e614e22dec67b0b792bbe25184b695db123c29d4aeb894612d2574c1df04f6056c0d745fd8d0a17f2573c4e508f92b9613d81df05792b8e251847c95c306fc2664adf853a09522f3c66d0bcd2b76224857695b7189c33985c695b311342bb4ac78d32170a320c6a30c8118ae351862a8cb3196423a45ad8cda16b2310c6470c4117ae0288ac68b1f163c2f54ad78b1217a22d1c68f0b45161e2fb858715ab16140004ad3802a003a30ec3ad05ca0e2c2f2c61d0d1e18c22bdc6110af617762bc80008b0717940aa85830bb9178e2c785e295a312745514acf957218ba55ac001156a056231bc6470c6d197632e8474959b11d41c4865d8cba19b431a4acb871607c4564c6370c8e17e255ec475157a07c2563c019001d2b1632e8474958717c42ecc68d0bb12b0655f8abd08e92afe0fb81ee8b3f1a342cf4abd8cba2aee33685f68b0316040004ab98d1a184255bc24903e1162e23a865f0b13162c2c48000956b17643468578956701440074ab1809e066a557c2e50aff18742bf857d8afa0002556c65915571a3c30e4aa388ea2a8c0cd4aa98cf61792553c5830cb7196c23a4aa588ea2a8e2f2867b0cb5) (ReplayFast.packedGroup 6 0x332e1b08cca80b70f8402d484984e2212266bc37119e50a4e1498cd689a708c426941038012040a681c0450af934062528ae69877089c61d4c2580223092676c4f719d933a611f8ce899c30f8c6704559884e1562291c3e30a45032e11980ca985b12846164cff89ca14725acc42716b12c5e11f8b1681a30a940684aed87e62bb2617c241185d31f615f8c7c97830fa45e04c37870630da619c241186533f61c98b8f97960eb45c74cfb85fe0b2267cc23d01d133de26b849299eb07f40ae4cf386e60b52208c0051605103e2088467081d33c610b816c99df0f7c240852499db09fc11d8ceb8ad211b429d4ce987de2c5a673c2790a9215a2672c0170356057a671c2bb057207fa2ffc29907ae030c28580e3041617fc2d84ce1845a149266fc3c305d5337659b80e28c130f8c116860899b7109c2ae44c5898a0d6a593c63d0729198e1b78663164d20a625088288fef03c43fb4cd98942135c2644cd7817e08841054cd5894e11f20e9c22903a530a61138646962b08b41f18b148b4b113c61441d38042074c2d280e4983b08b41f18c1d0a49334e17482ed05de0e9463d4a179426285a668c19f02a9320e6618c82999f11441e34ba585e62e92666c23907e203b2068c0d108b2052a665c3d3088e1192020c0b3008202d2664c04b0001331e0278000998b085c6344cc385d60dcc1764cc184f607fa65fc28303ae06ba65ec4a309c6157c2a842d3802a0b4a625c1ab194e0ce425a8c4b096d2c6e0028003163532ee24e8474866f006419b4103800a040c03d4cb9860a2c0a65bc3b1159532d629384fc9967047409985cd0b8116962da85a49963113c14d81348ab309c42ac4caf851a0aba656c58703e132ae11b822f02d532a623b827b04fe12da653c0170356058a652c4010715328e087842f0259134e1178160879b07541b784d287970f3423483ca9943020414b81368a4708b42914c9f87da0f941754c9d88ce11bc1ad41a78352068c15e41a18342069c15e4c9b872631ee1c38acf959e0b225aec34d06a20b5c239830505d50b9e13f8b5c85af0b041738c7b17e610c416b4c9998d62f2426f4c9785d20bb41f38324992b07746238c6b05d1324e63584df070600fa648c5990055323e108816c991b0ebc1c34c8b82ee004c5e38161181632260b58c87854608bc5ea4c85846605aa641c32505d532060bc8c7f846a05aa63ec3f307de0b5a63dcb5508ae0b5c1f2847298b7114462d4c7986fa02da63bc45917dd31d65fe8558887310e40964c73886a04b2638c163046e057a637c2ff058d31b6050802a98d70dfc26f4c65802605dc6324c69838205b2633c43108e531960af827b02c1318e0bc816a98c300cc0764c5f8a3214741f4853a98bb08f4069403987ea00e233ec18302d1199e33e866698b70f9c5b04c5988560cf2082c277020a04aa62bc2a501a211640a74c5583be09d415e4c5382f2125a628c639070d313e19382ca989b01340004c4b803609fc2558b5d05b1312625984b504fe10dc2b44c4786ea13140ee84de988b0bcc24282e10c4219a2621c4b7096631061bd84de9827127c6094bc18a2a2f0261fc3e90a7130f62528b0695db08fc5764c3b87ae0382065c0cb01d1026e04d809908b203441528055029530e61fb824101d930de0f480b6986b0f9c1fa80d698670fdc07444a9895211f2618c3c305d9170e2e180e0985f0fdc29d4bb986722ee2616c4d7098d078603d807503c202d20c0c18104b7083c0b5425984b20ac412d4c2b84fa0802556caad05912c2e227829b161530a614d85748fb7113c14d860c8eb71f6c060875a984f2bcc2ba4c25816200f2611c0ab0b26171a03ec1b100f91a1e33886869843006c0af424f849e066a60fc58f03312de602a8b78983b16443244c1b87260b2260ccac5182f2aec0f64b25964a0b2232ec3b10cb92af624f8abc982b0e341644c1384962af232cc2090cb1194602e86509817004c6054c1184da01843284c0f826630362cb8464981705dc0af4c0995ae2fda603c5fb157d2f6e5ed81ec980b128423e4c0380961622308c61105913006160847c97ff00bc05b4bfd8d2e182a2d0c0450b41179e12580490bcd2fee0bb816897f3128c5834bf78092065a5fac2350a710ab632586490b2616d405682ad01c92fce00d82d497e307140ec816a97df0a9c0a64039807208f40764bed813a025c5f5c1db016d2fa6192846b07912d9e0d8818716cd2f9e1d682e497cb05e45e3816b02c208bc151821897c70bbc1754be1827e06f404e4bdf81b6034c5eec3eb01d92f6e102816a96cf2d9c0b64bd985720aec1004bd7841207c25eac27b03ae0af25e9c4a5037e13225e8c521090d13e627184f90aa12f3e1f880e8979b034c1f583c497970eb41714bc986ea0ba25e3c17902d12bd657a8574978b0fe41c44ab3802e2aca348c38705de0e94175407d8d2205b203cc07d000601e25e1c34b175901060088040978308d429b4b25964a05525dfc30905d52ef61048abc97770dfc1f6831a9773006416a4bb78af60b1a5dac181176708340b54bb1894a1dfa0ddc1bb02fb05f40b44baf84122e725d6c30305d12eae18382e885bf0bbc16f4ba98b56032233dc67b0cfd2e9e18382ea974b1a641714ba387d214da5d0c3f907152e7e15f847c973b07dc0f64b9b85de0e345814b998d1a)) (q (ReplayFast.packedGroup 6 0x161e62784b681f70ec41048ad50c6a16b455d80c901f62f5a081c2090762341a03bc00d187900ae5f28077005628540818b950b0e127c24e8a3b19f628f22c3c00d172a161c23e865909c628cc6c88a348cb32e54518458788ee128c5198d91147e35bc10483b10cb1040e5ca807700560034250847d18ca1284519800d08fa040c2718d4d146a27b4125804d0b0d35366a68c3189ae30c267dc00d17f12f965f28d61197b35fc5174be580ee00ac6b0800d094211f45f284e709d234dc632c49f16852f9629e8a1516862e561c98d8d1ae119762af854a83af157c280407d893a2a6203bc1d70cba00ac05e800d000a05dc587849f093a26b45168a3517f201f403b48eb87262a720ebc65d1ac21264006847d093e075c5a1465d805623ac32e80bd161e28b232ec8eb005628cc5de8d731b2219741218a31146a0fe465e4b0f800a2f924e9c17902bd23ae69b8d608b7b13846d0459d809227220cdc58f0335075e1c981d689ff0934200804f0787160456a86350b7a2aec6bb43a390760802188c3931ae100ae0158311093e003423e84e514690c46015800d08fa138423a861714620e4c1d141038206162a186c49f1469040e25d807d809a28c46cf8c6480ef350c69f402b80560f0c05e80bb00ee126405e8dad135a02bc60985e3189a08144f6807d139e2e54668407d9b160c4467c830c80ef001450a81771359017e0f98d5109fd00ae1e184991aca05446d6802b03020c3c05e80bb1b4a11dc161824b00fa013402489ed139e362c67c8d851b4228c41d0839303ee23ac3fb810304ea095a015ca2d08ee1264002800902e20bfc05784750cae16742f18bdb0c2e19340158b0f03e633ec1638487013e017c0ce838d064e147c03b84ff13a536b66d28a3480fb16042c48aa900f91a461c986909b0b00140048cc11b0a07fa6d5c1b102d935966d58a150932092c562858b157601240f78d65139d36ae2518a349acb07cc65343c3878635946b043c381720f0a6d4c49f14b1369e30b8cfa96cf1274529419b96ce066a6d2c00d16ad368e1f7839c849f013c1274da18a4e334c27e843307392d0e51884e31469196660c8659071a2d0a6cfca2f06a627b26cec401049a35d602581311aea2b526cdc5bb0d592d0e28f8b429b330e4c33d4ac987622b245eb4d9789c2334a09bc1371b2b165c3564cd38a4e13fa632c39319a52fee54c835313f90c366c5800500120c4418641d7998e35c203ec5f900fa066a0bbcc6517f605dc605816b02c2075c1518d9399560af22c3c58717ad32265e3817902c232240af4d8786f2325a5eaccab17a930c61a981c109950f0e1e18cf11b0e30c422d8bee8d47196c0578aa90bf61a8a6c8c2091825363e28f84fc9b0f30c41e1809319e1347e1068d1e99bf189c2db43c3842e0f0c66f816b00720362327c64f090934c624e858a99f30ccc698430d816233e403a830d1b0d36362f185fb1a31362e1de8d8986a20bb26c3c12508e53616091807a9b070ef46c0c34f05d935fe24e8d3693b301244ec4d7d800235c26bdc24b03e135365bb8353038231a457b8d791a9a026a6bccb7706a607046348af7013600dc1744d7781fe03140f84d758b7e03fa33dc3b1041219ec5b64311876e0c426b9c521076219626b8c6390c321a426b7c3b1172535b65b38ab0861f0c3c6b5c3b705d535a6027857e9acf189c3254d6581de02ea6a5c04f1a95358e17982e28aff15fc1714d61941a357e05c8a049abb01240cf8ab48bcb0b8c2f28c8c93a70e4c4e94d5b8b761a7a6acc0470b11355e2fc81ee9aab012c2c54d53809a162a6a8c51f090d353e0b6823102d135360f2863097532ea42f94d4b84920662565c1831a91031e06380c9044203924dcc2f3137118c60b4816d0462061207bc631159616ac07b80c88a1f08242874d49842e05aa6a3c6390711351617a8b2b87262caa67cc0b1000a33e2170c2f505c10b9634c82e49a870e4c5184cf9984a33e401f4d4188ce11bc1ab4d359a6a00ea172c3af05c934fe2bd8cfa9a7b0a9c0a54d3b8b0a323269cc2f316570b2459582e3875e0b8a69bccc7015d34d607380e907ea00fa699c46708da0f1a698c33b08e51a4634882c8970b01cc5c2807a9a5f08ec29d4d2d893e27fa41dc27d04f620ec15c827d04f602d40394acf991a0bd45674d2b85e61842564cac9070d34a617a8aac9a4f12740574bb785ea2eda690c213170f06fc0b648ef998e188a41dc07b06fa01ca41bc16d170e05a23fbc29d1a411f6641b87f70fb203d441d47f781f61fda41bc7ed11de03cc41b431186220baa692c46f193a325a691c49d13f123a647482dd11cd31761068c5d02d5348614f816c9a3f05fc0b5444586c211123c2c8e1106a03043c247698ed220e405f878c9a3b08cc0744769818a030c3b44d1b80ea0a0403b4c17854e053a2efc34b09b2132a0d6c157182e177a0d2c1ad034a0af25edc5e30bf62f6a68cc1f717b5345e2f085f917b7055c0b78bda9a2b0bd41644d13875a2e4a688c3b905d500b606e802c9a1f0bcc1648b2b17950e8e1d183a517252f8e2ec85f1157d0e8e5f182c887430e8c23683a09a1b0ebc5d24d0b809e09242c38abe9a13092455f4d07849a10045654d05893e162a679c3af198e3142351c04f0d45304614e82188ca7109460845ff8886194a10fc21f0bfd) (ReplayFast.packedGroup 6 0x173c56385cd08e20d7423782850fc20974212811f00ba1d1c1c088870b1a0f7c2c8c89509ea0e7a292c0f101ea20bc4488455029908ae141827f06ce0dac074c88901cf12ac44940a3910a0a3c07882b704ba0ae40998135017a01fc07480e718662d1c23883cf07ea22544478887018a220c0518747006602cc42c80590456120c08f85c50b2214946dec507112d028e442828f01e20974040836d10fa182c563811f01461834115816510b136ee1b3860b158e047c02c805d01661d1a40ccdbb1b7a205420a88189b7b105c20e88209b771084212841b130536e605f822101c5194e078844b0ca52c6e58d8b2c9b6f0fdc12085369b6b142c2b94349888e0d2263ac419088614fc63a4db387c61652593c2dd01860ed21b7cb4b083e13ac593869a815b0dbc0564db1844e03926d7c4190ab92dde139829f0579026e1a9809b16ed36b600d816902d6319c521cc8702bd1a6634c8bca94170ddc6ba450f8a1e2f5a4dcca5503ee290a4dbc32715dd197e1bc865e936b26dc4dc89b4823709a408d4a039432280c07b8a0a84db098c1368269110921de43b841d10e53656122844f0492092c0998d950ae50d2e1a5847298130ce416c4a3f833e30220a4c149029922060fb8a3e906311041af8d2c905b0f5c305408f90620234047882c906320c40458880995f07346574da581ea2d02056c1d50159330e1768cc308a611ca06ac13901a905fe0bd817f057910ee21d828502550b561b8831305a936861f283c49b3f001c23e4963933a267c2a089629b3b006c0af8bf3095e12525f6c05502822fb259dc0111675366609c8b6b0467035411980ec973f128c5cf4d8d875e18d2697c4a30efd19b633685f29a530e4c694454b89ca152a345c68b0a4931f663e8aed060e34bc6334d8582ea05aa1e4c457079135f66bb816d054e0af26bbc16b03b205b26bac1e5016d35b60ad85009ac70f94219847282930a9406b814898cb09fc2b44a6398ca298a696c41701f10d2616e83489a0f05ec0dc816899e70df419e4cd38d9e003a364c6c9001d331e16a839c997b10ec0964ac987062b2265bc435073d32b613e8c728ecf08bc3b34b7d83722df253ac55f0bad1e160df8c8e8ed31da43c24a5f94be10045404a5b94b6100453a4c6780360582600c46d08112fee1e583c907ce0ba25adc25f16b52f261c184de8c07180c3564b5b844a181a2f7c5ef0d592b260f480b295630a8c0ee82bc95370fcc2994a87877203b406949ff896a12c41418b5a8a9712942a548ef88520f9433cc45108e5197e1bf84b08bcf115c1ad455396060b541f28c6686170c2c5e484908623043c22a811685e3112432f424f802e0bc20acc49f0bcd03ee24f824e81ef03ec0ac80f7145905664778d628207082433c40fb82b2040c1e18553009e03ec1884847952e0f0e27184a31801040e2a9804f078627fc08143c381ee154c6bf8249009e01fc1e18401156232dc1d28bfb05d9154e2a98cbd058234022a9c553108e34b469b484781de02f46c58207029603bc12c840f01ee0f0c027884687870b0c12485df1536127469383c30b1e35b2423c401049a2ac442380c5195927fe6ce80fb1541040e4fe810313fd154e6ce8a348a3f11a4205419b84ea09520acc19b01ee2a140ac8a8b076208246cc8a8909c60924564838d0a3d0f1e256854c8337066c0258ad51576367466480ef017a2a3427282491a4e35d40f88a8707f2081425285530a96147428c827907d209541e381bf196b115c266419b93ea013c1248cb5150e1274693819b078532d66348205195916be1c98d7c87871274693858f1a9505666328a8b151a093465b40f782b203dc519804f02b20f0c27085ae8787056465a804f1a760e4c1e189c0996b13fc5a8c205009e2ade2c485f9156d2ac620086348b5f33cc1248589071a17e45a88cd287870bd42bf41598b5e2ac41608159196a2fe41e14cb595620564188ccc706222a721e1c04f04920f0c2008aa0956316bc0ac8a8a89ff060c0b5415989fe0564537c2c116ad056627f815914de161c5738499009e09242c08aa9156206c45e34587800e32220acc4ff1a162a242af8159071a35420acc4a30a4e13942af8c5103e60564102851882b307b40ac85f9033a185c2c344ff89fe28d2628c4e119692bbe2af8aee9753135c2484b4392c2207c078884c94cf127454340c7818e128c5d48a671aee031c29e800d18a228b46878393168611f25d4cd7714ce0eb45d48a1498a300146444ba9818e14f4006847d16862cc61c98d8d18a1299e00680c715ce28ca0ebc20502cd03f627181d681f3100c322858c81ef0ebc10480fb01ee03f407c867997522f5a07bc3af01ee0e2a28fc55f0a3d16be02780fa8a3f140427d81f30a3e07b41fecb310a190e4652c80b914cd031e0638a34871f2aa455d867885e305840b181750341081e10981bd02d9031e6838d611aee0ebc24f8d07182611d40578b93040e18842d78637189a0e441c782e307160bd417883fd08ca16ec2cb8135018d35e617782e29aef00ac5134d079a0e28d26b7c3ad070d359634b855c95f72bec2bb4d5189c2149c27d4cb7841232da683c04f1a0933ee24f8a8c98cb10045464c3d8abe12c25f2c49d093e2a6a51ec1e50169196627085270a2d177e1a98b77038235e417483e70bbe0c922d6c4d70929))) (q (q (ReplayFast.packedGroup 6 0x1584255888906ce2c3422180a788122242041c28304fe008444386e5056e0ae404184df0aca12ac44b853b185e14d444483cf07d21dd4602851306ce223c44184490442030c2d34083850609fc3728cd5050609fc031889709162164010888704f2221427780830a0a14ac2888473111e10dc219842d07a6028e444888d11220d9c2ff4083850609fc15b8ba30a6e36dc44783cf0eea1124013822901ca16d4115864880c70a0c13f8021110e0a143f08279110a097415c80631112020c2348467050609fc15b83d907be0f4c1f0888d112a223c3ba84f51b8214ec1e080eb062e0e6a041c36706c610f46dd846500fe165c312882f08aa224444b85431a59018e13f828304f2221414287e106c610f4010888704ba0c9c041874700c620bc14780a30d5a029c232836b01cd029e234843d050609e413f8885056e0f641ef83d3111a22544478dc108a2141444888970a8615ca051c25d0572172c2cb811f0c4a016403f80b280c70d8c21e845508b6116444888971116223c2a1829106c2332c1e985950b961aac08f8db5009207b4031859f0be1020e13f828304f2221414287e106c610f4010888706da028c3ba83e1010620bc22a8891112e150c07c4083887a0a3c05380831116115c44780c1181d029e606813481470a14141827f0fc209e44428021110e0adc053836d087a032c41780a3028e02aa065c469087a115422c80cb1122225c44788830a860a441e9868d1b69051e1b6843d0106028c44585cd08ae223c1e9858c814f11a401ac01f004603b43ba4021850a0a0c13f87e104f2221412e8567006a1d1c010847306c6029c08e40ab8156174a053c8850fc211cc1b1843d0b822bcc2e68645014e051c417828f010604cc4458b5508a6223c44b88910a860ec42b94147887a115420140a78b82173457985cb110a1f841b1843d16c2223c312882f08aa116c448889711160a442a1857306ca0ea4232402184fe0a0c01a8747050a1f8413c888504ba0ac423483cf07e60f9c1fa8895111e1dd411680a700fe008459a80e500ba16dc44480ab8b2602b407340a7814a04742e285b501c22d3c05e814f105d02960778524804309fc14183f50eea0fcc44a822d07ce223c14287e1079e11a413c888504ba0ae4158807f0042029405380ab023a03bc078882f029602f45a48449112d02ae2e285c9158e16d4157860b169e0a34223882f10fa024c445402187ea1dd4010885907e6225411683e7111e0f3c09085c10b8a171c2f685b50b26038405580c31126220c246816518d621f425d828d039606da01ac285050609fc3f08279110a097415c82b1006a1dd40a38469079e0fcc1f38895111e08b41eb801f016e02d402c81210b8a17242e585b5169e20bc045808d10fa222c6578447112611941af85d487af08b45a08b3501de03c402c8525105e02dc045814b006e21f405e8859051a0724304414784fe0a0c01a87750ace0a1413c825d057211cc0a38b5f016e01fc00f803710b208a444287e106c62d0408e83d70b82223c2e68b6086c703c407a882f08aa22420a3c56708e609fc14180350eea0a143f0825d00b20d8c00f802f006e02c442c82290c8e22340a38053165201ea0a3c28304fe097414287e10c8e223413c88850562149408f85c10b8a173432285b50ba220bc22c8147111e02f41eb80e28ba310f4141827904fe221414781330182174444743638ace09fc141828504f2097415c80b51a3a01fc23987e10bd62f3c22c845116c21f641b185ce9a3b159c239805100fe016413f8283050a1f8413c825d000a01ec09085c10b9a2d8419c8bcf9b120c725b0c43d110a1164228882f0fb218961478134806b0adc1fa803501d903a6141827f060203a444582850fc2104c20d889108a615842044301850609e413f8885051e0a143f080f108d611c41808425083622244488b6106fa0dec1b888870e8e224c4458481010604d42e98671079a12f444b430186ba0a0c13c827f110a0a143f080f1056e120c18085cd0b1a0f7c1ea83e3110e223c3ba8379168e36fc444430186ba11bc442828f01e204d41808ac70c160f7c1ea8887111e2d541c0888b01061d1a180c3011109120e44280f104ba22341ed860b06c72b1c08e40e9850609e413f8885051e0a143f080f104ba0ae4074888f09060d8c2e08ac70b9a191409a807f01061d1c05a801f0ba222341ed860f0c161dd41b08035110d1746141827904fe221414287e101e223bc201c891112e150c201448384fe0a0c074888f050a1f84210848307ca22321b1c27f050609e444282850fc20c06078825d023903a6141827904fe221414782850fc203c415b82b907aa0c042e685d10b1a0d8c1af80e88bab12ac44445d185720adc13f8283050a1f8413c888501e20a3c18085d10c860f54210888d09060fc41f68775110e030416e8dbd0769120e141827f050a1f8420d889108261754239430187aa04d4099807f010602f406087470eea02d4019801f006a2164443848306c20b7418086250c9610845e7888c8bab0a0c13c827f110a0a3c14287e101e21144447889707aa141c6e18ad90d56175409980bd018a03044418d1d0ee9370e141827904fe0a143f082b9097612f444984df095611fc444842506be163460e85cd01461dd26e0c4f50a6d36fe05e828304f209fc442828f0266) (ReplayFast.packedGroup 6 0xf6e10c82b104010f5e02789d887ab11c457c43cd825e0e9406d43a987ea0fc41c1c47108da2c0c19e43778442030c070436b853e31521b2c2730ecd0d8e1b4865086bf09a459f8c3a86bb0fcc29b434988ae154a196c58708f90cae14e816302c208c462a43178b0a0e1a0b3c1b902cd0c065b78b7317ad0b5e64f8b0281370d4c04d8c3709950b4e17482ed060a0efc23942ad85d20bac1b882d6851f32a40b1428d896a12dc2b281d485070254505809c84c7323c10882a701a508ae10682bc83ab079c11882bc839b098c07880c11965072e21085c30239051e25284c8826704cc2e78697074213a42ac413586c20d2208fc25f0a862bd2074c5770bde06da073c2b105720712068c24b13b903362588cbf0969011e02389ce81970a7462a40ad801a002c0878a5b0e261b4c36280f104962972055c27119b502a622680a586c21652051c42717fa2d6204fc1e7091a31aa047c3d9058a18ea031c48915e100d627a853a80430a0c13f802100c6223412e82b704f2221414287e101461084235835d08de00d423285cb023a2c1407780a8806b0a0c13f8021006a1d1c1bb80aa806b018c010827f05060a1413c8885056e09741588035011e221c1b980aa811f0ac412e82b7050a09fc1418279110a008403180350fc22234210808f014a04742e38627013e222c1b880ac813f09fc141809e815b222402e832e811f0ac412e82b7050a09fc1418279110a008403180350fc201fc04780ab9116027e2268896811f0dc41ba8889112601746118b4c806b1f84051888d084211c404780ed0eea11c41ae8b1308ca01742e58889023a0de4052888700fe00d4156408f8fc22234210835d003e027c449864b08ca164c2e580ad011e047204fc09f111a1f841bf837b110e0b4c4448079058a01744e640a988162242051c88d084211c422f83d907b60f741e88887112a1dd4447837307020dfc44587471126225c14884bd0152047407880a3105d02a62e085c715e619c42bb83cd0a0a11fc29c4063850a0a0c13f87e10042018c449837b111210941c1874700ba0dfc443847106ba09e444282b704ba0ac401a80a90c5202ac161832c81570084238846f073902a62e585a9023e02a4047c07f0149018e13f828300c6225a041c47108de0e7a031c28304fe018c448802108e211bc2c88443050609e413f88850a860a4414287e1083600841ae82b7060220bc04186ab0b2a36cc1ea87750146223a041c5730aea141c28484bd097e223c441888b10fa024c62b40638ac20084235846f0811008613f8283050a1f8413c8885056e0084209845d08c61084212841b111a222444888970522020c44a83ef09ea11cc6e0853b08a6141423f888b0956224c25e857700c61aa2041c28304f209fc44b82850fc2008420d889108422234477842511121174209825d05720ac4074882f08aa11cc1f683f10eea039c1168887111e141c4428291090233bc58a868103aa0734579874710fa15dc0458b2280c719c42684021850609fc44b828304fe020c44980630042221c0558473011e0fbc44a84810195023e03180ab08e60f3c066828304fe0084443808311260dac14287e104f2221412e82b90562034444a84810ac2023c224888f07d61dd451c856d0ade338434384d0811f0ae415885950906198c33a874709a2135425d84bd10fa023c0e240d1879e0fa41fb888f0eea11243248465162616d42e58059023a03bc078882f029602f406f801f004602dc3a340cd850609fc01088870106224c1b58063050a1f8413c888504ba0ae423f856708e6225c24883cf07d2223c224859508ca2c4c33186750b9601643a384d109aa047405984bd01e2023a055c28304fe008444382850fc209e4442825d057210dc219842d1112223444883d90155032e141827f0042221c041889306d6018c2198d6308e6223c1f884490a0e30743ba4083850609fc0418896814703345a34083850609fc2ea80630ace11cc051828304fe020c44a8021110e0a143f0825d064e032c227844d089220bc445888f1ac60fac4468775058a0344441850905a2288a068cc5701a2023407787470046183a065c28304fe0084443836700c609e44428291010622541ef82850fc20974232858d0b962bcc06584bb0aee141c284888f1106358c241882f023a03bc06840cb826a0a0c13f80630042221c041889507be0d9c2c68af3064e159c2398279110a0a4415c84df08fe051c2bb85070195051e141827f0042221c1ef83670c96189c2b58c1d0eea0fc444682c5065504d6141827f00c600844438083112a0f7c1b3858d15e60c9c13c8885052215cc283888f1ac6158444682d101d70b1451240ab86ce03d42a18831088636ec445846500fe172c2cb8625023e20bc02e808d0e8d029e2218b9881470a0c13f8021110e020c44a83df00c609e44428505014e11cc21b8433085a028a053c083004202ac5d480ab08fe11b4282828304f209fc44282910042221c041889507be018c2b084ab11120d9c0758135111e11242c68af30ae6150c0534135850609fc010888711120d9c0318d6307d622341688775058a30742b78a2481d70a0c13f8021110e22241b38279110a0a440318b0d0892032e4478d63111a0b441628a1e815711b4282828304f209fc44282910042221c041889507be018c15c84df0976)) (q (ReplayFast.packedGroup 6 0x1bfa101c6ed058a1baa0e9c6df058a1b720e5c2bf05820bec17f8a6883870034005831081e70afc1608a5f05e6298a01ac02105820afc030831b02421bf438580f300420b0415f80610636048437e870b04be08d45fa853b006a145438a871d0e2e0a441e880d10386072c0f181dd0dd2061c37841cb846a0aec10a8c3283870b0415f831b0db611e435b81d30d6607a45e480410576070c2b184cd06aa11ca068c23503ce084c15d4061804211b423483e907ee0fcc101853108ca018438b86b70e16089c07980d103ce059426f82bb0de212b42af84bb05121ba4204871d038e1c64224811e81e707ac38240618406018422f40d18a620a12030c465040614c40908021001a001c1f983f707de0fa41e7846908da0b04005847903ce137c15d84ab095a157c0b18409030a06fc0b682a5099a04641ea843b184a072c37686c319a61c7c387872d00c203cc06841cb89021c8c39086b90d9a1bac360870d01ea089c060826103951206005800d02320afc1b382c514be1b4c39986ef0e26194c3624465840614c41f983ef08d211b4010800d02420afc00586fd0e02117c0f384df057612ac2af86ff08120b140df870302da297c231c2a50231117e298816b050b05a40ee82a30575080e1018535047e31fa101c12100420fa4294852d001611b4256800702c612ac234847b18be080c2b4840905620a1403d82170016003408b814b015a117c3ec89b9057e0b04501888104960ebc388445f941e272c0fb8d5c840711ec62f856115620f740b441218042001c13f823b09ee048425683dd02be080a040c6c70d62020436b43dd88f6079c1f382bc8577159415e4241889a11920e7c3dd1b61023e1b3841d011d048611d84f70a69029e1fb82410a71016e5ec815c8043029c01084e519a90086053850519da335427085110a2630bc25584ad039e137c25d84630562097415b8279050a159c29d8469079e0fbc1f982d108be008402d812103d6255c15d895a824324e415d892c80b7116c02d812105770b145108a1d03ee284c0b1801305d626ac17d8a188243108409088ad0f6224cc0308b3306ed048621084490576226448f806105222bec09042bb884209b435286a7158e16d4090837700c21dda02dc48100b61e9c15d8928890324f40f5895e80b71084224848111361e5449082270522016c2bb8b0d039a1d343528361107e2b1c49a808d024201645644481884209b417886a50d4e1aac56385b5015204741bb87b301de1de43cf8c47081a071c58288c888b7120422d881d0ebe0aec40044818ffe07ac403445b883a0d9c197880503d6202a197c449161a0a4414a87fc80430a1413c825d00421234240845b12061e4447288f900c20ddc66f832e891b23f43fa88f3083a01841978adb0241117e25d845f0906242a22fc45f100607ac404445f89761234253849108bd129e3d487cb0f6a1e841b38449084a0a445864491897612444c382bb126d1246113842500c204842e285b518760ddc5a78c69017a053c421448d928607ac4b044818ff61fc43f7844908ba120222dc421089211742bb86a50d4e2b1c2da845b06ee048403088da88b71e2c3c4806108b5120e47d87f311be24444788425052a11fe224847e8903107423fc3671619118e2b4846d162e05aa22fc89d057622ea22ccd9b04d90aee1368d9b06ed09b614a8adc843716d41bb41cf85720aec67540a7814e14d42778cd4814f0aec15b821b048208ec11f823509be129c25584ad097611f42778a9b0a6611b41e783e907de15a4673853d0a8e09b405381cf1236244421bc385122d073e0e78951128e0e144a641cf83d6259c4b7838512d9029e21b80a708b2099c224845f039e0bc42318927070a248a231c291184e2d6a22fc45f0aea1aac3568b7b038e118c23f8417083a21e223fc875082a21c2231c59501520d9c4378c4710bd117e148829510cd1166224845d0aea1aac22c886510c6105c1b3859488b3073c224845d0aea1ab45bd82610f0e009c22c445d85220a5446b4459889215d435386ad0b6a2dec07182610186235a053c0a7039e116448988fd11da110c20b83670522098430640a790d221cc43b887b052a0d9c053445984ce073c22c892512920a44221811e88b30a540f5896912b6110c20b83670c1910de21b892d11e607ac4ab4437889210dc46c88e710c20a5413081cf15e910de21b886b070a21b221bc267039e10dc1c282f1125510de178892e84db11fc22e881908b2118c13684370efa217445e88a3004e369221bc44908be0d9c21b86490ef6216c2da802701c911fe450889703d6229222ec45d08c7229c45483851155117622e877d116a217445888bd111e009c20e836708862cdc6d8445d88ba117a21bc367083a10dc1c2889e886f112414a843688bb32f402c845c88bf22bc1c288b288bb11241b3845b113a22dc14a850b082e2c3222dc367065e10746b344598fc61f9c3f287eb10321fa414a8367089210de2858b0c885b006c644441b89c6128c32e441384e61fdc6bb8d928807338c1b243f5860611ca16ac2eb05d20b541a443c985d60f2417443f188b6024c60b434f84ee04b21a5c34f06950f9e1098c5e87c305ac0b08a4302d10f7e1038d7705790df60de8c8e86430bcc5e5407980f212dc588843a816b0c8405a837d09690eee06983bb01d9) (ReplayFast.packedGroup 6 0x11a423681e7095e137c20480ac8243288c5158c45146d03ce0f384df01e602ca056c4bb0242007c0e9407583ce12bc01a84df097608fc0108c2f0a6a14ec674850508da11a41f48c0509ca144c2048121003e02b414082bd051201d40e9c1d3082a107c20e898a83a7074c10d8245050a2d2c34a869b15e616d42b88577039e14fc22487cc850b09841b388f3070a23d2130c12b161a110c4894245844a15dc35385b5048a073c586836711ed09163e783850fa5089622184491345086e10d89a7070a269210dc21b086e246a10dcb4b0d3616d40e787d1070a1f520e9c1d312061ef410a898c83a7074c48089890f7624ec22c81ce83a7074c47f87b9042b073c6ad8b4a83a7110c29f85770d4a1a9c34b85b50ab62d2c15588fd0f16236c06180e280eb0a0415e8289097601d44c18987130a23ec20c84430a7e15dc13586a10ab501d614082bd0512007c25d81d3042a01d4035812c842b08544cb899b08862c3210ac12b133e1f2c4a38911087e08740618cdc83a7105c211899c815b079c26f84af08da11a42048121003e12ec40c80ad03a63154150828902aa080c0ee8449025615dc35385b5042a0d9c400875f1b721f7210ac75d039e1fba0e9c1d30406077422d832f0fe20d9c3f741d38396055640a881f104a11fc40640ad83ce137c257846d08d2102409082d1015a0a240d28c5518d202cc0aa81cb83960a2c14889468397259c14a892282ab0a2462a81a7007a00140a9811702da06c40d2819d02de285c12283d70b06064a056c1e708da11a420484df015a03cc6348b62829309a40e540f3970e0692056c4af1032079c090801f05a211a425d80f303a603bc01e80050022004c0d78c6904ea05243ef8b4302aa112409585770c0602b2079c4af03ce048400f8469097603cc077803d000a00440098a17035e31a413a81490fb2013c682888082a7000c01e4121830a2e1c0d340f3842a03cc134821b023a112457d40f382a603cc090878a82a7054c095891b123a1d2c21f827106c5086e099826903961f5a0a9c36702a5085610a891511c21e34138822116810856099826903961f3a0eec7f5102e209c0ee880e8407207440987fb10560776162836e83a703c40e98815103e209403a812a83a703c40e9899912161f1413881ca83a7120c13481550397089c5a041558f961d143d4836d0255054e47c874906d204aa075c91711da23cc2a080ea826713ac42a412b88922c32090c27110aa047427585c511fa086c46d40f392021eec4c4881b1276030c1af40f181e203cc20f8421103503ce0788815084e2612078c41d0846109441140ad80ea212c149893680eb0d9c1b4874e80c31eec1b387ae806b079c26f84a1097608fc010847b00c212bc03a85010a6a14ec576846d08d20f3c1f48035015a102420583dd01a309442a640ad801a002c056828102562c2423182bc815b1414006800b103203c405680d10e6e0e1439d40d1801a001c00580f301a215dc58686a50d2e04845a5871b06ce1c92090c6fd06ce1bfa068c28905220a6c62a86c8815b0034003800b0e2a1c7c39787310e5a334c1b3853f161501d60f38061095e0afc16084df00420fbc5dd80d10242119c2148075047e002c006853901e2348405640f38886113c36940ad801a002c088823f0a72152c0ce816f034a069c62a80ad02aa17841eb858881e30a9462a8117042e052a03ac1e709be018411f83ef0a720484233800d08f60b04250851d1a6601d463080d301e21334153808b034a2d8a078c2c1011a0d6203ac121058208fc1f7853908f6079c26f80610a3a34cc05e80210852152c23384af057e2eec0688d21095e001c0058075001a0e340ce82bf058205bc0d38c55022e05b4634814d188e02b40788a5f14c6055459282f30bc229946ac89e281e30afc39c87130d8a1cec39486d301e6150422680f10265048603084af07de0b0415f8bbb000e331a079c71305221cea068c007086a331a030c2bf08f6079c26f84a1004212dc06880f300c21402079c23f000e058c0c282bf08f630bc29a853b15da00f41f3846d19e60af4036828681a308fc0038163030a007c15f847b0fee0af412e827701a21404617853b15da00f42368cf300b203cc35b86fd0d7e30a438a40f3857e286c51682c105e6289a068c2bf00c310c46d1403588f6317c29a4021804209e401a823f03ce1fdc15e4035804209e40b58235156205a2012c025004e1aba010c061040600842b184728043080c01082bf095601840ee81d301a212b4090800702c6157c01a8a6d1506092c37386fb02a61b6201ac20300c20344010800705820afc18d81cb007e07a42af821517920aec0ee8035095612b4090800d001611e40b582a3054a1334229811901e61bdc38186e10e461bbc39686d30e760724133822506ce10741ec87da8397018410184e900420afc25581dd03a6034425680350242001c0b182c114f209840e589b484c310f415f89bb02e21b7c04786dc842b01840688c7e840701840688c7f0a75077627a84330735074e03080d118fe14ec0e981dd02d1074e030856308e6157c2b284df0042048401a80d1095a074c0038163001a002c23c82bb04062ac415284cd08a6046452d8723058a1cb2101c06102d6034611f81e7162e14e415d84df037e03440b641d383a6080c0a98701058a)))) (q (q (q (ReplayFast.packedGroup 6 0x1f0203ac5050aee15c422784430a7a15043b887cd0f460196086840c80b3079c26f803500c20fcc1fb83ef07d20f3c02e84bb047e0084274852901fa0164032807501ea1e343d587cf1696107c34a869d15e6041462380690f0203ac3e6410581521f0207ac1e709d201d425083cf08da12ec07a88bf122a25e408d84cd132605944a5811f082a10844d18827020a07ac4b5411f852a0d84226822704822c342dd820901c1046e1138267079e311c03488d31346089414c81c7082a2dec157860d0c7e16e41ca82fd039d03d61e781e7083e03cc44788f304de039434a869d15e602a44838c4700d2230c48980eb8532110c29f857480eb269448b80f30fa10196010823f006a01740f384df00c20fa41f783f707e614a402c846901fa0bac27483cf08da12ec0328c4702ca06fc15e825d070a02cc07580750812269a03ac41f01ca03cc03a869d1212029622380a481d70af412e80cf01d603d4204894e81eb107c07280f30d3a02a446e40eb926203cc46c40cf8a160a5411080c30156180c10540b38166033c34a80e508121f4a072c41f0ab9033e57980ab08121e6a059c4090fa902ae285826c812302f406080c3029e2112032c4bb16a605b4034838500c901d647c80f30f610196032807504de09ac44840759182099c48c4065840a019446a87d3134e230448c8299038e089c2248af5030e2af2032c41f0aba1a5457985ed00ca231448d88910532071c0db807f07a9019607987830faa0a6422485750a821e9412c8b0901de04cc3b1405983ce137c23480fd05d613a41e7846d097601640b2806900d601c403288b70f8e2674486899f119a089c2248299038e2dec57a869f12c602ac584882080e301c445c8267121d01c6137826b1119019603287cb00e21f22032c4e900ea22ec4d0891111a236bc11381c70d3e2dec1448297043201944284075887e079c26f84bb00e222e448788cf044e0a640e382af023e16e44b2829d043202f461d4071887e079c27484df097614fc6d7869515e616942ba8289053208644198065819e0192035c999116a242c4cd87c51196265c13782270532071c221853f15e901a62348c0080cb079c26f8b53094212dc236806500d60612032c46d07aa30940488ad3067901660f384df094212dc634816d188e06fc15e825d00e2061403a805917de053c05c80d680b30bac06c805911e2241446f876912220b742858a4c80b3036400f80e5016601a402c806500da003c20480bb01de03ac113806301c616cc34b8ac70236208c6d7882081d71ea43df876f0ec211143e340e5807a004400a833c815b0b741b0834480eb26644cd8973131e0d8463a8409132d01c625084b700d719dc653833c80c70304061884280c308fc031405d806a079c26f823f00c201741e78063962e20a429c4061847e018c4148aec80bb079c257803509be08fc010807509d20184056850101fa138429c8c3f08da029c035807101e2017448788fb11e2242c3f982710aba0d9c34e85950892244202ec1e7095e137c075805d0f961f243d487610f8a1ed43d0854108920d9c051405d83ce12bc07882d109be03d412f80e5130a25d44d0882313320d9c148850b08922c4c4a281cd00b201740b2884f0ea62d4c04680b281cb097c113855d0d3616d4090899b12e6150451c8a2505fe0392090c3b1187503d6078880912ce25644b0896512aa09a4224855d06ce1a5c41640eb897612bc0758761094e1f12075c4af01e20b440758a23148228dc07a81211342259c1268854824304842a0824d12ea0bfc0a4412192b2258423f895481eb072c123816512ce0a6446340eb904a05541488808815b13c46024071847e02b2030c07509d2079c257823f00420e3428082d101fa13840538539187e11b4234807100d60184056c0cb06d605b2030c38d03ce03c405680eb00c204843cf87bb026603bc07a840d0f710486075838d01e201840908269044e03cc096895d02a203bc07a840d131505464b88b4105fe0bd41758a2882431edc079898880c309a403080f3024225ac4bc82c5072a054c5124121824205420a9c63f049a172c08e4151870a0ec44bd835f01de1032096c3950c7e0ec42dd8c3a82430d9c0964061824201843d787cf025b0b141d5863a824304cc05580ef0d36103431e8395058a1eac1c287ac81d70e3407880eb0f161e3c3c4878d01560d9c34e83ab0b2903ae1c680f101d6240c48e812110aa23b407780f5081a244a090c91d0156215434d80ef0c7a10341ca82c5070a25f2075c38d01e203ac48088f7122a112404740eb81562154424869b0d2e03bc31e840d072a04840758329089220b2090c8ff070a23f2056c38d01e2079c0ee8203089202b43f887f90fde1d643f6836704ca359441640ad815a03cc40d808f102103ce1138b4b04d6085434d801f0bfa06140a881f8815b0e34078875f0eba1d941b38bfd169501c611f80750042079c1c6850109c214e4234846d187e029c07e84af05a2137c0388289034e0af462a8185050202b463480f302a600f4002840901ae045c0e940ad871a079c17584af05a2137c0b784cf02ca2d4c19f812080e3008403a838d0a02138405680fd040a304c520406b850204b4653806b00e200f40c240ad847e01d4010838d0a02138429c8c3f014e03f405641d39446282407b8a10815b) (ReplayFast.packedGroup 6 0x1b62b0854c80d707a45e4404186fe124a01ec38d004900ee2038472804f077c580402597f203f404884e30abe13ec25182c1057e02ac012803b0bae009c1d2803d056a066a01fc46d08e20cf201ec23b09c60d9420d851d0a7211b428f403b8cbe021a013c0910156009c150819a804f0094271855f01fa13ec11d80910156001c13d84a309d214f40208ae900d612c40f182bd06ca2ddc14480271872029c6198c93007e141405e84bb159201fc036803d00de1cf438e803b0e4d01be22781370ae101b639886cf0de61b7c22781c901d1009e00684e30abe13ec27480d30132009a035c23b00820afc20d842b081611ac19e404184f606ac0ff403d8d9e1b5436686cb00770f64162808c804f1b44390872b0e2e1cdc227808e804b03f404884e30abe13ec11d8cc109c6157c251854d012200ec257855f015603f413d84e309f6122c672812901e208ec0f182bd0912137426b852f1aa20034274853d05420d9414f841b00d6102c21e845108a6036c03880a3008200942ab86950d3617342da80270da21bd438386b5007a1aea035c00d058208ec2338d41078a028c06d8ac9186600942ab86950d3617342da80270da21bd438386b50e6e1aec227803d817e3282013c0270e2a1c1435b83d106ed009e1e9806d13de021404080270452038a012c71b0e7a1be437187090e6a1af4012821e8077138c2af8091057e128c258803b1ada339424a8379067a10ac20d403b8abe128c25884e309f614bc15f809101fa08ec056803d092a0c6401d81a5067a10ac32e403b89c6157c27d84a3096203f4048852f015a00f424a8319014a0034003827b056a06bc19d806f0076106c2a6836500e100f6048855f094612c427184fb0a5e003400380fd091e2ba419d833300de33e4052803d083601ac03840ad894612c405684950c0a1fdc2a640ad857e0b041bc831c8157157c25184e309f603f411d80910a9a094c0d38cc081532e0c2a6409189c6157c27d84a3096603f411d80910a9a09cc14e8ab103aa05a2052c3e9083610ac33c40a38016027404b81db16ed026616083e9199e106a048c4a30abe138c07e84130a99021e1f9831a810b02143a1873f010e1d02046c41f072a2c842ab40758856114c205407187ee30cc06d845508e501b603680c501861db43b5875700e21dca036c75b00ea112c06087930f2e01b43ce4075908220f44228071888e01b61b080a280d7128c2af84e30836101c2a6806584e62b7a031c68901c10186109820f0579017630b86370d21016618382d4806b025c69e8098804702945034021804208fc0f384df097600d402e806108da11a41e783e907de0fdc1f980590a6a1414011806d08920bac032806b188e05940df81c119fe01d40a7807100c61e643df87a90ede02ac16e80c50d4e190c1da4063819e018c49f884312560a6c1b082dd0256292c2aa8a4e80e301d40a782bd04ba1124048876900e202342bb801f0d4a061434b867701ca02961c98a00812302a427583850165023620f8075029e097422480710aee1a943538697158e16d4321855b0a821da41da88e904ee096406f875901de047203ac0d901ae02e40a6407185360a5422e883504b2053c08380d680cb01841e783f707e608fc29a8505004601b42348065089212ec6238165037e070403882950156033c353878f0c02087410580bd018a053c3b940718f3a238c4a089310122089c16e80e1076a19042d8406d847e14d4011850500c20fcc1fb83cf08d212ec03687d712fe01946238995088e0b7403885b10c56190409a8b27076a01fc4a980bd01820a8c0a7885680e30ddc5a2406d847e14d4011806107e60fdc1f783cf00da1f2c3d88791083e2d2c34e806b188e02943e1406d847e14d4011806d00ca01841f983ef12ee0f3c234846d0976311c4c88071133e3404204407186c2111c20c858d0c5602b2036c23f00c20fcc234846d03ce107c054889711f209bc0358c471212111c1b0882d0d2e156c29e83850812246a035c23f0a6a019607a816c804701841fb83ef07d2079c11f80231336269448b80a90fa1008e282806107e60fdc1f783e9079e11a423684bb00ea01944cc891512f2008c14a829900d9008e45f84bb03ce01c4429802300d6234c4d18225188e1054079899280e3089c133844f0aee1a9c35685b516f603840e380bf00db234c0b2894a80d7089c25d81e70046234c62382a7132611341b08ad9161a1a9c21085b5104e038408080bd0295008e11388bf04ce12840d881c716a60abc2dc81cf003e008c3aa808d0169019625d806108da11a41e783e907de0fdc1f980750a0a079c075806d0362041403888b5121601ac0e382270c0e2bcc2bb8571089e14f42a0884d00ca2582082c1e700c20fa41f780eb0a0a0f3c234846d097608fc20f80a9111e09bc0e3810508c2113c1308839021a156c3508570821b14f42a0806511d9041603083e90a0a12ec2bb86ad16f6088447080f58a263012036c4bb03ce08fc036841f015223cc4618c47120e1134079c361161901b625d8071116a242c4b988cb044e311c4c7844d06c22b6458686ad0846109c5bd8981103e07443a8806d03822b22075c23f052a0a6407580a91286059446540eb91c2059446140a989d603ca03ac7c50f1a1eac3e78b4b083e1a5434e8af300ea0a640548781188e)) (q (ReplayFast.packedGroup 6 0x5ac05b814c80cf04e402a81cb01822dd40f3811102460c42008c1e903022f9450a80670cfa060c56581b10022032a033c1e917ca28541a281b1069226b450d82f50c22019c6a143498bd6032e06589ce868b0bf40be818100aa05b451a833b840a35ec2f985ab140a0ebc0648b1f025e0fe408c4337946a07e66bd85f9063216220f4c1e903f228cc199c20914090cbe10482af15450ca606589d4863301244e741e982fa2ed40f484ff050708140fccc13146907a609c81f9061207a406941f980aa04e40e580c1023100ce0e08d4f15ee31a402a81071a0e00cc059c319043230441aa82a5050500ce02a8139023202540fc80330165041e57b81c100aa18c408381e517150666024819885a3067c16842a185421252018c03105f9019e1c6806686370bcc17a89bc86332e2404e4313834e12d2188c7f704ad046608c8b09022103060fc840908d203020f3c13900aa2dd41a781108397119c23683c50395028e05181e719310c3e12a8275136d0bf609c821701ca31741dd42b58aca12da13bcb0319720cdc6c583f483ff0a5402a80b90bd604e40ff827718ba06c41a880eb040a085c2fb824305070a0c15a427785fa1982086c21719e235246bb810d044907e6228840908da0f1208ec49d04120ecc08e4067830207e200ecb2d003a04e40288b75163609dc0338257053e0252131c4ff046a060c24b41d78362075a018c21719e235241878d770062098c09c81c4861f085c6a4803101a500b61d2802c855b092c156430982722f345b5430786862f9a130c63904c10bf65f58b7885d70bec33942e7833e168215ac05516ea0ad214dc1b501950a0e204842f021d07fe141816881570c3c0c084e10cb2149c2de8519061607fc13e840300e202ac214811681c3004c02ec0e1142a017450682c1143600ac5ca8b3b139e28c4024829b078628d216ec49d05b906660cf8198828301545bc82ed012e05045fd405d81c234dc50d805d0026285202ec05d0932127c51a82c108fa138c51842dd908e2f9202ec05d0bf2342216bc49f153d0a5e1a9829685ab049c08b42d1983e02ba165cbe5058b0a242c542bb893e2a8215ac219027e0462157c04913d10ab62b5850e846f329c11b8ce48557013468242a186ba124a14dc49f033e2b0c1028158839f35dc0e7816a8533369c23a4237846e32a410040cf88d2033a0ecc375098904b60ec812c852f12942664295869a2eb2149c0b914190a4626c833c85170e345e2854a84d70bfc2ee8ab904d5061e0c38bfa802300440588d348513013c506428796ae29fa142cab91a29061e09c818685032b5c6a541e197720ce418981e081f3185c31b82cb05920e1c1c4843f082e0f4c1b380f884f70afc569420b944e286c10589ac84e32f443338b6c84df08141e6426d9a162a5a135cc1b059200f4544426989c629d2133cc910bb9099624e8d5484c335bc5cd8bca819b033466c425f8b0a0e2212ecc4d1a4d093e60a8024821b04340c2424789ae12ca095c19b025505f60dc817c848b07dc2c48d16848301c428b423f815e178c5628abb1a3108ee19f8c2c8467162433f422d8086162a079c0f30bc602ba114c5891aad089e1d68634841f083c012422581a631dc06b4223834e312433b4221814e1284625421f855a2fca016cd49042e035c0b7802c843b0ebc00c83391721086e030851880bf02bc32b86110bc619341c6805f02ad08561d68b38841f0e34689420b802a0c2417580df077a154a101c2f519f907e605581ff1b2d016600d805881eb06d407a41eb980e18e20f4c46901d9078e139825683bf328c08c41dd8c5a165c65841db88ae11ca0bdc45702f60d620e9c16702c107465758098839f06141598bf0816b2fcc34280b5085a0fb419141cd88ce11a41cf41cb8466036a0e4c20509fd071e2378471073e0c0c1688371175901c61de807082630b6462d8b02820704c41248102836f069c0b384b704fe058a0d7c41501f1061e59680550cc2025c0ed8bfe82f70ee4239417788620e720b3c17302ea0af20b2c17302ea093c0aac1fd0579054e5e0823506ba0baa0a8c61f0c66053e1718b9b1919053622b80968297127c4f540d581aa176c5cb414982f6059a09bc3af019104d617a8c1a826713b414582230d1504b611b8b76816f00cc069409d80aa0272017c02f070202da095c501096e0e34627412997c603ca090c0490b15047e2b084b2823b17dc5b484c10a1d046e1828d6a821b08f4642410782da353c31882b50431041629083b104120ff45d74101948e02e453040fd893e2a0207ac04d15a103ce0fb80d481e313f428083ef17e903ae54380da81d3002406b40e5842e036a071c4a108e60e7419884d90961038600a8bbf0612037c1a482e881bf335c5d640d582e2055a067c46b179d032e0248a3e818b08bc1ed40c3860a0b5a060c0b91b3102fe2358bec8133026433b4027846e009a010c48b004102d600a8176816702e406a4013802605da056c231019502ae29384e109f609fc6cb40a797720ce40d58ce5194e027c5758098814b0e0401b8a3c814732540b440999842006c16c8bf305ce12e425b84a1013d02460028058811f01342ce408d818e286a043c00903820272042c42b08a61022040c1f7146101fe0fb8a2080e30edc239406387c6018a037c2f50ce5018e11680630a45) (ReplayFast.packedGroup 6 0x17e4668819303e205bc0eb405d89ae0332019c07500ee27c41e1805d058200cc048806f1a0227f44fd89a913ee041409489ef04920a4a037c03301220174691808100dd01de03a8a1500fe01dc0568d52810308140408c18815b013412282dc80eb27b403a80ad0786013400085dd157218e4539869114d502b61e1807f809a0914518407581c201d450a804d048a2ec4518407580ea09745384075878601342c485f9048a01d4037820503e209245068ae5152e0134122849d0536279a03acba71756071c2f3406f839e05b2032c04b0b5d00de1d88102806727ec5ca89f2803b04e408740118022007450a83c31a9a0462011c40517060b5200ec01d004600446348205142a021c57b816f18d208140068d0100ee07040638009017200cc41b809505622f4c12984d7020e02c401b8065082201fc0d64065871a31cc08983f9071218e42fd8b9d1461008e513801d142a031c00680110a7a2d5c03a802300de03bc032809d893a29ea037ca0d0512092453d811d14fd008e0638011001a2d5c011824914f612740374023818e283408080b9075a2d9c5c9838d004a008a03ac075024200f203ac011001a2d5c6b08249024201be5608a33041e28c2032c3af08ea0b945c986210c6e0b8c1c583d906c211040d7403d875e11d45c986210181007651380110946285400e81c118d22bdc102816f007a283403284e5040e33140a381d516a615842a5854d009e0fe403a80ad1b1a0a344dc81ac80cb00445068af718d2019457b816f18d2081412481f10be21764040815680db29f453c80b314fd019625184e304d2157c05680650966135c078403d803a2bdc63481c10022128c01e84e5040e051c0ea805f8ac2034201ec09d003b004401e84e5173e081c50a801d141a35fc53d80f714a6085c6a4805f1596347c0a483df02de2a3c2b082f300da2a5c0fb8393155901b625182690336310a02fca7b051226fc1368bb7061e09a200ec011007a13945cf8a15003a01b4065805e80db341c10384e5094606045c1806d0579017e077853d00be01bc24e8a8f05e634e463d8b67074a04e4072406f81f211d202fca7b093a32ec5c98637075e02dc522401d802213945cf806f01e6007402f831b02222cac5b3823e82232a5c5488a55093a343202fca7b093a017a079c4e5173e081c251817d03022e0c15e85610aa20fe40658acd071212743178a7b050a26fa037c4e5173e128c012855f071a01bc00e80f3025e34e408885e4825f29145b38d2a81e726f453c8acf14a101be1c6817d030231445c181f309f22f6c1fc8d46807b2854008803d141a0924079806f1a6e01f424e83ad14f604bc54b81eb0d1d04be1d684a304d200941c6866518f6343c19382ef151e2bbc61e82630cfa13fc13a8ab080df0a24162807d093a0eb453d806f137d03ce0088a0d0512128c15f858b093a342c5838a96807b2854008812f0079032e1c680251a86286a02fca7d137603cc53c403d81de00f402f807d093a0eb453d80cb16622a5a065c3ad0a7a138c012855f071a03e468785f90cfe2a3c0e480ca80bf03bc29e8137015e0e342fd802500be23ac53f405f9a0e2d941fc805f14620e4c5d78a44807b053403e849d075a29ec4df82f5040631ec01e8a96829b14f409b803d08ea08fc31089c1153a085453e41379a2629fc54c80f9197504be251877f02330464090c49d145d046611f8a30819707b428681f31b1d027601981c11a9e01546348af7012a079408c83f9013a0cfc30e8a32816f085c09c80e51aee0e945d0805f8272017c5ba401d82720072059c3ad16d900ce0e08032810f28341448ab680bf31745c1403382722e22018c38d1a2900460598a15146a00440438d4d0066046c14a8d8b08e62f9404882db018e0014125820b145a00c40948277073228c2019c033081e283412c805e8067357c51780331465021e04380b3811a0042043ca27016600440438b5118d1021e51a8c69040a35ec2f98aab0b5617e431b8d6118d208141d78137191a04bc1c6808708220cfc16f40b3944e2f9469b80b317ca285400880b704960ebc002815117222aa419c8199139d03061c68d79082102de6b0801081672a345f280111a6e02cc10e8390816704844f540ab875a0ebc4eb4097809e0a02033c24b033100ce1d882ac803b33c46a48c5d03720612008c01d0066004202fca33145e28d41248aa680673534165401d802201546a6801d142a2f9401980e1135a286c5ca8a3109c202ac51682ff02e2017a019c5eb006328d44e7824b00920b4200ec0111a9a2f940708a15058228cc5178a35049600c45de849b140a0fe400e4031946a03842f589cf0092067c0ac81ff06650046513801105120b2c5068c69040a2ada008c05500220704018827b0cfa00cc662830d016d00ce0088031038219f40194031802200c46628c690382353c03385eb00aa28d424f80b702fa0cea033cc69040a0cda018c0110382353c634805500ce02ca008cbe5002203040188097016f28145168d0d1435025e2f58319019500c6103805502720bf410b8d49006203940bf80b70782025c1ab8d4106e2102468d81e682230bec4dd40cb9a6228ba060c0c100222f940658a05146a0ebc6c88a93174a29fa065c5eb01822f9450a8a3503f208146d5832904960cba060c06700aa04e4141830916d6))) (q (q (ReplayFast.packedGroup 6 0x2e409c801f09321e145bf81a717060af40118561096612dc26c80ed81da006c00b833c81db02e40078163057e09f4076833c815b02840b280b90272007c5f2878516fe069c15e80ad001e32240b182c1057e04a40fe831f01fa0e8417f82d707261c52056cbe50f0a05945bf82bd034e04e424c801b01fa0424139827902ba12cc25b824702de133c193812905fe02b4637410997ca05943c281a716fe0af408480a1017212640878117027a042c189842b0811042e05080b917ca05943c281a716fe0af4084810f027a005c08b801b0932136462c84b70ace1022084c017003612645c0812709660a4425b40ed803a2e12050c04300060284102814902a2058a074c13905f6000408e40a182e205cc0018c8900a601540218165017204e400f8499014203a406983a5021604f4084813b034e059c0b1827f096e12cc62084d902da07642a7812901da11cc19a8c9705d633ea076cc3507ca0e0a050c17100a6000c0b280b90272007c24c80ed07520fac06d813b036d00a609c80331a460284014859b1a0505c600183e082cb05d45d94159847208f40b040b1802e07ec0b280b082af08cc5b6415183e62e320a6c78502ce2dfc115816a81870cb427280c28293134c0a3c211034d04e64d681378026004209ac1c1052d030e196817909c633dc64080c28267006c018412f803607ec0d38c210cee07f40b34111803603d40fd84a1043e2f0c1828b7f08e6360465a81bf034e044415e412b82f2319c15f8c051b3a33dc64084f306b9038e01283990abe0e5c0718407083504a624f8a94823b19ac242411b809a27d208ccaa5032d04460fe8676821b08f40ae4079802e33940d5822106722ee4251807881cb03945064107857a136c18940b1802e02c2082cccd01da0ea416c410397ba036a04ac13f01290406639843905b103fe02489e081f7069c04c40e58492039207cc0f115dd033624f80cc81eb0cd41cc82d881e7138c2518d9e81e300fc0bb40e5809e08a206ac04913bd0346047858a819b2b542c0824b071d030e2d6835d19ed030602689ee816f013402489c6816306840af40ad8c9e184a052c49d151d022608d8d83178611ca03bcd8b02360a5423940759786030c0404023856e008a00ec0b90039019e02a8be08023004400a404b876619b45eb4015802a2852019c49d13c9005600a89ec80332ac41504015802a00640198067143601342c485e10bf234640008619009628c403a8a2d0b160bcc24f82c9019628d2025c0010c4628cc0258321145901d60c1852719ed019e0198089145d018e1d783ad14ad00c60008030802b27b4019801900c601342c485e10bf2346415f80150002019a031c04d00c5019e0188a31105228ca031c001002a162c0188be509320afc573807c8063188c1304019803227b2016c2fb14f10066019801900c6313403380af009a17742cc84e9093e2f9407e8031014a2714063857f0ce600b452c40678112313430c86390abe00941c683891ade0fe4033854b14fe34544e1406780ea29ea031c03300320afc2748d2f00c620a4018cc4d0c460134057849f138a2a84018804b1529018e697804d01a1012e11d8be6806315f455585890cd2018a00cc0330062012c4d489fb03ee02b44f982bf1aba272400c8b3d13de0ebc06a807713ed012e019804b009a16242fc8067016102ce1438a808163313430c8a7d1382350c68a404b809a16242fc804b00cf07dc0668abe80bb27a44f28d0113d5012e019803100960afc00c8b3d189a188c4e08a55075e2e5c03b8a90809701342c485e91382279c044806700960b9c54b8a9f15220c9c02e40ad85ea07dc6948135072635141018c9b02e2186430a83a70bf6195455f813317390176251805c80df15ec60d404b85f602c2018c9ed009600cc506806f006228341328c030bf217a466486930c3218e431182c3141a092407b80c703de07c40f981f5016e029452c82c917960e340598aa0806300cc506804b00de300c12482650bf2332430c803300ea00cc50680f703de07cc01884a509c626cc3c282690abe04aa03ac9bf006300c4012406f80de300c2f4824904ca17e466486930c72188c0f781f103ea28bc03a80b715020afc05640b78802127c07d8ca50a8a06cc17840ad89d202dc4148aa080eb300c06089c480df09942748cc90c72188c5178bb1137602dc012855f051629fa025c033141a03941328d0b152e2834685804b15aa16fc60185f9199218e431180f7018e29540378075153d01be5068249018e03dc4e08a55042a2a74037810d015a279a072c033141a342c53e80e51806342c16b847481cb342c07284a513620afc66486390c4602dc5738a9c81cb342c1328a3a81a32f942c540cd956a062c2c54067893e019a031c2fb02e22f2c03140c1893e11d2031c2fb090e15e42bf8062816f012c1138be7179635bc1fd83ff06820be431d4089809a15f42d18c4d0cde188c1a1849d036a03d41838aaf0986365404440b39b2e0432052c9c505ea2a0203cc0a500f100ce4f68033055628d203ac24d0802329403a81f0816305c4022407584de03fa022c04500e902b626b8bd309462ed40dd82bd034a047a048cc9d02f502061a582d280ff006460440778032014c5dc833903c20c5465b82d880bf128c02f40338066289a03ac0a104cd01be0cf85e10bd2) (ReplayFast.packedGroup 6 0x34600086a2819300046b940c580022fda060c0010cb502ce0008194815f000405740ad85120082026c04d0041002e006800b081e1024092810e803305e46318019178d015e6418be9079100e66928c9706b611a40ed8c82802b00541f082c1043e01e409780f501be0c1401c82b10fee11cc08080b1013a015c00780ad017502c666188ef026102b60a283bf04220362052c01b01b6035c09d8159020a018a036c01502f201b2013cc65004e12e2036c06d02d502760a18112811300546d6817302ea087c04f8c7d0606088c0d3847703a2071419a8241106d021e6be80ea80fb0004068407580f2023a037c1750946059c0d3811e80db00540b482a3038a068c02d40659b0e0ba202ec1751956057202cc0010231012e2738089066a02640d481a700c235f43fb81bf0551011e00d82c100ea0cd408640458002344a01bc049004100ce000865680570004116402980022e92010c58b00030c340148011024204d401b802b00660b0401080cb1ae2281407b8001141a00c40474037943600ce01980370052042417780111b5a05bc02c830d078600845b38a5114aa04d45e889ef189a19aa019c029006e0c341e18033146100de014810905de00446d6816f093a0c34537853d058204e403e813513fa01e4022805c806700a408482ef002236b40b7805904120ec41388a2c8063014c5974029806228340148cfb00de021c6b440298062039404e8011006207cc1448037003619dc0318029095e2f4c0194037806200441448065013a283401084990096030c5fc85890afa177433f8aab157201b441b81c1006e027409c80cb05920bd40234037948a27cc01b8a7e80db06fc5a9816d067e0814052806d14ed029609c82e1144d01960088499000e11ec15f804b00ca07cc0b1806317a61fdc1e3409d80222d5c00382bf0096348403181f300cb00c4072406382c2058c0d48166809700c41448062806300c40088065013a012c533811b031e06440c680ff18d207040d58ca716fa0d9443f409d802200840608049031e06440c68b6718d22bdc0e089d516fe08c40d58b8310fd012e0328031009602740328011006204e400f849d009a01240c78191031a02b415f80a4815b14f4008802116ae017403e89fd194e31a45fc80c4814b001c2c3831f0de21c2c374829f17aa09440e9409d8a7a004409c82ef05ea1274024809d005a161c059409d857e2ee402e404b806203bc09c804b05ee08241d9849d009a06445eb83010a1e17cc22685ab068e0774064404b809600c2032c011006233ec037808700ca012e0c8804a810f004409c82ef05ea0bec07e812902f23672032c2bb00ca03f41108049029501965f282e30c362ae409c84991a8a0b1c16b83271052001c69081fb034e0ad40834031827200c4008806501fa33ec17a857f00df00846d44065806204e424c80630186019453b826b1509019624c80c302720194016c2f500590196010857f148a0084037800114aa18641274063804204e4533809d05ea15fc5b340318042004400d803119f615f40008aab0c72053c6d44031857e2d5c008801b00421264018838d004a2c0c17780330186018c5248a8915162a1410483b102ad018e15f8b570042018c33940338022006c0194031857e2d5c010803100ca299a018c031057e2d5c00880210272126406180e3008e0bec69d8a5080630afc5ab80110042126401880c301c6011c032c063062d011e0108a4915122a2c33d8a848063299c5c7807c8053004400d82bf17e61a14177838d00522d5c023803114cd011e5f9868507da04e400f8499018604f419140318042018c5c84029804233ec2f28da8804304e4023802100522834027803105ea01bc51840318062286a023c031143600a40108087141a289c4f68065146100860238011029a06a43c28031093202c42b281fd19ea042c259837b01e200842814087808e31a41028029010d020661885de808f00c404e80c700520044023820501420a24040817902a20572040c0a5006202745f28139019634fa023c0111b0a00446318be50932020402382b90205020600880290272007c0d181a7191e06f40564047802204e400f8d7d01a500ce08e807c806300c4040803306720afc0148a0d144e011c5ab8011026628ca040c011006600a424c801b19122f943c2814d07c204bc15b816f0446133c1448cfb01d204a2019c03106620cd40408be50066042610f8010806700c419a833101020ce41938139059a0b3c182802508e60efc0088dad05da2d740848677033a00cc2d08d228213056c084408180ea02041678d10806300c45f28011057e049a09ec49906fe0dcc2634031857e00c4008812780360432018c01100520afc09c84990036029c5f9828900660bbc24e8c8916ae01f40188a671b5a028c0b78175008a0c4c1be89f8823b00c4533410d829a30140d4828e82171264008814d035212da069c0d301b62f7411c810c82131264638816319122f6410081038ac2310a076c561040103764778da11ac6152a056c1c5044a0acc1538102814308340a340298022059405c80ad021202840d581a7042204ec06980dd06fa05ac0b780288143059409c801f014203b40b9815f01e6016a076c0b9057a084409d8bde8143028405c8139003e126415c80230ac2094425984b706f603b2084c0a102ca)) (q (ReplayFast.packedGroup 6 0x36142698003001a2f1c003800f0002002412b80930065003e0ba822f02ba06741448082800f05d412d8d85045e05742698007001a006411a8c5309520bbc2568137186e000c10682b70566289c1e58041019e0fb428184e70002095401a854f067e0fe45b8861d007900360ba825b1b0a0834159800d036220da006cd8502ea08bc0ae819d001a3614106817504b608bc0ae819d09a6000c15b82b3008a000412b8033106e0fc40458141144e030455480c5015600a2006c02b13a10016008801300460074002819d00420624021801f001a289c6448163001e0c7c01682890e1600043fb81e2800b0034513801f19120c7c0168005012e2832002c0050dd206ac01f802f00c5004e008801313750036024800d003b005c00e404980060124021800300020334540404783f60552017c055056204fc3fb8032801700bc229800a804b005c0d58c711816014c6538001008e0804002827304fa009403d81c300d233e2024c0d11419011e00b8ce5194e05d41d140419916314c020831c808b0a2402c404182f20104629402b815e031200dc02b003500f6027804913b500ee0dc81bd057900e61b2832a80370afc00d800e800b001458c4033800a077a018c005156500be0028b1c804f0014087400f800a003a012c005022d00660ba80d6802b0acc071400d95fe00160178011011a00ec05e800d002a20dc158800502da0a7415280310176044c08080790032023200ec0d50041005601d80bd005e00f40088013002a003402b8471192e0fc4623846d0096011409681750176000400e8c2b004e0214089401d807602f4017803d0022004c00a800d00ae11c4025804503fa059c0de81bf0071005600a8019805e042418180110096004c01d80bd0032029c6ba8024802b0044017803b017a005407380bb0066007200ac011005e01140258175000a005410040458022012c0d8800502c606740228167037a329c023807500b1011e06380b700b1011600880050352058a006c08d00220034017ca27005e023201ec00519120042017c03d0075003608483031b5a05cc01d80bd008a00bc0068d01008d012e00283e0808f00740084045802200ec05e80bb02120c0c1828031000a03d4088812f08e6029c15887f70202027201fc15b02d6321c0b4403b940a02e4056403182120c0c18280050d0602c2012c00507c205d405d8025000a0f8406f8173005e03d403b8014805f001464480a3021200345ab8c7d00620cd40174031821231f40068b57000a0b6404c89ff035211dc10d402f80ee01c404482130a350096019803b012a0cd407d401d800a003460283e102ea2dfc088804a803307046348013026a088404d40018002007402384a3002200642c38b0715ce009401b89e6804b286c1c9804501b5008e02689ec803b011c0088019003a023c012401d80220064009801d008e000401082af01aa0c6c069401d8022007400c80470946139403081a90ac2094403f401d834605cc02d401980a606ac00b8ce5194e302c03e89d318e205cc5c1826904020ac4091883b00de00746208c690432139402f40098582050405f82e905da0e040c34001944e011c1e180e1002229bc00080190012001405c8c8907c2015c0ba803f0356329c100827d056220ec57e806f010201aa00cc01114de0f0c1608047094600c401781790186318c036815300aa2df4249830b067a12bc011805d003100be160801100620384023806506e200bc2b0825118b2153a017c047002229bc160803101c210e4032837100220b0401f8c59064a0f24641814d16360242000c01114de0b0457183c3094608dc000805d096e2bac2b08b810a92151c00c81130146038c083400180220b0457183c3046e29bc251819d034606a40438001161e030c631806d178e3224102815300aa06c4629802f0282024c0ef824303e217d455480b2810f02e4043400181c2011c50d89ad145a032c0004087802206a407080a102d605d4043408f8022128c271855f034603cc0fd80a881072f1c0d8805880c301840b5817502ce13941f3407f81b21542012c0f9004901f60088aef0946005c65384b718e203b2023c033002100ee5ae81408067006c03e8bb10066011c0848dad060a2f0c5bf811502ea00ec5c184330a9d011e15f8b5700fa00cc5d8808300fe01e400d84a3039a0d645708063195a01d406e838d0026011c102816d011e02e4052408f982e104c08983f904bd01fe009801b057e2df459681c1016a20dc19c8c790129011e5d881cd0106006c251807506b22b840a88062806701f400982bf16ae04ac00d82d9160601fc198803301722cb43c28047011e018c19181f3186a08145c6403380fa36b4009801b05b20cc403f8d7502de0afc5ab80330382025441b403380362c0c177807f00260afc5ab8bb1025627b401980c880fb029c03e809f05b62e7c00984e3014e006c5be842d07c2039416c8083016903966208c79012a01ba064c9c11366032406dc2af0041032606489ae813f029c00d80db021236b41828303013e05d40b9803b00de2e0c15880e30202044a019c0330b3231b44f389e313d203244ea40e385620a946be409580aa06f404a40db814e03fc01040d9896e12cc1bd8c5881af3204249403b8d0600ea057c58f015d00060008298807b000401e40978002025a069c0010d31) (q (ReplayFast.packedGroup 1 0x329c00180ad006200fc5be8017000e00e40128001008e00540058066800f0144209816d007609f4039808b004d000e0ba8ce502ea096c15b82b3026e) (ReplayFast.packedGroup 0 0x22006c01180050022000401b89ce8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18555 : (runProg 6 (evenMask 217) (s18555,get4 s18555 0) p18555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h21 h37 h50 h51 h57 h67 h74 h83 h85 h89 h101 h105 h114 h115 h118 h127
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u16 := (R (R (R (R Z6201 u10 10) u37 37) u74 74) u101 101)
  have u80 := (R (R (R (R Z6202 u10 10) u37 37) u74 74) u101 101)
  have u64 := (R (R (R (R Z6203 u10 10) u37 37) u74 74) u101 101)
  have u128 := (R (R (R (R Z6204 u10 10) u37 37) u74 74) u101 101)
  have u25 := (R (R (R (R (R Z7240 u10 10) u37 37) u74 74) u89 89) u101 101)
  have u41 := (R (R (R (R (R Z7265 u10 10) u37 37) u74 74) u101 101) u105 105)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have good : Claims4 f s18555 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z5129,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z7178 u10 10) u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u41 Z2314 41),Z3575⟩,⟨⟨Z308,Z5423,Z308,Z308⟩,⟨(R u96 Z1559 96),(R (R Z7747 u37 37) u101 101),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2645,Z3858⟩,⟨⟨Z648,Z5623,Z648,Z648⟩,Z1843,(R Z2997 u114 114),Z4444⟩,⟨⟨(R u83 Z1024 83),Z5796,(R u83 Z1024 83),(R u83 Z1024 83)⟩,(R u112 Z2074 112),Z3321,Z4973⟩⟩,⟨⟨⟨Z158,Z5173,Z158,Z158⟩,⟨(R u32 Z1419 32),(R (R Z7254 u10 10) u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2361 48),Z3649⟩,⟨⟨Z354,(R Z5453 u127 127),Z354,Z354⟩,⟨(R u96 Z1601 96),(R (R Z7817 u37 37) u101 101),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u118 (R u113 Z2708 113) 118),Z3880⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z5654,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,Z1868,Z3054,Z4600⟩,⟨⟨Z1133,(R Z5852 u127 127),Z1133,Z1133⟩,(R (R Z2186 u74 74) u105 105),Z3375,Z5005⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5250,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1458 96),(R (R Z7292 u10 10) u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2403 48),Z3716⟩,⟨⟨Z519,Z5501,Z519,Z519⟩,(R u113 (R u65 Z1701 65) 113),Z2807,Z4156⟩,⟨⟨Z765,Z5685,Z765,Z765⟩,Z1984,Z3109,Z4737⟩,⟨⟨(R u83 Z1193 83),(R (R Z6860 u37 37) u101 101),(R u83 Z1193 83),(R u83 Z1193 83)⟩,Z2234,Z3451,Z5030⟩⟩,⟨⟨⟨Z267,Z5342,Z267,Z267⟩,⟨(R u32 Z1521 32),Z7451,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2458 48),Z3774⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z5592,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R u113 Z2921 113),Z4296⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5732,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,(R u48 Z2035 48),(R u118 Z3193 118),Z4914⟩,⟨⟨(R u96 Z1241 96),(R (R Z7001 u37 37) u101 101),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2260 48),Z3495,Z5089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5141,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u25 Z1376 25),(R (R Z7186 u10 10) u74 74),(R u25 Z1376 25),(R u25 Z1376 25)⟩,(R (R Z2342 u101 101) u105 105),Z3616⟩,⟨⟨(R Z326 u3 3),Z5434,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1572,(R (R Z7773 u37 37) u101 101),Z1572,Z1572⟩,Z2671,Z3863⟩,⟨⟨Z658,(R Z5631 u127 127),Z658,Z658⟩,Z1848,Z3006,Z4508⟩,⟨⟨(R u21 Z1050 21),Z5805,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),Z3325,Z4981⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R Z5186 u127 127),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u32 Z1430 32),(R (R Z7259 u10 10) u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2375 112),Z3679⟩,⟨⟨(R Z375 u16 16),Z5467,(R Z375 u16 16),(R Z375 u16 16)⟩,(R Z1624 u127 127),(R u118 Z2764 118),Z3884⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z5663,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,Z1937,Z3081,Z4632⟩,⟨⟨(R u118 Z1139 118),(R (R Z6740 u37 37) u101 101),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R u41 Z2192 41),Z3399,Z5014⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R Z5267 u127 127),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u25 (R u21 Z1483 21) 25),(R (R Z7362 u37 37) u101 101),(R u25 (R u21 Z1483 21) 25),(R u25 (R u21 Z1483 21) 25)⟩,(R u48 Z2407 48),Z3758⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5554,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z2835 u115 115) u127 127),Z4212⟩,⟨⟨(R Z772 u80 80),Z5693,(R Z772 u80 80),(R Z772 u80 80)⟩,Z2002,Z3138,Z4828⟩,⟨⟨(R u32 Z1206 32),(R (R Z6893 u37 37) u101 101),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R Z2238 u105 105),Z3456,Z5040⟩⟩,⟨⟨⟨Z286,Z5357,Z286,Z286⟩,⟨(R u32 Z1531 32),Z7522,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2473 112),Z3799⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z5600,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,(R (R Z1814 u67 67) u115 115),Z2946,Z4332⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5738,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,(R u48 Z2045 48),(R Z3207 u128 128),Z4924⟩,⟨⟨(R u96 Z1247 96),(R (R Z7014 u37 37) u101 101),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2274 112),Z3524,Z5096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5155,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u83 Z1403 83),(R (R Z7200 u10 10) u74 74),(R u83 Z1403 83),(R u83 Z1403 83)⟩,(R (R Z2347 u101 101) u105 105),Z3632⟩,⟨⟨Z341,Z5438,Z341,Z341⟩,⟨(R u32 Z1576 32),(R (R Z7805 u37 37) u101 101),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R (R Z2675 u114 114) u115 115),Z3869⟩,⟨⟨Z666,(R Z5637 u127 127),Z666,Z666⟩,Z1853,Z3028,Z4532⟩,⟨⟨(R u21 Z1062 21),(R Z5822 u127 127),(R u21 Z1062 21),(R u21 Z1062 21)⟩,(R u41 Z2141 41),Z3333,(R Z4990 u127 127)⟩⟩,⟨⟨⟨Z181,Z5214,Z181,Z181⟩,⟨(R u96 Z1444 96),(R (R (R (R Z7269 u10 10) u37 37) u74 74) u101 101),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2385 112),Z3699⟩,⟨⟨Z380,Z5475,Z380,Z380⟩,(R u96 Z1643 96),(R u118 (R Z2781 u114 114) 118),Z3988⟩,⟨⟨Z735,Z5670,Z735,Z735⟩,(R u118 Z1962 118),Z3094,(R Z4672 u127 127)⟩,⟨⟨Z1148,(R (R Z6761 u10 10) u74 74),Z1148,Z1148⟩,(R u41 Z2205 41),Z3432,(R Z5020 u127 127)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5297 u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1502,(R (R Z7371 u37 37) u101 101),Z1502,Z1502⟩,(R u112 Z2428 112),Z3762⟩,⟨⟨Z557,(R Z5571 u127 127),Z557,Z557⟩,(R Z1759 u114 114),(R (R Z2861 u54 54) u64 64),Z4232⟩,⟨⟨Z883,(R Z5701 u127 127),Z883,Z883⟩,Z2021,Z3156,Z4883⟩,⟨⟨(R u32 Z1215 32),(R (R Z6911 u10 10) u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2243 48),Z3463,(R Z5046 u127 127)⟩⟩,⟨⟨⟨Z290,Z5383,Z290,Z290⟩,⟨(R u32 Z1535 32),(R (R Z7542 u37 37) u101 101),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2481 112),Z3829⟩,⟨⟨Z621,Z5610,Z621,Z621⟩,Z1819,Z2975,Z4384⟩,⟨⟨Z1005,Z5759,Z1005,Z1005⟩,(R u112 Z2058 112),(R Z3233 u64 64),Z4931⟩,⟨⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R Z7087 u37 37) u101 101),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,(R u112 Z2281 112),Z3553,Z5118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5160,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1409 u89 89),(R (R Z7248 u10 10) u74 74),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u48 Z2351 48),Z3641⟩,⟨⟨(R Z349 u67 67),Z5444,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1581 32),(R (R Z7813 u37 37) u101 101),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2681,Z3875⟩,⟨⟨Z670,Z5645,Z670,Z670⟩,Z1863,(R (R Z3047 u115 115) u127 127),Z4572⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z5841,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,Z2179,Z3351,Z4995⟩⟩,⟨⟨⟨Z187,Z5241,Z187,Z187⟩,⟨(R u96 Z1451 96),(R (R Z7282 u10 10) u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2389 112),Z3706⟩,⟨⟨(R u65 Z443 65),Z5492,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1649 96),(R u118 (R Z2786 u114 114) 118),Z4088⟩,⟨⟨Z761,Z5674,Z761,Z761⟩,(R u118 Z1969 118),(R Z3103 u128 128),Z4704⟩,⟨⟨(R u83 Z1180 83),Z6800,(R u83 Z1180 83),(R u83 Z1180 83)⟩,Z2224,Z3437,Z5024⟩⟩,⟨⟨⟨Z247,Z5314,Z247,Z247⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7376 u37 37) u101 101),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u112 Z2434 112),Z3767⟩,⟨⟨(R Z563 u67 67),Z5588,(R Z563 u67 67),(R Z563 u67 67)⟩,(R Z1763 u114 114),(R u118 Z2869 118),Z4272⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5718,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R Z2025 u101 101),(R Z3181 u64 64),Z4908⟩,⟨⟨(R u96 Z1232 96),(R (R Z6938 u37 37) u101 101),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2253 48),Z3488,Z5060⟩⟩,⟨⟨⟨Z297,Z5398,Z297,Z297⟩,⟨(R u96 Z1549 96),(R (R Z7742 u37 37) u101 101),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2516 113),Z3852⟩,⟨⟨Z633,(R Z5616 u127 127),Z633,Z633⟩,Z1827,Z2991,Z4416⟩,⟨⟨(R u83 Z1019 83),Z5777,(R u83 Z1019 83),(R u83 Z1019 83)⟩,(R u112 Z2067 112),Z3317,Z4957⟩,⟨⟨(R Z1333 u10 10),(R (R Z7148 u37 37) u101 101),(R Z1333 u10 10),(R Z1333 u10 10)⟩,Z2295,Z3560,Z5125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5131,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1359 u74 74),(R (R Z7179 u10 10) u74 74),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R Z2319 u37 37),Z3579⟩,⟨⟨Z309,Z5431,Z309,Z309⟩,⟨(R u96 Z1560 96),Z7758,(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2648,Z3860⟩,⟨⟨Z650,(R Z5624 u127 127),Z650,Z650⟩,Z1845,(R Z2998 u114 114),Z4452⟩,⟨⟨(R u83 Z1025 83),Z5797,(R u83 Z1025 83),(R u83 Z1025 83)⟩,(R u112 Z2076 112),Z3322,Z4974⟩⟩,⟨⟨⟨Z159,Z5176,Z159,Z159⟩,⟨(R u32 Z1420 32),(R (R Z7255 u10 10) u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2362 48),Z3651⟩,⟨⟨Z356,Z5458,Z356,Z356⟩,(R u96 Z1603 96),(R u118 (R u113 Z2712 113) 118),Z3881⟩,⟨⟨Z705,Z5656,Z705,Z705⟩,Z1869,(R Z3075 u64 64),Z4604⟩,⟨⟨(R u118 Z1134 118),Z5855,(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R (R Z2187 u74 74) u105 105),Z3384,Z5006⟩⟩,⟨⟨⟨Z194,Z5251,Z194,Z194⟩,⟨Z1466,(R (R Z7312 u37 37) u101 101),Z1466,Z1466⟩,(R u48 Z2404 48),Z3719⟩,⟨⟨Z522,Z5515,Z522,Z522⟩,Z1712,(R Z2813 u51 51),Z4164⟩,⟨⟨Z766,Z5687,Z766,Z766⟩,Z1996,Z3121,Z4743⟩,⟨⟨Z1194,(R (R Z6861 u37 37) u101 101),Z1194,Z1194⟩,Z2235,Z3452,(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5343,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1522 32),(R (R Z7453 u37 37) u101 101),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2462 48),Z3793⟩,⟨⟨(R Z590 u16 16),Z5596,(R Z590 u16 16),(R Z590 u16 16)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R u113 Z2924 113),Z4308⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5733,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,(R u48 Z2038 48),(R u118 Z3201 118),Z4916⟩,⟨⟨(R u96 Z1242 96),(R (R Z7010 u37 37) u101 101),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2261 48),Z3496,Z5090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5147 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1385 u19 19),(R (R Z7193 u10 10) u74 74),(R Z1385 u19 19),(R Z1385 u19 19)⟩,(R (R Z2343 u101 101) u105 105),Z3618⟩,⟨⟨Z334,Z5435,Z334,Z334⟩,⟨(R u32 Z1573 32),(R (R Z7774 u37 37) u101 101),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2672,Z3864⟩,⟨⟨Z659,Z5632,Z659,Z659⟩,Z1850,Z3018,Z4516⟩,⟨⟨(R u21 Z1051 21),Z5809,(R u21 Z1051 21),(R u21 Z1051 21)⟩,(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),Z3326,Z4982⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z5192 u127 127),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1431 32),(R (R Z7263 u10 10) u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2376 112),Z3680⟩,⟨⟨(R Z377 u16 16),Z5468,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u32 Z1632 32),(R u118 Z2774 118),Z3885⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z5665,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,(R (R Z1945 u37 37) u54 54),Z3086,Z4652⟩,⟨⟨(R u118 Z1140 118),(R (R Z6754 u10 10) u74 74),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u41 Z2201 41),Z3424,Z5015⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5278,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u25 (R u21 Z1484 21) 25),Z7367,(R u25 (R u21 Z1484 21) 25),(R u25 (R u21 Z1484 21) 25)⟩,(R u48 Z2408 48),Z3759⟩,⟨⟨Z544,Z5566,Z544,Z544⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z2838 u115 115) u127 127),Z4216⟩,⟨⟨(R Z773 u80 80),Z5696,(R Z773 u80 80),(R Z773 u80 80)⟩,Z2009,(R Z3152 u127 127),(R Z4837 u127 127)⟩,⟨⟨(R u32 Z1209 32),(R (R Z6902 u10 10) u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R Z2239 u105 105),Z3458,(R Z5041 u127 127)⟩⟩,⟨⟨⟨Z287,Z5375,Z287,Z287⟩,⟨(R u32 Z1532 32),(R (R Z7523 u37 37) u101 101),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2474 112),Z3800⟩,⟨⟨(R Z616 u80 80),Z5601,(R Z616 u80 80),(R Z616 u80 80)⟩,(R (R Z1815 u67 67) u115 115),Z2965,Z4336⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5741,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,(R u48 Z2047 48),Z3222,Z4927⟩,⟨⟨(R u25 Z1255 25),(R (R Z7015 u37 37) u101 101),(R u25 Z1255 25),(R u25 Z1255 25)⟩,(R u112 Z2275 112),Z3525,(R Z5101 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z5156 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u83 Z1404 83),(R (R Z7205 u10 10) u74 74),(R u83 Z1404 83),(R u83 Z1404 83)⟩,Z2348,Z3633⟩,⟨⟨Z346,Z5439,Z346,Z346⟩,⟨(R u32 Z1578 32),(R (R Z7806 u37 37) u101 101),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R (R Z2676 u114 114) u115 115),Z3872⟩,⟨⟨Z667,Z5638,Z667,Z667⟩,Z1856,Z3029,Z4536⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5826,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,(R u41 Z2144 41),Z3335,Z4992⟩⟩,⟨⟨⟨Z184,Z5228,Z184,Z184⟩,⟨(R u96 Z1445 96),(R (R (R (R Z7270 u10 10) u37 37) u74 74) u101 101),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2386 112),Z3701⟩,⟨⟨(R Z403 u80 80),Z5476,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u96 Z1644 96),(R u118 (R Z2782 u114 114) 118),Z4012⟩,⟨⟨(R Z747 u16 16),(R Z5671 u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u118 Z1966 118),(R Z3099 u128 128),Z4676⟩,⟨⟨(R u21 Z1151 21),(R (R Z6771 u37 37) u101 101),(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2209,Z3433,Z5021⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5301,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1508,(R (R Z7373 u37 37) u101 101),Z1508,Z1508⟩,(R u112 Z2429 112),Z3763⟩,⟨⟨(R Z559 u67 67),Z5575,(R Z559 u67 67),(R Z559 u67 67)⟩,Z1760,(R Z2865 u64 64),Z4236⟩,⟨⟨Z894,(R Z5707 u127 127),Z894,Z894⟩,Z2022,(R Z3157 u127 127),Z4887⟩,⟨⟨(R u32 Z1218 32),(R (R Z6914 u10 10) u74 74),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2247 48),Z3464,Z5049⟩⟩,⟨⟨⟨Z294,Z5384,Z294,Z294⟩,⟨(R u96 Z1546 96),(R (R Z7543 u37 37) u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3830⟩,⟨⟨Z622,Z5611,Z622,Z622⟩,Z1821,Z2976,Z4396⟩,⟨⟨(R u83 Z1016 83),Z5768,(R u83 Z1016 83),(R u83 Z1016 83)⟩,(R u112 Z2061 112),(R Z3234 u64 64),Z4935⟩,⟨⟨Z1307,(R (R Z7129 u37 37) u101 101),Z1307,Z1307⟩,(R u112 Z2285 112),Z3555,Z5120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5163,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1413,(R (R (R (R Z7249 u10 10) u37 37) u74 74) u101 101),Z1413,Z1413⟩,(R u48 Z2352 48),Z3642⟩,⟨⟨(R Z351 u67 67),Z5445,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1582 32),(R (R Z7814 u37 37) u101 101),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u49 Z2692 49),Z3876⟩,⟨⟨(R (R Z692 u10 10) u16 16),(R Z5646 u127 127),(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,Z1865,(R (R Z3050 u115 115) u127 127),Z4584⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),(R Z5842 u127 127),(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,(R Z2183 u105 105),Z3352,Z4997⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5242,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1452 96),(R (R Z7287 u10 10) u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2390 112),Z3708⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R Z5493 u127 127),(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,(R u96 Z1652 96),Z2787,Z4100⟩,⟨⟨Z762,Z5678,Z762,Z762⟩,(R u118 Z1970 118),(R Z3104 u128 128),(R Z4708 u127 127)⟩,⟨⟨(R u83 Z1181 83),(R (R Z6840 u37 37) u101 101),(R u83 Z1181 83),(R u83 Z1181 83)⟩,Z2225,Z3439,Z5027⟩⟩,⟨⟨⟨Z261,Z5320,Z261,Z261⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z7403 u37 37) u101 101),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u112 Z2436 112),Z3769⟩,⟨⟨(R Z564 u67 67),Z5589,(R Z564 u67 67),(R Z564 u67 67)⟩,Z1765,(R u118 Z2870 118),Z4276⟩,⟨⟨Z920,Z5719,Z920,Z920⟩,(R Z2027 u101 101),(R (R Z3182 u54 54) u64 64),Z4909⟩,⟨⟨(R u96 Z1235 96),Z6944,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2254 48),Z3489,Z5061⟩⟩,⟨⟨⟨Z298,Z5403,Z298,Z298⟩,⟨(R u96 Z1556 96),(R (R Z7744 u37 37) u101 101),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2518 113),Z3854⟩,⟨⟨Z634,Z5618,Z634,Z634⟩,Z1828,(R Z2993 u114 114),Z4428⟩,⟨⟨(R u83 Z1021 83),Z5781,(R u83 Z1021 83),(R u83 Z1021 83)⟩,(R u112 Z2070 112),Z3318,Z4959⟩,⟨⟨Z1348,(R (R Z7149 u37 37) u101 101),Z1348,Z1348⟩,(R u41 Z2302 41),Z3561,(R Z5126 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5137 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1360,(R (R (R (R Z7180 u10 10) u37 37) u74 74) u101 101),Z1360,Z1360⟩,Z2331,Z3613⟩,⟨⟨Z310,Z5432,Z310,Z310⟩,⟨(R u96 Z1561 96),(R (R Z7770 u37 37) u101 101),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R Z2651 u50 50) u51 51),Z3861⟩,⟨⟨Z654,Z5625,Z654,Z654⟩,Z1846,Z2999,Z4476⟩,⟨⟨Z1041,Z5800,Z1041,Z1041⟩,(R u41 Z2084 41),Z3323,Z4979⟩⟩,⟨⟨⟨Z160,(R Z5177 u127 127),Z160,Z160⟩,⟨(R u32 Z1424 32),(R (R Z7256 u10 10) u74 74),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2363 48),Z3656⟩,⟨⟨Z365,(R Z5463 u127 127),Z365,Z365⟩,(R u96 Z1604 96),(R u113 Z2718 113),Z3882⟩,⟨⟨Z706,Z5657,Z706,Z706⟩,Z1870,(R Z3077 u64 64),Z4616⟩,⟨⟨(R u118 Z1137 118),(R Z5862 u127 127),(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z2189,Z3394,Z5007⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5256,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u25 (R u21 Z1477 21) 25),(R (R Z7354 u37 37) u101 101),(R u25 (R u21 Z1477 21) 25),(R u25 (R u21 Z1477 21) 25)⟩,(R u48 Z2405 48),Z3733⟩,⟨⟨Z531,Z5516,Z531,Z531⟩,Z1723,Z2823,Z4172⟩,⟨⟨Z769,Z5691,Z769,Z769⟩,(R Z1998 u37 37),(R Z3131 u57 57),Z4744⟩,⟨⟨(R Z1198 u85 85),(R (R Z6862 u37 37) u101 101),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R Z2236 u105 105),Z3454,Z5036⟩⟩,⟨⟨⟨Z277,Z5347,Z277,Z277⟩,⟨(R u32 Z1523 32),(R (R Z7462 u37 37) u101 101),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3794⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R Z5597 u127 127),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R u113 Z2930 113),Z4320⟩,⟨⟨(R u83 Z967 83),Z5736,(R u83 Z967 83),(R u83 Z967 83)⟩,(R u48 Z2039 48),(R u118 Z3202 118),Z4919⟩,⟨⟨(R u96 Z1244 96),(R (R Z7012 u37 37) u101 101),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2269 112),Z3521,Z5092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5150,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u83 Z1394 83),(R (R (R (R Z7194 u10 10) u37 37) u74 74) u101 101),(R u83 Z1394 83),(R u83 Z1394 83)⟩,(R Z2344 u105 105),Z3619⟩,⟨⟨Z335,Z5436,Z335,Z335⟩,⟨(R u32 Z1574 32),(R (R Z7775 u37 37) u101 101),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2673,Z3866⟩,⟨⟨Z660,Z5633,Z660,Z660⟩,Z1851,(R (R Z3023 u51 51) u57 57),Z4520⟩,⟨⟨(R u21 Z1052 21),(R Z5816 u127 127),(R u21 Z1052 21),(R u21 Z1052 21)⟩,Z2136,Z3327,Z4985⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5208,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1432 32),(R (R (R (R Z7266 u10 10) u37 37) u74 74) u101 101),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2377 112),Z3688⟩,⟨⟨(R Z378 u16 16),(R Z5472 u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u32 Z1636 32),(R u118 Z2775 118),Z3886⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z5666,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,(R Z1946 u37 37),Z3088,Z4656⟩,⟨⟨(R u118 Z1141 118),(R (R (R (R Z6756 u10 10) u37 37) u74 74) u101 101),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R u41 Z2203 41),Z3427,Z5016⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5292,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u25 Z1485 25),Z7368,(R u25 Z1485 25),(R u25 Z1485 25)⟩,(R u48 Z2409 48),Z3760⟩,⟨⟨Z545,Z5567,Z545,Z545⟩,Z1749,(R (R Z2839 u115 115) u127 127),Z4220⟩,⟨⟨(R Z774 u80 80),(R Z5697 u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,Z2010,(R Z3153 u127 127),Z4840⟩,⟨⟨(R u32 Z1210 32),(R (R Z6907 u10 10) u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R Z2241 u105 105),Z3460,Z5042⟩⟩,⟨⟨⟨Z288,Z5377,Z288,Z288⟩,⟨(R u32 Z1533 32),Z7525,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2477 112),Z3823⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z5602,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,(R (R Z1817 u67 67) u115 115),(R (R Z2970 u50 50) u57 57),Z4344⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R Z5742 u127 127),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,(R u48 Z2048 48),Z3223,Z4929⟩,⟨⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R (R (R Z7045 u10 10) u37 37) u74 74) u101 101),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,(R u112 Z2279 112),Z3536,Z5116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5158,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1405,(R (R (R (R Z7207 u10 10) u37 37) u74 74) u101 101),Z1405,Z1405⟩,(R u48 Z2349 48),Z3637⟩,⟨⟨(R Z347 u67 67),Z5440,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1579 32),(R (R Z7807 u37 37) u101 101),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2677 u114 114) u115 115),Z3873⟩,⟨⟨Z668,Z5641,Z668,Z668⟩,Z1858,Z3035,Z4564⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),(R Z5837 u127 127),(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,(R Z2162 u10 10),Z3337,Z4993⟩⟩,⟨⟨⟨Z185,Z5235,Z185,Z185⟩,⟨(R u96 Z1446 96),(R (R (R (R Z7271 u10 10) u37 37) u74 74) u101 101),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2387 112),Z3703⟩,⟨⟨(R Z404 u80 80),Z5488,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 Z1645 96),(R u118 (R Z2783 u114 114) 118),Z4028⟩,⟨⟨(R Z748 u16 16),Z5672,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u118 Z1967 118),(R Z3100 u128 128),Z4688⟩,⟨⟨(R u21 Z1164 21),Z6796,(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2214,Z3434,Z5022⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5306 u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z7374 u37 37) u101 101),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u112 Z2431 112),Z3764⟩,⟨⟨(R Z560 u67 67),Z5579,(R Z560 u67 67),(R Z560 u67 67)⟩,(R Z1761 u114 114),(R (R Z2866 u54 54) u64 64),Z4248⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5710,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z2023,Z3164,Z4892⟩,⟨⟨(R u32 Z1221 32),(R (R Z6924 u37 37) u101 101),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2248 48),Z3465,(R Z5050 u127 127)⟩⟩,⟨⟨⟨Z295,Z5385,Z295,Z295⟩,⟨(R u96 Z1547 96),(R (R Z7545 u37 37) u101 101),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3831⟩,⟨⟨Z628,Z5612,Z628,Z628⟩,Z1822,Z2984,Z4400⟩,⟨⟨(R u83 Z1017 83),Z5772,(R u83 Z1017 83),(R u83 Z1017 83)⟩,(R u112 Z2064 112),(R Z3235 u64 64),Z4953⟩,⟨⟨(R u25 Z1312 25),(R (R Z7137 u37 37) u101 101),(R u25 Z1312 25),(R u25 Z1312 25)⟩,(R u112 Z2286 112),Z3557,Z5121⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),(R Z5164 u127 127),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u32 Z1414 32),(R (R Z7251 u10 10) u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2359 48),Z3644⟩,⟨⟨(R Z352 u67 67),Z5447,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1599 96),(R (R Z7815 u37 37) u101 101),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u49 (R u21 Z2694 21) 49),Z3878⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R Z5652 u127 127),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,Z1866,(R (R Z3051 u115 115) u127 127),(R Z4588 u127 127)⟩,⟨⟨Z1095,Z5845,Z1095,Z1095⟩,(R (R Z2184 u74 74) u105 105),Z3359,Z5000⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5248,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1456 96),(R (R Z7289 u10 10) u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2401,Z3710⟩,⟨⟨Z512,Z5494,Z512,Z512⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2795,Z4116⟩,⟨⟨Z763,(R Z5679 u127 127),Z763,Z763⟩,(R Z1972 u101 101),Z3105,(R Z4732 u127 127)⟩,⟨⟨(R u83 Z1191 83),(R (R Z6857 u37 37) u101 101),(R u83 Z1191 83),(R u83 Z1191 83)⟩,Z2232,Z3445,(R Z5028 u127 127)⟩⟩,⟨⟨⟨Z262,Z5321,Z262,Z262⟩,⟨Z1519,Z7410,Z1519,Z1519⟩,(R u48 Z2456 48),Z3771⟩,⟨⟨Z565,Z5590,Z565,Z565⟩,Z1770,(R u118 Z2878 118),Z4280⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5723,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z2030,(R (R Z3184 u54 54) u64 64),Z4911⟩,⟨⟨(R u96 Z1236 96),Z6945,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2255 48),Z3491,Z5064⟩⟩,⟨⟨⟨Z299,Z5418,Z299,Z299⟩,⟨(R u96 Z1557 96),(R (R Z7745 u37 37) u101 101),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z3855⟩,⟨⟨Z638,Z5619,Z638,Z638⟩,Z1831,(R Z2994 u114 114),Z4432⟩,⟨⟨(R u83 Z1022 83),(R Z5782 u127 127),(R u83 Z1022 83),(R u83 Z1022 83)⟩,(R u112 Z2071 112),Z3319,Z4960⟩,⟨⟨Z1351,(R (R Z7150 u37 37) u101 101),Z1351,Z1351⟩,(R u41 Z2307 41),Z3566,Z5127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5138,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u25 Z1372 25),(R (R Z7185 u10 10) u74 74),(R u25 Z1372 25),(R u25 Z1372 25)⟩,Z2337,Z3614⟩,⟨⟨Z320,Z5433,Z320,Z320⟩,⟨Z1570,(R (R Z7772 u37 37) u101 101),Z1570,Z1570⟩,(R (R Z2652 u50 50) u51 51),Z3862⟩,⟨⟨Z656,Z5626,Z656,Z656⟩,Z1847,Z3005,Z4492⟩,⟨⟨(R u21 Z1044 21),(R Z5801 u127 127),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),Z3324,Z4980⟩⟩,⟨⟨⟨Z161,Z5181,Z161,Z161⟩,⟨(R u32 Z1425 32),(R (R (R (R Z7257 u10 10) u37 37) u74 74) u101 101),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2364 48),Z3675⟩,⟨⟨Z366,Z5466,Z366,Z366⟩,(R u96 Z1606 96),(R u118 Z2762 118),Z3883⟩,⟨⟨Z707,Z5658,Z707,Z707⟩,Z1924,Z3080,(R Z4620 u127 127)⟩,⟨⟨Z1138,(R Z5868 u127 127),Z1138,Z1138⟩,(R u41 Z2191 41),Z3395,Z5012⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5263,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u25 Z1479 25),Z7360,(R u25 Z1479 25),(R u25 Z1479 25)⟩,(R u48 Z2406 48),Z3756⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5535,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z2834 u115 115) u127 127),Z4192⟩,⟨⟨(R Z771 u80 80),(R Z5692 u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,(R Z2001 u37 37),Z3137,Z4800⟩,⟨⟨(R u32 Z1203 32),Z6891,(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R Z2237 u105 105),Z3455,Z5037⟩⟩,⟨⟨⟨Z284,Z5352,Z284,Z284⟩,⟨(R u32 Z1530 32),(R (R Z7467 u37 37) u101 101),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2472 112),Z3797⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z5598,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,Z1796,(R (R Z2942 u89 89) u105 105),Z4328⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),(R Z5737 u127 127),(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,(R u48 Z2041 48),(R u118 Z3204 118),Z4923⟩,⟨⟨(R u96 Z1245 96),(R (R Z7013 u37 37) u101 101),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2273 112),Z3522,Z5093⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z5151,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u83 Z1395 83),(R (R Z7199 u10 10) u74 74),(R u83 Z1395 83),(R u83 Z1395 83)⟩,(R (R Z2346 u101 101) u105 105),Z3620⟩,⟨⟨Z336,Z5437,Z336,Z336⟩,⟨(R u32 Z1575 32),(R (R Z7804 u37 37) u101 101),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2674,Z3868⟩,⟨⟨Z665,Z5636,Z665,Z665⟩,Z1852,(R (R Z3025 u51 51) u57 57),Z4528⟩,⟨⟨(R u21 Z1058 21),Z5817,(R u21 Z1058 21),(R u21 Z1058 21)⟩,(R u41 Z2138 41),Z3328,Z4989⟩⟩,⟨⟨⟨Z180,Z5209,Z180,Z180⟩,⟨(R u96 Z1440 96),(R (R (R (R Z7268 u10 10) u37 37) u74 74) u101 101),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2378 112),Z3697⟩,⟨⟨(R Z379 u16 16),Z5474,(R Z379 u16 16),(R Z379 u16 16)⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R u118 Z2776 118),Z3976⟩,⟨⟨Z724,Z5667,Z724,Z724⟩,(R Z1950 u54 54),Z3092,Z4668⟩,⟨⟨(R Z1142 u85 85),(R (R Z6758 u10 10) u74 74),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u41 Z2204 41),Z3428,Z5019⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5296,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u21 Z1486 21),Z7369,(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u48 Z2411 48),Z3761⟩,⟨⟨Z550,Z5570,Z550,Z550⟩,Z1751,Z2840,Z4228⟩,⟨⟨(R Z775 u80 80),Z5700,(R Z775 u80 80),(R Z775 u80 80)⟩,Z2020,(R Z3155 u127 127),Z4861⟩,⟨⟨(R u32 Z1212 32),(R (R (R (R Z6909 u10 10) u37 37) u74 74) u101 101),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2242,Z3462,Z5045⟩⟩,⟨⟨⟨Z289,Z5382,Z289,Z289⟩,⟨(R u32 Z1534 32),(R (R Z7531 u37 37) u101 101),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2478 112),Z3825⟩,⟨⟨Z618,Z5603,Z618,Z618⟩,Z1818,Z2973,Z4352⟩,⟨⟨Z989,(R Z5746 u127 127),Z989,Z989⟩,(R u48 Z2050 48),Z3225,Z4930⟩,⟨⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R Z7060 u37 37) u101 101),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,(R u112 Z2280 112),Z3543,Z5117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5159,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u83 Z1406 83),(R (R Z7212 u10 10) u74 74),(R u83 Z1406 83),(R u83 Z1406 83)⟩,(R u48 Z2350 48),Z3639⟩,⟨⟨(R Z348 u67 67),(R Z5442 u127 127),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1580 32),(R (R Z7812 u37 37) u101 101),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R Z2678 u114 114) u115 115),Z3874⟩,⟨⟨Z669,(R Z5642 u127 127),Z669,Z669⟩,Z1860,(R (R Z3046 u115 115) u127 127),Z4568⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z5838,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,Z2176,Z3339,Z4994⟩⟩,⟨⟨⟨Z186,Z5236,Z186,Z186⟩,⟨(R u96 Z1450 96),(R (R Z7281 u10 10) u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2388 112),Z3704⟩,⟨⟨(R Z405 u80 80),Z5489,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u96 Z1648 96),(R u118 (R Z2785 u114 114) 118),Z4084⟩,⟨⟨(R Z749 u16 16),Z5673,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1968,(R Z3101 u128 128),(R Z4692 u127 127)⟩,⟨⟨(R Z1173 u19 19),Z6797,(R Z1173 u19 19),(R Z1173 u19 19)⟩,Z2223,Z3436,Z5023⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),(R Z5312 u127 127),(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z7375 u37 37) u101 101),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u112 Z2432 112),Z3765⟩,⟨⟨(R Z562 u67 67),Z5587,(R Z562 u67 67),(R Z562 u67 67)⟩,(R Z1762 u114 114),(R u118 Z2867 118),Z4260⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5711,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R Z2024 u101 101),(R (R Z3179 u54 54) u64 64),Z4904⟩,⟨⟨(R u96 Z1229 96),Z6930,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2249 48),Z3467,(R Z5056 u127 127)⟩⟩,⟨⟨⟨Z296,Z5397,Z296,Z296⟩,⟨(R u96 Z1548 96),(R (R Z7733 u37 37) u101 101),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 Z2515 113),Z3847⟩,⟨⟨Z632,Z5615,Z632,Z632⟩,Z1825,Z2985,Z4404⟩,⟨⟨(R u83 Z1018 83),(R Z5773 u127 127),(R u83 Z1018 83),(R u83 Z1018 83)⟩,(R u112 Z2065 112),(R Z3236 u64 64),Z4956⟩,⟨⟨(R u25 Z1316 25),(R (R Z7146 u37 37) u101 101),(R u25 Z1316 25),(R u25 Z1316 25)⟩,(R u112 Z2287 112),Z3559,Z5122⟩⟩⟩,⟨⟨⟨⟨Z141,Z5172,Z141,Z141⟩,⟨(R u32 Z1418 32),(R (R Z7253 u10 10) u74 74),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2360 48),Z3645⟩,⟨⟨Z353,Z5449,Z353,Z353⟩,⟨(R u96 Z1600 96),(R (R Z7816 u37 37) u101 101),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u49 (R u21 Z2699 21) 49),Z3879⟩,⟨⟨(R Z695 u16 16),Z5653,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1867,Z3052,Z4596⟩,⟨⟨(R u21 Z1101 21),(R Z5846 u127 127),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R (R Z2185 u74 74) u105 105),Z3372,Z5003⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5249,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1457 96),(R (R Z7291 u10 10) u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2402 48),Z3715⟩,⟨⟨Z518,Z5497,Z518,Z518⟩,(R u113 (R u65 Z1695 65) 113),Z2796,Z4152⟩,⟨⟨Z764,Z5680,Z764,Z764⟩,Z1977,Z3108,Z4734⟩,⟨⟨(R u83 Z1192 83),(R (R Z6859 u37 37) u101 101),(R u83 Z1192 83),(R u83 Z1192 83)⟩,Z2233,Z3446,Z5029⟩⟩,⟨⟨⟨Z263,Z5331,Z263,Z263⟩,⟨(R u32 Z1520 32),(R (R Z7445 u37 37) u101 101),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2457 48),Z3773⟩,⟨⟨(R (R Z587 u10 10) u16 16),Z5591,(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,(R (R Z1787 u3 3) u33 33),(R Z2891 u128 128),Z4288⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z5724 u127 127),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R u48 Z2032 48),(R u118 Z3189 118),Z4912⟩,⟨⟨(R u96 Z1238 96),(R (R Z6993 u37 37) u101 101),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2259 48),Z3493,(R Z5072 u127 127)⟩⟩,⟨⟨⟨Z300,Z5420,Z300,Z300⟩,⟨(R u96 Z1558 96),(R (R Z7746 u37 37) u101 101),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2628,Z3856⟩,⟨⟨(R Z644 u9 9),Z5620,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1834,(R Z2996 u114 114),Z4436⟩,⟨⟨(R u83 Z1023 83),(R Z5788 u127 127),(R u83 Z1023 83),(R u83 Z1023 83)⟩,(R u112 Z2073 112),Z3320,Z4971⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R (R Z7151 u37 37) u101 101),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u41 Z2308 41),Z3572,Z5128⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18555 ok18555)
