import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s41402 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3490065) (lf 882780298318921736) (lf 1204363)) (node (lf 130304007577765) (lf 7526974222785304559632) (lf 9076680872263355498518) (lf 130304007577765)) (node (lf 8634058124478159274122) (lf 7822203200455068467230) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2105553) (lf 88519813005320) (lf 2105553) (lf 2105553))) (node (node (lf 113809185431691) (lf 3211591) (lf 6051207673089068548108) (lf 113809185431691)) (node (lf 12685058213) (lf 7379400274593406222360) (lf 7305793448880598712356) (lf 12685058213)) (node (lf 14027448521) (lf 7896017203845363302440) (lf 14027448521) (lf 14027448521)) (node (lf 9298240007368015970476) (lf 88520752545812) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118209782210711) (lf 3506553) (lf 738668411193950222) (lf 118209782210711)) (node (lf 4094124061) (lf 7896026202248525037592) (lf 7453376426261984362564) (lf 4094124061)) (node (lf 135804250415315) (lf 9371909854331165917228) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298276040563618382004) (lf 10805379098) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8191210140627843072142) (lf 878301994170105896) (lf 91266444738580) (lf 8191210140627843072142)) (node (lf 2105521) (lf 9297933718055750565916) (lf 2105521) (lf 2105521)) (node (lf 1126021967331868874) (lf 9150503904843137646664) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727732084845) (lf 111061479784522) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 2751602697) (lf 3293467) (lf 7305658325498614562824) (lf 2751602697)) (node (lf 11879702695) (lf 7379454313390888255504) (lf 909817289648668698) (lf 11879702695)) (node (lf 130305886871749) (lf 7527109338470707314718) (lf 130305886871749) (lf 130305886871749)) (node (lf 1099008066820014244) (lf 1157559253780561928) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 44531361898509) (lf 3539277) (lf 7305658327697637818380) (lf 44531361898509)) (node (lf 101717107859607) (lf 8043492068447412797464) (lf 909817291662245924) (lf 101717107859607)) (node (lf 118211795902611) (lf 9150503887250951602216) (lf 118211795902611) (lf 118211795902611)) (node (lf 139653681889454) (lf 141300532297748) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 972878685320454280) (lf 3383707) (lf 9002902898769591320590) (lf 972878685320454280)) (node (lf 16980091053) (lf 7600977376260437671960) (lf 1062957271447568452) (lf 16980091053)) (node (lf 9076770979996205891734) (lf 9371927869829187059758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775308983) (lf 945846092506480676) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 125906229502117) (lf 981891932828155950) (lf 1062958370958917652) (lf 125906229502117)) (node (lf 1026932878649893058) (lf 7527109337371195686940) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 14832804045) (lf 8855401037858544992332) (lf 14832804045) (lf 14832804045)) (node (lf 139104664395965) (lf 141303753916520) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13624270987) (lf 3522857) (lf 9002902895471056437256) (lf 13624270987)) (node (lf 11879702701) (lf 8043591143241168617488) (lf 909834881834975258) (lf 11879702701)) (node (lf 1695823) (lf 7822338308443889827870) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 882794047046451212) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316510998665) (lf 3359067) (lf 8707754992490189996044) (lf 97316510998665)) (node (lf 8120639543) (lf 8855193843688383250456) (lf 7305793449980110340134) (lf 8120639543)) (node (lf 102762089264516544363790356) (lf 9297942734051098345516) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846348531) (lf 137449758998548) (lf 16846348531) (lf 16846348531))) (node (node (lf 51131384569877) (lf 878297595049787416) (lf 909809593067159572) (lf 51131384569877)) (node (lf 12819325087) (lf 9150666008041444212760) (lf 1107994367903989830) (lf 12819325087)) (node (lf 14564384921) (lf 8043618185729653817398) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955258445145505848) (lf 1062940782329954342) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1384489) (lf 1135017070347386952) (lf 135247849914388) (lf 1384489)) (node (lf 99135164195684672269221896) (lf 9371864809538799108124) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8523603999) (lf 9371927890719907987540) (lf 8523603999) (lf 8523603999)) (node (lf 17114783935) (lf 7748263089678137262088) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 112711552966797) (lf 3424565) (lf 7231763265011608305676) (lf 112711552966797)) (node (lf 16308986039) (lf 8043708236831480463376) (lf 115455700910106) (lf 16308986039)) (node (lf 13893197967) (lf 9371927861033094037534) (lf 13893197967) (lf 13893197967)) (node (lf 139104127639757) (lf 141296773791758) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1237015) (lf 3408241) (lf 891790796242714638) (lf 1237015)) (node (lf 16711622809) (lf 7895990173451506008088) (lf 909818391173873702) (lf 16711622809)) (node (lf 1761367) (lf 9150485875051465343020) (lf 1761367) (lf 1761367)) (node (lf 136905641320661) (lf 1107974029086474262) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 52231030431771) (lf 963877533110681628) (lf 135247849275412) (lf 52231030431771)) (node (lf 1056825) (lf 8855148809891132719132) (lf 1056825) (lf 1056825)) (node (lf 67626072629275) (lf 9298077849736501100602) (lf 67626072629275) (lf 67626072629275)) (node (lf 1702429936633724986) (lf 1157559257807093828) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 828759099802173604) (lf 1135026965952036954) (lf 7748371183765775745046) (lf 828759099802173604)) (node (lf 1663051) (lf 6641584558137745408030) (lf 1663051) (lf 1663051)) (node (lf 1056861) (lf 9372063014101892137072) (lf 1056861) (lf 1056861)) (node (lf 3318163) (lf 891787497707831304) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 106505) (lf 3227927) (lf 1107960283042889736) (lf 106505)) (node (lf 130303739076749) (lf 8855139796094808195088) (lf 9224281846451064619030) (lf 130303739076749)) (node (lf 42336231399437) (lf 9371729702649489375262) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990885) (lf 88519813054472) (lf 1990885) (lf 1990885))) (node (node (lf 96217938911371) (lf 3457353) (lf 882782497342177292) (lf 96217938911371)) (node (lf 134702859460773) (lf 9371648634557661675544) (lf 8707745998485074772004) (lf 134702859460773)) (node (lf 16174948557) (lf 7527109343968265453608) (lf 16174948557) (lf 16174948557)) (node (lf 16175161551) (lf 17247191060) (lf 16175161551) (lf 16175161551))) (node (node (lf 963870386419859607) (lf 3244411) (lf 7305658328797149446158) (lf 963870386419859607)) (node (lf 8389107765) (lf 9371765728147973521432) (lf 9002902928456405270596) (lf 8389107765)) (node (lf 135804653068499) (lf 9298239971626505338924) (lf 135804653068499) (lf 135804653068499)) (node (lf 2023543) (lf 134151224066074) (lf 2023543) (lf 2023543))) (node (node (lf 270361) (lf 963877533915988008) (lf 1125991174495322132) (lf 270361)) (node (lf 1630403) (lf 7600842270470639566876) (lf 1630403) (lf 1630403)) (node (lf 8389369947) (lf 9150539933640156676168) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366109) (lf 1157562556744679498) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 40134926016521) (lf 3440925) (lf 8707610875103090622472) (lf 40134926016521)) (node (lf 12819226767) (lf 6862963493724590800912) (lf 1098968476816801818) (lf 12819226767)) (node (lf 130305886871693) (lf 8043618172535514284062) (lf 130305886871693) (lf 130305886871693)) (node (lf 974919) (lf 1157503178955145228) (lf 974919) (lf 974919))) (node (node (lf 44531361882121) (lf 3162451) (lf 9002758782482003574796) (lf 44531361882121)) (node (lf 12819292311) (lf 9371657641756916432920) (lf 945846088681275428) (lf 12819292311)) (node (lf 8929188018558074372242) (lf 8043735271623384268840) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722499121) (lf 115454224113684) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 50031738740763) (lf 3506559) (lf 945833994053369870) (lf 50031738740763)) (node (lf 4228341815) (lf 7896134288639582126104) (lf 9224434994127162933316) (lf 4228341815)) (node (lf 5973401685) (lf 9371765743541136310324) (lf 5973401685) (lf 5973401685)) (node (lf 1144050661371822294) (lf 1157554857613033508) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 125356406538405) (lf 963877534721294388) (lf 945866977925742612) (lf 125356406538405)) (node (lf 5839118407) (lf 8043618171436002656284) (lf 5839118407) (lf 5839118407)) (node (lf 14832738461) (lf 9150666036628746534988) (lf 14832738461) (lf 14832738461)) (node (lf 9445872510601273245884) (lf 1157560360003092588) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 24740957921293) (lf 3260715) (lf 945830695518486536) (lf 24740957921293)) (node (lf 11879686313) (lf 7822257235954015617040) (lf 1098986069003108378) (lf 11879686313)) (node (lf 12322848423588720590862) (lf 9371864810638310735902) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1941613) (lf 1157540562351046668) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252850312) (lf 3375457) (lf 945832894541742092) (lf 7674638256168252850312)) (node (lf 3825541145) (lf 6420241640352802766872) (lf 8707745999584586399782) (lf 3825541145)) (node (lf 119311307530437) (lf 7600869300864496861228) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056435) (lf 738678859641421846) (lf 2056435) (lf 2056435))) (node (node (lf 85837127663781805736280076) (lf 954870333587488792) (lf 1098960780235292692) (lf 85837127663781805736280076)) (node (lf 17114325175) (lf 9372080980121890029592) (lf 9076897071433748742214) (lf 17114325175)) (node (lf 16711885001) (lf 9371873831031705026614) (lf 16711885001) (lf 16711885001)) (node (lf 136905775325369) (lf 1157562554328760358) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 57727112224777) (lf 981896882039767116) (lf 1108019656671526932) (lf 57727112224777)) (node (lf 119310502125765) (lf 8043735265026314502172) (lf 119310502125765) (lf 119310502125765)) (node (lf 14967070879) (lf 9372081013107238862932) (lf 14967070879) (lf 14967070879)) (node (lf 1056895) (lf 6051171642093026263048) (lf 1056895) (lf 1056895)))) (node (node (node (lf 918828892453707914) (lf 3522875) (lf 76967558938636) (lf 918828892453707914)) (node (lf 133053390700724) (lf 8043744265628499492880) (lf 134148204068890) (lf 133053390700724)) (node (lf 8191291231262545068174) (lf 9372062969021915398174) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823949) (lf 738678859104550926) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47832447049751) (lf 3506545) (lf 1098956382188765198) (lf 47832447049751)) (node (lf 67624059232283) (lf 9371729699350954491928) (lf 945847188192903206) (lf 67624059232283)) (node (lf 48934106488855) (lf 8043699245025388494892) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706483601589) (lf 90170758299674) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 86440483642843358226989070) (lf 878297595452440606) (lf 891802890870751252) (lf 86440483642843358226989070)) (node (lf 1564857) (lf 6346436651858344083484) (lf 1564857) (lf 1564857)) (node (lf 121510733439179) (lf 7896161328929044070458) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204713140411) (lf 1157536168196784198) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 3959808045) (lf 6346364587667236257808) (lf 7231871356900223533078) (lf 3959808045)) (node (lf 181425459019851) (lf 7527028273677414498334) (lf 181425459019851) (lf 181425459019851)) (node (lf 1827037) (lf 88520216551438) (lf 1827037) (lf 1827037)) (node (lf 3482023) (lf 1062924286098046984) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 172045) (lf 3408153) (lf 7453223270889304653832) (lf 172045)) (node (lf 1062946280693858444) (lf 6346391609265000529936) (lf 1107967979624923158) (lf 1062946280693858444)) (node (lf 59928551661581) (lf 9150395795362336374814) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990851) (lf 1157532865501102088) (lf 1990851) (lf 1990851))) (node (node (lf 783713206245908618) (lf 3195211) (lf 7231862344203410636812) (lf 783713206245908618)) (node (lf 65424767508503) (lf 6641539518842936737816) (lf 7453376408669798318116) (lf 65424767508503)) (node (lf 16174948497) (lf 9371783751342576058408) (lf 16174948497) (lf 16174948497)) (node (lf 17114685647) (lf 91270269943828) (lf 17114685647) (lf 17114685647))) (node (node (lf 84628054252200188107210772) (lf 3375485) (lf 9076545759876487626766) (lf 84628054252200188107210772)) (node (lf 12685107381) (lf 8043618169236979400728) (lf 909834883848290372) (lf 12685107381)) (node (lf 135804116164759) (lf 9372080991117006307372) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440148023) (lf 137449758998554) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1319065) (lf 918841537910636588) (lf 107759119400980) (lf 1319065)) (node (lf 46734412161093) (lf 7527082315773431414812) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 9150666034429723279432) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672658288700) (lf 1157554860700041298) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 110512261177481) (lf 3408159) (lf 7305793433487435923464) (lf 110512261177481)) (node (lf 3288719401) (lf 8043555114444149587984) (lf 891803990382395418) (lf 3288719401)) (node (lf 130305886822541) (lf 9371783745845017919518) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584161865) (lf 1157507577001721868) (lf 7584161865) (lf 7584161865))) (node (node (lf 82209907429036952849072140) (lf 3293523) (lf 7453367388276404027404) (lf 82209907429036952849072140)) (node (lf 16577388695) (lf 6715371531134182948888) (lf 9224317882944665042980) (lf 16577388695)) (node (lf 64327403610195) (lf 9298239969427482083368) (lf 64327403610195) (lf 64327403610195)) (node (lf 16175177937) (lf 17247830036) (lf 16175177937) (lf 16175177937))) (node (node (lf 1270064576834289691) (lf 878294295977984016) (lf 1125977980356329486) (lf 1270064576834289691)) (node (lf 4228309039) (lf 9371873814539030609944) (lf 909835983359918150) (lf 4228309039)) (node (lf 8120901717) (lf 9371783757939645825076) (lf 8120901717) (lf 8120901717)) (node (lf 1144050111280234678) (lf 1157562554194542628) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 3691372583) (lf 963877534855512118) (lf 1107996566926999572) (lf 3691372583)) (node (lf 117661167575234) (lf 9371783744745506291740) (lf 117661167575234) (lf 117661167575234)) (node (lf 6376087631) (lf 9372081008709192351820) (lf 6376087631) (lf 6376087631)) (node (lf 115457138711704186634616894) (lf 1157560360539963508) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 42334217805837) (lf 3440941) (lf 9224317867551502254088) (lf 42334217805837)) (node (lf 16174686377) (lf 7600959357463881646096) (lf 945864778902454298) (lf 16174686377)) (node (lf 14027448519) (lf 8043735266125826129950) (lf 14027448519) (lf 14027448519)) (node (lf 68726792233005) (lf 1062926485121409036) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1728659) (lf 3490145) (lf 1062926485121990668) (lf 1728659)) (node (lf 12416639145) (lf 9371720692151699734552) (lf 7453376409769309945894) (lf 12416639145)) (node (lf 134704738771141) (lf 7600878308063751618604) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727597867061) (lf 891801246972297238) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 990895282853224588) (lf 878288799225069596) (lf 91262015455252) (lf 990895282853224588)) (node (lf 9371806279240076607646) (lf 6641539521041959993372) (lf 1108000964973756498) (lf 9371806279240076607646)) (node (lf 67626206978075) (lf 9372026953419035902006) (lf 67626206978075) (lf 67626206978075)) (node (lf 1153058410315055288) (lf 1157536168062566468) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 97318121824421) (lf 981897981551394894) (lf 882787994900316182) (lf 97318121824421)) (node (lf 114912455598217) (lf 8855419025868775440412) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114587343) (lf 9372081014206750490710) (lf 17114587343) (lf 17114587343)) (node (lf 2105599) (lf 7748272096877392019464) (lf 2105599) (lf 2105599)))) (node (node (node (lf 43432789811215) (lf 3440961) (lf 891789696731086860) (lf 43432789811215)) (node (lf 1482805) (lf 9372026932528314974224) (lf 7305658340891777351716) (lf 1482805)) (node (lf 5436465169) (lf 7600833269868454576168) (lf 5436465169) (lf 5436465169)) (node (lf 132507057627309) (lf 891801246435426318) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1252047979033116695) (lf 3228021) (lf 882783596853805070) (lf 1252047979033116695)) (node (lf 8254873627) (lf 7600869289869380583448) (lf 1062940778773151782) (lf 8254873627)) (node (lf 65426781003847) (lf 7822347323339725979692) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641205941) (lf 107762944606234) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 86441664369572614550765582) (lf 918841536971112478) (lf 1062939679260966932) (lf 86441664369572614550765582)) (node (lf 1548473) (lf 7527028272577902870556) (lf 1548473) (lf 1548473)) (node (lf 138003676356819) (lf 9150566947541339553850) (lf 138003676356819) (lf 138003676356819)) (node (lf 138004481663163) (lf 141300532576326) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 19998916654) (lf 9297843639466133225488) (lf 9002758787979561713686) (lf 19998916654)) (node (lf 120410282221707) (lf 6862963501421172195358) (lf 120410282221707) (lf 120410282221707)) (node (lf 1826977) (lf 141303082745889) (lf 1826977) (lf 1826977)) (node (lf 3211535) (lf 6051207670890045292552) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 565269) (lf 3522841) (lf 9002749773083725561864) (lf 565269)) (node (lf 1433647) (lf 8043492064049366286352) (lf 9224480004834669281302) (lf 1433647)) (node (lf 114912724082885) (lf 8043600158137004769310) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676901) (lf 88519813693448) (lf 15906676901) (lf 15906676901))) (node (node (lf 927837191354310794) (lf 3342667) (lf 738667311682322444) (lf 927837191354310794)) (node (lf 11437260579666835849238) (lf 7526983234382605828120) (lf 9002902910864219226148) (lf 11437260579666835849238)) (node (lf 185823237144659) (lf 9298059825442386935848) (lf 185823237144659) (lf 185823237144659)) (node (lf 139654084772046) (lf 107762944606228) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 828750302635278472) (lf 3473789) (lf 882783599270068238) (lf 828750302635278472)) (node (lf 12685058221) (lf 8043681219631762702360) (lf 8707809066472044118084) (lf 12685058221)) (node (lf 135804116066455) (lf 9297996778346138517550) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204444672243) (lf 891802896977936420) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1315079681447624741) (lf 878301994572759086) (lf 1126007667169984532) (lf 1315079681447624741)) (node (lf 125908377215173) (lf 7896026204447548293148) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832853205) (lf 9372081006510169096264) (lf 14832853205) (lf 14832853205)) (node (lf 139105067245789) (lf 129753177489512) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 109962438246537) (lf 3211559) (lf 9076680864566774104072) (lf 109962438246537)) (node (lf 7583703085) (lf 7379481334988652527632) (lf 1098969576328445978) (lf 7583703085)) (node (lf 8707800064226900869260) (lf 8043681222930297585694) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129453998121) (lf 738678858970333196) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 97316511015053) (lf 3539285) (lf 9076680866765797359628) (lf 97316511015053)) (node (lf 9076653869361651826838) (lf 7600815246673852039192) (lf 1125990074984235044) (lf 9076653869361651826838)) (node (lf 64327135158293) (lf 6862972516317008347180) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 134149076582420) (lf 16577896691) (lf 16577896691))) (node (node (lf 51129237069845) (lf 963877532305375248) (lf 738672804676943892) (lf 51129237069845)) (node (lf 8523341871) (lf 9298122867041077215256) (lf 9076743949046417866822) (lf 8523341871)) (node (lf 8120901657) (lf 8043708256622689763380) (lf 8120901657) (lf 8120901657)) (node (lf 66528305946681) (lf 909818394999078950) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 100067236446375) (lf 918844288233209928) (lf 1108000964973576212) (lf 100067236446375)) (node (lf 57729259987013) (lf 7600977378459460927516) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523604055) (lf 9372026966613175435342) (lf 8523604055) (lf 8523604055)) (node (lf 140204578889919) (lf 630578715964833800) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 112711552835723) (lf 3457327) (lf 1125974681821446152) (lf 112711552835723)) (node (lf 16308953269) (lf 8043699229632225706000) (lf 1126008766681628698) (lf 16308953269)) (node (lf 13893198023) (lf 9371909846634584522782) (lf 13893198023) (lf 13893198023)) (node (lf 1639378441399271468) (lf 1157560353560641548) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 3556974613) (lf 3244397) (lf 9076897039547911536652) (lf 3556974613)) (node (lf 12416622745) (lf 7379481339386699038744) (lf 9002902911963730853926) (lf 12416622745)) (node (lf 1098999269854716114) (lf 7822257251347178405932) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1675407239156768820) (lf 141297311350806) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 34636696870935) (lf 878304192388087836) (lf 115454224056340) (lf 34636696870935)) (node (lf 499769) (lf 7600770212876601507868) (lf 1126035154961088616) (lf 499769)) (node (lf 67626341195803) (lf 7600977394952135344186) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827377979451) (lf 141300398358596) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 101716168335497) (lf 1135023667417153620) (lf 6125057705276382412822) (lf 101716168335497)) (node (lf 936859236700815496) (lf 9372026939125384740892) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 778329) (lf 9298276025712291807322) (lf 778329) (lf 778329)) (node (lf 3187075) (lf 74768535683080) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1216014782356914191) (lf 3547567) (lf 1062926485121302540) (lf 1216014782356914191)) (node (lf 11363716799950966136852) (lf 6198808653873847435288) (lf 8707610890496253411364) (lf 11363716799950966136852)) (node (lf 7583965257) (lf 6641611585233067819048) (lf 7583965257) (lf 7583965257)) (node (lf 139104127393965) (lf 141296774479886) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118208171548823) (lf 3408249) (lf 7231862345302922264590) (lf 118208171548823)) (node (lf 137451705696443) (lf 7379517368183718068248) (lf 9003074048749571244070) (lf 137451705696443)) (node (lf 65426780905495) (lf 9371900847131911159852) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664330421) (lf 111061479538714) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 855771900802154638) (lf 1080971123556745246) (lf 882796790993436692) (lf 855771900802154638)) (node (lf 1515697) (lf 6641602571436743295004) (lf 1515697) (lf 1515697)) (node (lf 999920078253867210) (lf 9372026955618059157562) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 9372081034554964132026) (lf 1157560357452955718) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 7315234853) (lf 6346382602065745772560) (lf 7453367393773962166294) (lf 7315234853)) (node (lf 8634058124478226456770) (lf 9297933719155262193694) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1810593) (lf 137449759055994) (lf 1810593) (lf 1810593)) (node (lf 3375377) (lf 675614717875765256) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 1597579) (lf 3522833) (lf 891787497707880456) (lf 1597579)) (node (lf 130304007577741) (lf 7600761199080276983824) (lf 9224254824853300346902) (lf 130304007577741)) (node (lf 1679437) (lf 8043564129339985739806) (lf 1679437) (lf 1679437)) (node (lf 1712289) (lf 141296371138568) (lf 1712289) (lf 1712289))) (node (node (lf 96217938927759) (lf 3375433) (lf 6124994649384040972300) (lf 96217938927759)) (node (lf 16443220149) (lf 7600761203478323494936) (lf 7453367401470543560740) (lf 16443220149)) (node (lf 16174948559) (lf 7379517376979811090472) (lf 16174948559) (lf 16174948559)) (node (lf 9298226494919463764140) (lf 141297310679060) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 819742003801809042) (lf 3539321) (lf 8707601871202370748430) (lf 819742003801809042)) (node (lf 8389107771) (lf 8043600154838469885976) (lf 7748524331441874059332) (lf 8389107771)) (node (lf 135804250415303) (lf 8855419034664868462636) (lf 135804250415303) (lf 135804250415303)) (node (lf 9150688575524852891828) (lf 17247830042) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1318945) (lf 900827139132686376) (lf 1062940778772611092) (lf 1318945)) (node (lf 2105505) (lf 9371720694350722990108) (lf 2105505) (lf 2105505)) (node (lf 1810525) (lf 9371864833728054919240) (lf 1810525) (lf 1810525)) (node (lf 68727732084797) (lf 141300801011786) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 4899086345) (lf 3326235) (lf 7453232278088559411208) (lf 4899086345)) (node (lf 11879702671) (lf 7895963147455695224848) (lf 945846087204503578) (lf 11879702671)) (node (lf 112713566560397) (lf 7600896314765679738910) (lf 112713566560397) (lf 112713566560397)) (node (lf 974953) (lf 1107974028146950152) (lf 974953) (lf 974953))) (node (node (lf 26939175854089) (lf 3359055) (lf 7748380185467472363532) (lf 26939175854089)) (node (lf 135802102669479) (lf 8855148807692109463576) (lf 9002920925262728740900) (lf 135802102669479)) (node (lf 120410819158163) (lf 9371864816135868874792) (lf 120410819158163) (lf 120410819158163)) (node (lf 1974385) (lf 111061479538708) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 3408255) (lf 9076689875064563744782) (lf 32437673631771)) (node (lf 16980091037) (lf 9150503878454858579992) (lf 1098986069003403332) (lf 16980091037)) (node (lf 9076798002144061472918) (lf 9298239972726016966702) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310421719) (lf 90170758856740) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 98967590600869) (lf 900827139937992756) (lf 1098987168514752532) (lf 98967590600869)) (node (lf 1026937276696404162) (lf 7600896313666168111132) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16980353237) (lf 8855419052257054507084) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345131196) (lf 137449758998632) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 111060205011083) (lf 3162411) (lf 9076689871766028861448) (lf 111060205011083)) (node (lf 11879702697) (lf 9371765723749927010320) (lf 945863679390810138) (lf 11879702697)) (node (lf 43435743043599) (lf 8043699237328807100446) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056427) (lf 882782501436162060) (lf 2056427) (lf 2056427))) (node (node (lf 114908697043081) (lf 3391835) (lf 9076689873965052117004) (lf 114908697043081)) (node (lf 3825639465) (lf 9150341748868272947224) (lf 7453367402570055188518) (lf 3825639465)) (node (lf 102762974726248130400632852) (lf 9371729710346070769708) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880275) (lf 141304022384660) (lf 16577880275) (lf 16577880275))) (node (node (lf 85835946946058649289785356) (lf 878300893584719896) (lf 945838390622994452) (lf 85835946946058649289785356)) (node (lf 17114325179) (lf 9372026936926361485336) (lf 1126008766681907270) (lf 17114325179)) (node (lf 14564368585) (lf 7896107283534492270646) (lf 14564368585) (lf 14564368585)) (node (lf 113643749955257345633878072) (lf 1157554857747251238) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 22542605918217) (lf 1144024269602144328) (lf 137447141605396) (lf 22542605918217)) (node (lf 99135754527527676485877768) (lf 8043708243428550230044) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 14967070935) (lf 9298239993616737894484) (lf 14967070935) (lf 14967070935)) (node (lf 140204310257855) (lf 630578721601978376) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 774704907479523466) (lf 3359031) (lf 7748272099076415275020) (lf 774704907479523466)) (node (lf 16308953235) (lf 9298086833846011674640) (lf 1098993765584617498) (lf 16308953235)) (node (lf 14966972615) (lf 9298239963929923944478) (lf 14966972615) (lf 14966972615)) (node (lf 139104127639725) (lf 1157507577135939598) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 30238650343447) (lf 3441009) (lf 909805195020632078) (lf 30238650343447)) (node (lf 1531963) (lf 8043564126041450856472) (lf 8707773021182350671910) (lf 1531963)) (node (lf 48934106587207) (lf 9371846803936382615596) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641320629) (lf 1157560354231730198) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 34636696838159) (lf 981891931620196380) (lf 137447140966420) (lf 34636696838159)) (node (lf 1056817) (lf 9150296715071022415900) (lf 1056817) (lf 1056817)) (node (lf 104576584825608357357961290) (lf 9371864826031473524794) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204713140467) (lf 1107993271278157892) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 828755251310133384) (lf 1144034165206794330) (lf 738672809240461334) (lf 828755251310133384)) (node (lf 50033081294923) (lf 6715371534432717832222) (lf 50033081294923) (lf 50033081294923)) (node (lf 1056857) (lf 9372081028500401651824) (lf 1056857) (lf 1056857)) (node (lf 3350935) (lf 909801896485748744) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 172041) (lf 3277079) (lf 6125057697579801018376) (lf 172041)) (node (lf 130304812884109) (lf 9150287701274697891856) (lf 945838392099880982) (lf 130304812884109)) (node (lf 59929625469003) (lf 6862999530218191224862) (lf 59929625469003) (lf 59929625469003)) (node (lf 1876163) (lf 738678858701897736) (lf 1876163) (lf 1876163))) (node (node (lf 113810124955787) (lf 3490121) (lf 945832893064888332) (lf 113810124955787)) (node (lf 1098981675520925860) (lf 6198817661073102192664) (lf 9002893903664964468772) (lf 1098981675520925860)) (node (lf 14027432081) (lf 7600896320263237877800) (lf 14027432081) (lf 14027432081)) (node (lf 17114734799) (lf 90170758299668) (lf 17114734799) (lf 17114734799))) (node (node (lf 963870386419851410) (lf 3277179) (lf 7453232281387094294542) (lf 963870386419851410)) (node (lf 4094009373) (lf 7379535382582227583000) (lf 9076689904751377694788) (lf 4094009373)) (node (lf 122609976631447) (lf 9372026947921477763116) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523817079) (lf 141303619682330) (lf 8523817079) (lf 8523817079))) (node (node (lf 270353) (lf 1144021519011135528) (lf 891820483057057812) (lf 270353)) (node (lf 1663171) (lf 8043564128240474112028) (lf 1663171) (lf 1663171)) (node (lf 6241869853) (lf 9298113886230101524552) (lf 6241869853) (lf 6241869853)) (node (lf 68727329366077) (lf 115459526295634) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 40134926082057) (lf 3473693) (lf 9002758780282980319240) (lf 40134926082057)) (node (lf 855780697969049742) (lf 7527046280379342618640) (lf 1107975676205760538) (lf 855780697969049742)) (node (lf 114912724033677) (lf 8855274911780210950174) (lf 114912724033677) (lf 114912724033677)) (node (lf 974887) (lf 88520081440780) (lf 974887) (lf 974887))) (node (node (lf 44533509398537) (lf 3195219) (lf 9076545758776975998988) (lf 44533509398537)) (node (lf 16577454263) (lf 6346436649659320827928) (lf 8707809048879858073636) (lf 16577454263)) (node (lf 8929206032956583854226) (lf 9298113868637915480104) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13577380161132188794928) (lf 115459526115348) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1270046982769180699) (lf 3539327) (lf 9076743918260092289038) (lf 1270046982769180699)) (node (lf 4228341807) (lf 8043708241229526974488) (lf 9076897070334237114436) (lf 4228341807)) (node (lf 8120901719) (lf 7527109350565335220276) (lf 8120901719) (lf 8120901719)) (node (lf 1144050661371822262) (lf 1098968479837356068) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 125356406571173) (lf 981891933230809140) (lf 111057654333460) (lf 125356406571173)) (node (lf 1468220762757857351) (lf 8855274910680699322396) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16980353181) (lf 9372026965513663807564) (lf 16980353181) (lf 16980353181)) (node (lf 2089087) (lf 1126029660020228204) (lf 2089087) (lf 2089087)))) (node (node (node (lf 42333143965709) (lf 3309867) (lf 8707809033486695284744) (lf 42333143965709)) (node (lf 11879686289) (lf 8043618164838932889616) (lf 1107993268392067098) (lf 11879686289)) (node (lf 114912858300615) (lf 8043708244528061857822) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930637) (lf 88520082128908) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7674638256168252833928) (lf 3408225) (lf 8707809035685718540300) (lf 7674638256168252833928)) (node (lf 8120639529) (lf 7379472332187444281368) (lf 9002893904764476096550) (lf 8120639529)) (node (lf 134704738771155) (lf 8043591158634331406380) (lf 134704738771155) (lf 134704738771155)) (node (lf 1990867) (lf 1157516373765963798) (lf 1990867) (lf 1990867))) (node (node (lf 85837127663781805736230924) (lf 963877532842246168) (lf 1107967979624251412) (lf 85837127663781805736230924)) (node (lf 12819226783) (lf 6198817663272125448220) (lf 9224480031222948347974) (lf 12819226783)) (node (lf 14564270233) (lf 9371900852629469298742) (lf 14564270233) (lf 14564270233)) (node (lf 1153058410315284696) (lf 891820489163980868) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 89462576903014139050622984) (lf 1135019269370642508) (lf 1126034055449444372) (lf 89462576903014139050622984)) (node (lf 110514274869385) (lf 9298113862040845713436) (lf 110514274869385) (lf 110514274869385)) (node (lf 14967038159) (lf 9150666042126304673878) (lf 14967038159) (lf 14967038159)) (node (lf 1056893) (lf 6124958618387998687240) (lf 1056893) (lf 1056893)))) (node (node (node (lf 918828892453732493) (lf 3350935) (lf 738667307118788620) (lf 918828892453732493)) (node (lf 133053122248850) (lf 9371909838938003128336) (lf 137447141605402) (lf 133053122248850)) (node (lf 5436465229) (lf 9372080983420424912926) (lf 5436465229) (lf 5436465229)) (node (lf 132507057823917) (lf 747686058359308302) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1252030385236410391) (lf 3539313) (lf 1107963581577723918) (lf 1252030385236410391)) (node (lf 4228341787) (lf 6715425574329711493144) (lf 9002956955159259398182) (lf 4228341787)) (node (lf 52232641470535) (lf 9150503889449974857772) (lf 52232641470535) (lf 52232641470535)) (node (lf 139104933028069) (lf 141298250317850) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86441664234464075638292494) (lf 878300893987373086) (lf 909817289648668692) (lf 86441664234464075638292494)) (node (lf 1564849) (lf 6420223628153316507676) (lf 1564849) (lf 1564849)) (node (lf 138003542139091) (lf 8043735281518988918842) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067032763) (lf 945864784204152902) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 163831125229612) (lf 6862873421732043227152) (lf 7305658333195195957270) (lf 163831125229612)) (node (lf 120410416455883) (lf 7895963155152276619294) (lf 120410416455883) (lf 120410416455883)) (node (lf 1827033) (lf 10805583892) (lf 1827033) (lf 1827033)) (node (lf 3514795) (lf 1098953083653881864) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 303117) (lf 3424537) (lf 7748371176069194350600) (lf 303117)) (node (lf 1062952877965025420) (lf 6862900443329807499280) (lf 1125982378402840598) (lf 1062952877965025420)) (node (lf 100344237589254090412032012) (lf 9297969747952281223198) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 133056612303042) (lf 891801246032773128) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 927828394321764490) (lf 3244363) (lf 7305649320498383061004) (lf 927828394321764490)) (node (lf 34638307581975) (lf 6715326495137909162008) (lf 7748524313849688014884) (lf 34638307581975)) (node (lf 1728595) (lf 7822320299542938452008) (lf 1728595) (lf 1728595)) (node (lf 17114685615) (lf 91268122460180) (lf 17114685615) (lf 17114685615))) (node (node (lf 84628054252200188107210760) (lf 3391869) (lf 7305793436785970806798) (lf 84628054252200188107210760)) (node (lf 12685107373) (lf 9371783742546483036184) (lf 9076707919149887209540) (lf 12685107373)) (node (lf 135804653068487) (lf 8043591159733843034158) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800663) (lf 141304022384666) (lf 8523800663) (lf 8523800663))) (node (node (lf 1319057) (lf 954870334929666092) (lf 1062957271447273492) (lf 1319057)) (node (lf 1459212463857270853) (lf 7600869292068403839004) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369933) (lf 9298239987019668127816) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672121417788) (lf 1098993765584617505) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 110512261243017) (lf 3490079) (lf 7748515291257270468616) (lf 110512261243017)) (node (lf 3288719377) (lf 9297933711458680799248) (lf 909818389160312858) (lf 3288719377)) (node (lf 130306960629901) (lf 7527172388865490616350) (lf 130306960629901) (lf 130306960629901)) (node (lf 8121032777) (lf 88520081489932) (lf 8121032777) (lf 8121032777))) (node (node (lf 82209907429036952849072136) (lf 3342675) (lf 7748515293456293724172) (lf 82209907429036952849072136)) (node (lf 135802505322663) (lf 6862945483724127797272) (lf 1062939679261524004) (lf 135802505322663)) (node (lf 51132995625029) (lf 9372026945722454507560) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175177905) (lf 129751030005780) (lf 16175177905) (lf 16175177905))) (node (node (lf 1286173) (lf 900827137522073616) (lf 9076897040647423164430) (lf 1286173)) (node (lf 4228309023) (lf 7896161310237346398232) (lf 9076707920249398837318) (lf 4228309023)) (node (lf 5973385241) (lf 7600977391653600460852) (lf 5973385241) (lf 5973385241)) (node (lf 2039929) (lf 882796797234806822) (lf 2039929) (lf 2039929))) (node (node (lf 1324087980348211239) (lf 1144021519950659638) (lf 1126010965704917012) (lf 1324087980348211239)) (node (lf 117661570228418) (lf 7822320292945868685340) (lf 117661570228418) (lf 117661570228418)) (node (lf 8523604059) (lf 8043735292514105196622) (lf 8523604059) (lf 8523604059)) (node (lf 14093889002893577273406) (lf 1157562559563251828) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 95117487743115) (lf 3457325) (lf 1062924286098735112) (lf 95117487743115)) (node (lf 16174686353) (lf 9150485859658302554128) (lf 108858631045146) (lf 16174686353)) (node (lf 114912858267791) (lf 9298113863140357341214) (lf 114912858267791) (lf 114912858267791)) (node (lf 1639378441600868428) (lf 1157554856002420748) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 1946361877) (lf 3514795) (lf 1098955282677825548) (lf 1946361877)) (node (lf 12416639129) (lf 6641611576436974796824) (lf 7748524314949199642662) (lf 12416639129)) (node (lf 134705007206597) (lf 9371765739143089799212) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528305913909) (lf 1157533965952270358) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 990895282853224588) (lf 878294296783290396) (lf 107756703137812) (lf 990895282853224588)) (node (lf 516153) (lf 6715326497336932417564) (lf 1126015363751673938) (lf 516153)) (node (lf 52232909905995) (lf 9372062982216054931510) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153058410180837560) (lf 945863679390810145) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 101716168335525) (lf 963886881576763476) (lf 891795194289274902) (lf 101716168335525)) (node (lf 119310502109321) (lf 9150566931048665137180) (lf 119310502109321) (lf 119310502109321)) (node (lf 14966972575) (lf 9150666044325327929434) (lf 14966972575) (lf 14966972575)) (node (lf 2105597) (lf 639585920856735752) (lf 2105597) (lf 2105597)))) (node (node (node (lf 43433863553039) (lf 3473729) (lf 909804095509004300) (lf 43433863553039)) (node (lf 64324987297813) (lf 9372062961325334003728) (lf 7453232293481722200100) (lf 64324987297813)) (node (lf 5436448841) (lf 7895981175048344272936) (lf 5436448841) (lf 5436448841)) (node (lf 139104127590605) (lf 909815644944941070) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 100615582834835) (lf 3309941) (lf 78072305106958) (lf 100615582834835)) (node (lf 11585104751533025091610) (lf 7896017195049270280216) (lf 1098969576328986662) (lf 11585104751533025091610)) (node (lf 47834326425623) (lf 7896134299634698403884) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641074869) (lf 141300398063642) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 105014031999119) (lf 954870333990141982) (lf 1098968476816801812) (lf 105014031999119)) (node (lf 1548465) (lf 7600815248872875294748) (lf 1548465) (lf 1548465)) (node (lf 138003676356811) (lf 9298140900131284402234) (lf 138003676356811) (lf 138003676356811)) (node (lf 9372081034555501134042) (lf 1157554859894734918) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1417261) (lf 9371630615761105649680) (lf 9076545764274534137878) (lf 1417261)) (node (lf 129206375243915) (lf 7822194193255813709854) (lf 129206375243915) (lf 129206375243915)) (node (lf 1810649) (lf 141303619682337) (lf 1810649) (lf 1810649)) (node (lf 3244303) (lf 6124994647185017716744) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 565285) (lf 3195163) (lf 9076536749378697986056) (lf 565285)) (node (lf 3288719375) (lf 9297870661063897497616) (lf 747687700647411738) (lf 3288719375)) (node (lf 130306155323595) (lf 9297978755151535980574) (lf 130306155323595) (lf 130306155323595)) (node (lf 16443547845) (lf 141296371826696) (lf 16443547845) (lf 16443547845))) (node (node (lf 1187857) (lf 3391821) (lf 9002749775282748817420) (lf 1187857)) (node (lf 11437512784544570728486) (lf 7600770210677578252312) (lf 9076689887159191650340) (lf 11437512784544570728486)) (node (lf 185823505580115) (lf 9371846801737359360040) (lf 185823505580115) (lf 185823505580115)) (node (lf 139654084772014) (lf 107760797122580) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 972865490711134344) (lf 3506557) (lf 8707745986390446866446) (lf 972865490711134344)) (node (lf 12685058205) (lf 9150485864056349065240) (lf 9002956971651933814852) (lf 12685058205)) (node (lf 9076798002144061571270) (lf 9371783754641110941742) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775538359) (lf 909817295487451172) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 99517413531813) (lf 900827139535339566) (lf 909835981346619412) (lf 99517413531813)) (node (lf 125908377247941) (lf 8043600157037493141532) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832853197) (lf 8043735291414593568844) (lf 14832853197) (lf 14832853197)) (node (lf 139105067180253) (lf 141303082745960) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 109962438312073) (lf 3260711) (lf 9224254817156718952456) (lf 109962438312073)) (node (lf 3288670225) (lf 7527055287578597376016) (lf 1107976775717404698) (lf 3288670225)) (node (lf 8707854109071898132620) (lf 9150485867354883948574) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66527500509225) (lf 1157515273583230988) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 97316511015049) (lf 3359063) (lf 9224254819355742208012) (lf 97316511015049)) (node (lf 1515577) (lf 7822176175558769311768) (lf 9003074047650059616292) (lf 1515577)) (node (lf 64327672045637) (lf 7527055302971760164908) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846332147) (lf 141303619682324) (lf 16846332147) (lf 16846332147))) (node (node (lf 33537051025421) (lf 981891930814890000) (lf 747680004065902612) (lf 33537051025421)) (node (lf 8523341855) (lf 9371909843336049639448) (lf 9224317901636362715206) (lf 8523341855)) (node (lf 14564384981) (lf 9371927873127721943092) (lf 14564384981) (lf 14564384981)) (node (lf 113643749955258445950943320) (lf 1157536166049300518) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 11678318759) (lf 954873085252239432) (lf 1126015363751493652) (lf 11678318759)) (node (lf 40136939708425) (lf 7822338307344378200092) (lf 40136939708425) (lf 40136939708425)) (node (lf 6376054815) (lf 9298276019115222040654) (lf 6376054815) (lf 6376054815)) (node (lf 17114816735) (lf 6124949611188743929864) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 95118293082253) (lf 3506479) (lf 9076861008551869251592) (lf 95118293082253)) (node (lf 12550840467) (lf 9150503874056812068880) (lf 945866977925742618) (lf 12550840467)) (node (lf 113813078204559) (lf 8855419026968287068190) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091627) (lf 1125988426924900364) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46732801155093) (lf 3309933) (lf 738668406630416398) (lf 46732801155093)) (node (lf 16711622837) (lf 7527055291976643887128) (lf 9076689888258703278118) (lf 16711622837)) (node (lf 1098997070630109380) (lf 7896044227642150830124) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1675405039931916340) (lf 1062938032812687382) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 52228882915351) (lf 900827138327379996) (lf 6979534868) (lf 52228882915351)) (node (lf 499761) (lf 7822131141761518780444) (lf 9224480056511715786868) (lf 499761)) (node (lf 67626072694859) (lf 7822338323837052616762) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727731871803) (lf 1062957275004371012) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 97318121808009) (lf 1144030866671910996) (lf 7231862349700968775702) (lf 97318121808009)) (node (lf 972888033719779464) (lf 9372062967922403770396) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 778321) (lf 9372063002007264231514) (lf 778321) (lf 778321)) (node (lf 3219847) (lf 738665108095533064) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1216014783430656015) (lf 3178821) (lf 1098955282677137420) (lf 1216014783430656015)) (node (lf 93091568025198314593222676) (lf 6420169582758764707864) (lf 9002758795676143108132) (lf 93091568025198314593222676)) (node (lf 5436416017) (lf 7379481348182792060968) (lf 5436416017) (lf 5436416017)) (node (lf 9298240007368016167116) (lf 1157559254183215118) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118209782161559) (lf 3424633) (lf 7305649321597894688782) (lf 118209782161559)) (node (lf 1548349) (lf 7527091320773662916632) (lf 9076861025044543668262) (lf 1548349)) (node (lf 103367511432038939215151174) (lf 8043744281021662281772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134705544077493) (lf 141300800765978) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 999887088878010510) (lf 1135014319085289502) (lf 891803990382395412) (lf 999887088878010510)) (node (lf 1515681) (lf 6862963500321660567580) (lf 1515681) (lf 1515681)) (node (lf 1126021967399051474) (lf 9298276008120105762874) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9298289549712696230074) (lf 1157562556476244038) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7315234829) (lf 6420169578360718196752) (lf 7748515298953851863062) (lf 7315234829)) (node (lf 8043708269824413548682) (lf 9371720695450234617886) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1777873) (lf 725156514947497992) (lf 1777873) (lf 1777873)) (node (lf 3408145) (lf 9076473698983914684424) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 1597587) (lf 3162391) (lf 945830694041632776) (lf 1597587)) (node (lf 103915460010125) (lf 7822122127965194256400) (lf 891795196571336726) (lf 103915460010125)) (node (lf 59928820162635) (lf 8855220868584682405918) (lf 59928820162635) (lf 59928820162635)) (node (lf 9445732885817342951584) (lf 725162012505718792) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113810124972175) (lf 3408201) (lf 7231799293808627335180) (lf 113810124972175)) (node (lf 16443154597) (lf 7895909108658213191704) (lf 7748515306650433257508) (lf 16443154597)) (node (lf 14027448465) (lf 7896026211044618059816) (lf 14027448465) (lf 14027448465)) (node (lf 9298240007367613317292) (lf 10804740116) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 963857191877664914) (lf 3187075) (lf 9076536752677232869390) (lf 963857191877664914)) (node (lf 4094074925) (lf 9150404799263056248856) (lf 891820485338775620) (lf 4094074925)) (node (lf 119311441649815) (lf 9298140892434703007788) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298262528114529304756) (lf 129753177489434) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 270367) (lf 918841537642201128) (lf 1098969576328445972) (lf 270367)) (node (lf 9445588753034933305504) (lf 6862972507520915324956) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869909) (lf 7896161336625625464904) (lf 6241869909) (lf 6241869909)) (node (lf 68727732019293) (lf 1157554860163170378) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 22541666230281) (lf 3375389) (lf 7748380183268449107976) (lf 22541666230281)) (node (lf 12819226791) (lf 8043537100045640073232) (lf 90166933094426) (lf 12819226791)) (node (lf 130306960629963) (lf 7822257243650597011486) (lf 130306960629963) (lf 130306960629963)) (node (lf 860231) (lf 1157562552315494408) (lf 860231) (lf 860231))) (node (node (lf 44531361898505) (lf 3457359) (lf 747674510937079820) (lf 44531361898505)) (node (lf 135802102669463) (lf 9150296712871999160344) (lf 9076707901557701165092) (lf 135802102669463)) (node (lf 8929206034056162730178) (lf 8043708250025619996712) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 62129722695761) (lf 111059332055060) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 50029859676187) (lf 3441023) (lf 909805197034340366) (lf 50029859676187)) (node (lf 9298010295745849426076) (lf 9371864807339775852568) (lf 1107993268392362052) (lf 9298010295745849426076)) (node (lf 9076798001593970114710) (lf 9372026949020989390894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805995245751) (lf 141298250874916) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1026919682631073957) (lf 918841538447507508) (lf 1107994367903711252) (lf 1026919682631073957)) (node (lf 1026937276964839618) (lf 7822257242551085383708) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 14832803997) (lf 9298140910026889052236) (lf 14832803997) (lf 14832803997)) (node (lf 9445872513900345000124) (lf 141304022384744) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1155085) (lf 3195179) (lf 909801898499457032) (lf 1155085)) (node (lf 11879702673) (lf 7527109330774125920272) (lf 107759119400986) (lf 11879702673)) (node (lf 12322848423588720623686) (lf 9150503881753393463326) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1925323) (lf 891801246301208588) (lf 1925323) (lf 1925323))) (node (node (lf 7674566190327676371080) (lf 3539291) (lf 9224263826554996965388) (lf 7674566190327676371080)) (node (lf 3825639449) (lf 9297915701458217795608) (lf 7748515307749944885286) (lf 3825639449)) (node (lf 102762974726246480931749908) (lf 6862999537914772619308) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023667) (lf 88520752578582) (lf 2023667) (lf 2023667))) (node (node (lf 85837127537679366701088780) (lf 900827138058944536) (lf 82470351585300) (lf 85837127537679366701088780)) (node (lf 12819292335) (lf 9298275989428408090648) (lf 9076861042636729712710) (lf 12819292335)) (node (lf 16711885013) (lf 9371846809433940754486) (lf 16711885013) (lf 16711885013)) (node (lf 136905775554777) (lf 1157559255793827878) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 57727112241189) (lf 954875284275494988) (lf 1108015258624950292) (lf 57727112241189)) (node (lf 99135754527527676485861384) (lf 9371873816738053865500) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 14967070927) (lf 9372026969911710318676) (lf 14967070927) (lf 14967070927)) (node (lf 9445881521099733975230) (lf 9076428662987640897544) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 918820095555379338) (lf 3424567) (lf 639588119879991308) (lf 918820095555379338)) (node (lf 16308986003) (lf 8043735258429244735504) (lf 1108000964973576218) (lf 16308986003)) (node (lf 122609439662223) (lf 9372026940224896368670) (lf 122609439662223) (lf 122609439662223)) (node (lf 130307900154029) (lf 88520215707662) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47830836387863) (lf 3457393) (lf 945833992576466958) (lf 47830836387863)) (node (lf 4094124059) (lf 9150368770466037219352) (lf 9076707902657212792870) (lf 4094124059)) (node (lf 65426915254355) (lf 7600977387255553949740) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664576213) (lf 1125988427595989014) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 52228882882575) (lf 1144021518205829148) (lf 747687700647411732) (lf 52228882882575)) (node (lf 96718788214909369626001440) (lf 9297870667660967264284) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 104576584825608357357961242) (lf 7822347331036307374138) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204713140459) (lf 1157560357318737988) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 828759099802173576) (lf 1144046259834699888) (lf 8707601875600417259542) (lf 828759099802173576)) (node (lf 181424653697099) (lf 6862945487022662680606) (lf 181424653697099) (lf 181424653697099)) (node (lf 1056849) (lf 9372081032898448162936) (lf 1056849) (lf 1056849)) (node (lf 3416479) (lf 945830694041583624) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 303113) (lf 3326231) (lf 7231862342004387381256) (lf 303113)) (node (lf 846773498580074636) (lf 9297861653864642740240) (lf 8707809041183276679190) (lf 846773498580074636)) (node (lf 59928551710733) (lf 8043591150937750011934) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990891) (lf 747686057956655112) (lf 1990891) (lf 1990891))) (node (node (lf 113811198697611) (lf 3539273) (lf 1062926485121351692) (lf 113811198697611)) (node (lf 1499191) (lf 6346391613663047041048) (lf 9076680879959936892964) (lf 1499191)) (node (lf 16174948553) (lf 8043618178033072422952) (lf 16174948553) (lf 16174948553)) (node (lf 17114734767) (lf 90168610816020) (lf 17114734767) (lf 17114734767))) (node (node (lf 1253401) (lf 3309947) (lf 747675610448707598) (lf 1253401)) (node (lf 8389107757) (lf 7600896311467144855576) (lf 9224263857341322543172) (lf 8389107757)) (node (lf 135804116164807) (lf 9298276000423524368428) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827109511255) (lf 135250735710234) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1319071) (lf 878300894926897196) (lf 909834881834975252) (lf 1319071)) (node (lf 1728707) (lf 9371729701549977747484) (lf 1728707) (lf 1728707)) (node (lf 6241820749) (lf 9298140907827865796680) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672658419804) (lf 141301337882706) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 92919001391241) (lf 3490077) (lf 9076545756577952743432) (lf 92919001391241)) (node (lf 1450033) (lf 7600833256674315042832) (lf 1125990074983677978) (lf 1450033)) (node (lf 130306155323533) (lf 9150422816960100646942) (lf 130306155323533) (lf 130306155323533)) (node (lf 581671) (lf 76974471151628) (lf 581671) (lf 581671))) (node (node (lf 82208726765350394861289480) (lf 3227987) (lf 9224119711366920847372) (lf 82208726765350394861289480)) (node (lf 12282290327) (lf 6420223625954293252120) (lf 9002956954059747770404) (lf 12282290327)) (node (lf 8929206034056095482002) (lf 9298140890235679752232) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161131920359472) (lf 141301337702420) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1270064574955225115) (lf 878285499884830736) (lf 1098956382189453326) (lf 1270064574955225115)) (node (lf 4228341791) (lf 9150512885654113337368) (lf 9224480030123436720196) (lf 4228341791)) (node (lf 5973401625) (lf 7600896326860307644468) (lf 5973401625) (lf 5973401625)) (node (lf 1117028513516011702) (lf 1157560355171254308) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1368103) (lf 1144021519816441908) (lf 1062960569982205972) (lf 1368103)) (node (lf 118211393167559) (lf 9150422815860589019164) (lf 118211393167559) (lf 118211393167559)) (node (lf 1826911) (lf 9298276018015710412876) (lf 1826911) (lf 1826911)) (node (lf 14093889002893577470046) (lf 1157562559026380908) (lf 14093889002893577470046) (lf 14093889002893577470046)))) (node (node (node (lf 42334217707533) (lf 3326251) (lf 9002956938666584981512) (lf 42334217707533)) (node (lf 16174686381) (lf 9297996761853464100880) (lf 1126007667169984538) (lf 16174686381)) (node (lf 14027448523) (lf 9298086841542593069086) (lf 14027448523) (lf 14027448523)) (node (lf 68727060930605) (lf 76974471839756) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237139) (lf 3440993) (lf 9002956940865608237068) (lf 1237139)) (node (lf 8120639513) (lf 7600833261072361553944) (lf 9076680881059448520742) (lf 8120639513)) (node (lf 121510330785989) (lf 9371756731943835041836) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007157) (lf 882794047717539862) (lf 2007157) (lf 2007157))) (node (node (lf 103364831715468) (lf 981891931351760920) (lf 1125982378402168852) (lf 103364831715468)) (node (lf 17114325167) (lf 6346391615862070296604) (lf 9076743951245441122378) (lf 17114325167)) (node (lf 16711884953) (lf 9371909859828724056118) (lf 16711884953) (lf 16711884953)) (node (lf 1153058410315284664) (lf 1157533969039278148) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 89464347826477860678582280) (lf 1144026468625399884) (lf 1126035154961088532) (lf 89464347826477860678582280)) (node (lf 114912455614601) (lf 9371900838335818137628) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114587351) (lf 9372026971011221946454) (lf 17114587351) (lf 17114587351)) (node (lf 1056889) (lf 7231763262812585050120) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1171471) (lf 3375425) (lf 747674506507747340) (lf 1171471)) (node (lf 133053390684306) (lf 9298140877041540218896) (lf 1108019656671526938) (lf 133053390684306)) (node (lf 5436465225) (lf 6862963506918730334248) (lf 5436465225) (lf 5436465225)) (node (lf 139104396091597) (lf 1157516373229092878) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1252047977422454807) (lf 3178869) (lf 675618016410648590) (lf 1252047977422454807)) (node (lf 8254906427) (lf 7379508360984463310872) (lf 9076743931454231822374) (lf 8254906427)) (node (lf 65427317907539) (lf 9298077842039919706156) (lf 65427317907539) (lf 65427317907539)) (node (lf 139104933028053) (lf 91270269943834) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 86441664369572614550798358) (lf 878304192522305566) (lf 945846087204503572) (lf 86441664369572614550798358)) (node (lf 1564833) (lf 6862945485923151052828) (lf 1564833) (lf 1564833)) (node (lf 138003542139083) (lf 8043744288718243676218) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578791611) (lf 1157540566243360838) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 19998818348) (lf 7895891089861657165840) (lf 7748380190965030502422) (lf 19998818348)) (node (lf 113813212455051) (lf 8043537107742221467678) (lf 113813212455051) (lf 113813212455051)) (node (lf 1827025) (lf 10805583898) (lf 1827025) (lf 1827025)) (node (lf 3547567) (lf 1107960283042840584) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 565261) (lf 3473689) (lf 738665112659066888) (lf 565261)) (node (lf 1062952877763625100) (lf 7379409277394614468624) (lf 9076861016248450646038) (lf 1062952877763625100)) (node (lf 100344827939109294114947084) (lf 6863008537417445982238) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443613413) (lf 1157533965012746248) (lf 16443613413) (lf 16443613413))) (node (node (lf 927837190414786698) (lf 3260747) (lf 7453223273088327909388) (lf 927837190414786698)) (node (lf 65425170161687) (lf 6862900447727854010392) (lf 891802893152731172) (lf 65425170161687)) (node (lf 50033618231379) (lf 7896107275837910876200) (lf 50033618231379) (lf 50033618231379)) (node (lf 15772278959) (lf 141298384551956) (lf 15772278959) (lf 15772278959))) (node (node (lf 84628054252200188107194376) (lf 3416479) (lf 7453367389375915655182) (lf 84628054252200188107194376)) (node (lf 12685107357) (lf 7600959361861928157208) (lf 9224281871739832057924) (lf 12685107357)) (node (lf 122609976533143) (lf 9371756733043346669614) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975031351) (lf 747687708901818404) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351717) (lf 981891932693938220) (lf 1098986069003108372) (lf 1351717)) (node (lf 117111747322053) (lf 8043591149838238384156) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241755165) (lf 9372026963314640552008) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792886373586534460) (lf 1157560358258262098) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 92369178460297) (lf 3522847) (lf 882780300735184904) (lf 92369178460297)) (node (lf 7583703087) (lf 9371720687753653223440) (lf 945847186716147738) (lf 7583703087)) (node (lf 8707854109071898132676) (lf 7600959365160463040542) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528037642313) (lf 141296639623180) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 82209907429036952849055752) (lf 3391829) (lf 882782499758440460) (lf 82209907429036952849055752)) (node (lf 135802505322647) (lf 7379454317788934766616) (lf 1098968476817358884) (lf 135802505322647)) (node (lf 64327135158341) (lf 9298275998224501112872) (lf 64327135158341) (lf 64327135158341)) (node (lf 16174948529) (lf 141303082745876) (lf 16174948529) (lf 16174948529))) (node (node (lf 15944730714125) (lf 918841536031588368) (lf 9224480000436622770190) (lf 15944730714125)) (node (lf 8523341879) (lf 8043744270026546003992) (lf 9224281872839343685702) (lf 8523341879)) (node (lf 8120901705) (lf 8043699249423435006004) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393833) (lf 891803996489564198) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 100617059377319) (lf 954870335869190202) (lf 115455700910100) (lf 100617059377319)) (node (lf 1646665) (lf 8043681221830785957916) (lf 1646665) (lf 1646665)) (node (lf 6376087583) (lf 9371900865823608832078) (lf 6376087583) (lf 6376087583)) (node (lf 14093889002893308837950) (lf 1157562559697469558) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 112709673787531) (lf 3506477) (lf 1098953083654569992) (lf 112709673787531)) (node (lf 12550856885) (lf 9371846788543219826704) (lf 1062958370958917658) (lf 12550856885)) (node (lf 14027448463) (lf 9371900839435329765406) (lf 14027448463) (lf 14027448463)) (node (lf 1639378441600868396) (lf 1098966829160628236) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 29139004497941) (lf 3539297) (lf 1107962482066784268) (lf 29139004497941)) (node (lf 16711622839) (lf 6715398552731947221016) (lf 891803992664358950) (lf 16711622839)) (node (lf 9003002018649834406084) (lf 7527109346167288709164) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329169461) (lf 1157536164975558678) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302559) (lf 878296495806578716) (lf 108856348983316) (lf 1302559)) (node (lf 516145) (lf 6862900449926877265948) (lf 9224480037820018114642) (lf 516145)) (node (lf 52232909905947) (lf 9372080996614564446262) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056315) (lf 1157540566109143108) (lf 2056315) (lf 2056315))) (node (node (lf 92919941079177) (lf 981901280086278228) (lf 909809593067192342) (lf 92919941079177)) (node (lf 972891882211819716) (lf 9298140883638609985564) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 17114587295) (lf 9298239996915272777818) (lf 17114587295) (lf 17114587295)) (node (lf 2105593) (lf 9076437670186895654920) (lf 2105593) (lf 2105593)))) (node (node (node (lf 43433863667727) (lf 3506497) (lf 945832893064839180) (lf 43433863667727)) (node (lf 11363464596172608667668) (lf 9372080975723843518480) (lf 7748380198661611896868) (lf 11363464596172608667668)) (node (lf 7583965261) (lf 8043555127638289121320) (lf 7583965261) (lf 7583965261)) (node (lf 139104127590573) (lf 1157536164438687758) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118207768879251) (lf 3211639) (lf 1107963581577773070) (lf 118207768879251)) (node (lf 16845873339) (lf 8043591147639215128600) (lf 1107976775717945382) (lf 16845873339)) (node (lf 65426781003799) (lf 8043708252224643252268) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461525) (lf 108862456250394) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 122606218043535) (lf 963877533244899358) (lf 1107975676205760532) (lf 122606218043535)) (node (lf 1548449) (lf 8043537106642709839900) (lf 1548449) (lf 1548449)) (node (lf 138003407855819) (lf 9371927876426256826426) (lf 138003407855819) (lf 138003407855819)) (node (lf 9372081034555501134010) (lf 1157559257941311558) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 7315267629) (lf 5829873768000938803216) (lf 9224119716864478986262) (lf 7315267629)) (node (lf 129207314800843) (lf 8043555122140730982430) (lf 129207314800843) (lf 129207314800843)) (node (lf 1810641) (lf 141303753916449) (lf 1810641) (lf 1810641)) (node (lf 3293455) (lf 7231799291609604079624) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1122313) (lf 3244315) (lf 9224110701968642834440) (lf 1122313)) (node (lf 3154436111) (lf 9371657637358869921808) (lf 882795691481792538) (lf 3154436111)) (node (lf 114912724082829) (lf 9371765731446508404766) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443547813) (lf 1157554855733985288) (lf 16443547813) (lf 16443547813))) (node (node (lf 9346855575561) (lf 3457357) (lf 9076536751577721241612) (lf 9346855575561)) (node (lf 12416639143) (lf 7822131139562495524888) (lf 9224263839749136498724) (lf 12416639143)) (node (lf 185823505596499) (lf 7600977385056530694184) (lf 185823505596499) (lf 185823505596499)) (node (lf 131957100495022) (lf 141300398063636) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 972878685320454294) (lf 3539325) (lf 9076680867865308987406) (lf 972878685320454294)) (node (lf 16980091061) (lf 9298059816646293913624) (lf 9076743947946906239044) (lf 16980091061)) (node (lf 8191327264458147414166) (lf 7600959373956556062766) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204444672215) (lf 909817293339967524) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 125905692598437) (lf 954870335063883822) (lf 945864778902454292) (lf 125905692598437)) (node (lf 8412670172896167502018) (lf 9371765730346996776988) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980353243) (lf 9298113888429124780108) (lf 16980353243) (lf 16980353243)) (node (lf 139105067180221) (lf 141303619682408) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 9597722763) (lf 3424553) (lf 7453376393276635529224) (lf 9597722763)) (node (lf 7583703081) (lf 9297942718657935556624) (lf 1125991174495322138) (lf 7583703081)) (node (lf 8707854107422429315212) (lf 9371846796239801221150) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941739) (lf 747686058225090572) (lf 1941739) (lf 1941739))) (node (node (lf 114908697059465) (lf 3424599) (lf 7453376395475658784780) (lf 114908697059465)) (node (lf 3825655861) (lf 7895963151853741735960) (lf 9224434976534976888868) (lf 3825655861)) (node (lf 51132995510293) (lf 7600842279266732589100) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662547) (lf 135250735710228) (lf 16443662547) (lf 16443662547))) (node (node (lf 51129237069837) (lf 878288798956634136) (lf 882787994900283412) (lf 51129237069837)) (node (lf 12819325111) (lf 9298140881439586730008) (lf 1062958370959196230) (lf 12819325111)) (node (lf 14564384969) (lf 9372026952319524274228) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955258445950943288) (lf 91270270484518) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12215189671) (lf 963880284506996808) (lf 129749620686868) (lf 12215189671)) (node (lf 57729259986953) (lf 8043699236229295472668) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523604047) (lf 9372081009808703979598) (lf 8523604047) (lf 8523604047)) (node (lf 17114816703) (lf 7231754255613330292744) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 112710479126669) (lf 3522863) (lf 9076897037348888281096) (lf 112710479126669)) (node (lf 16308936851) (lf 9298077826646756917264) (lf 111057654333466) (lf 16308936851)) (node (lf 14966972619) (lf 9150566932148176764958) (lf 14966972619) (lf 14966972619)) (node (lf 132507057873101) (lf 1157562552583929868) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5704491029) (lf 3285391) (lf 747675606019375118) (lf 5704491029)) (node (lf 12416524441) (lf 7600842268271616311320) (lf 9224263840848648126502) (lf 12416524441)) (node (lf 1098999269653364932) (lf 8043618180232095678508) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1675407238955171892) (lf 1157554856673509398) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 34636696870927) (lf 918841536836894748) (lf 129749620047892) (lf 34636696870927)) (node (lf 1056829) (lf 7895918118056491204636) (lf 1056829) (lf 1056829)) (node (lf 50033349713947) (lf 8043699252721969889338) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243499579) (lf 1157554859760517188) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 101716168319113) (lf 1135024766928781398) (lf 7305649325995941199894) (lf 101716168319113)) (node (lf 972891882211819656) (lf 9372080982320913285148) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 761945) (lf 9372081016405773746266) (lf 761945) (lf 761945)) (node (lf 3252619) (lf 747672307484491784) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1216014783430770703) (lf 3227973) (lf 1107962482066096140) (lf 1216014783430770703)) (node (lf 12416622757) (lf 6715317487938654404632) (lf 9076545771971115532324) (lf 12416622757)) (node (lf 7583965201) (lf 8043564134837543878696) (lf 7583965201) (lf 7583965201)) (node (lf 9298240007368016167084) (lf 1157560353694859278) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 100615985488019) (lf 3449251) (lf 7453223274187839537166) (lf 100615985488019)) (node (lf 4094124085) (lf 7600878297068635340824) (lf 9076897053841562697766) (lf 4094124085)) (node (lf 103367511432038939215151126) (lf 8855401020266358947884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298276040563618513108) (lf 115459526115354) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 999903581619609750) (lf 878296496611885096) (lf 909818389160312852) (lf 999903581619609750)) (node (lf 2105529) (lf 7527046286976412385308) (lf 2105529) (lf 2105529)) (node (lf 1126021967399051466) (lf 9372062984415078187066) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 9372076526007534436538) (lf 945866981079924810) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 90673421238059478307602444) (lf 6641530507245635469328) (lf 882787997316579350) (lf 90673421238059478307602444)) (node (lf 8634004080183119200394) (lf 6862972508620426952734) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2105561) (lf 1157502079175065608) (lf 2105561) (lf 2105561)) (node (lf 3440913) (lf 738665108095582216) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 13020315786) (lf 3211543) (lf 74773770223624) (lf 13020315786)) (node (lf 130304812884133) (lf 8043483056850111528976) (lf 9076689879462610255894) (lf 130304812884133)) (node (lf 59928551710789) (lf 9297942726354516951070) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925349) (lf 1157507576733286408) (lf 1925349) (lf 1925349))) (node (node (lf 113811198713999) (lf 3424585) (lf 738667307118837772) (lf 113811198713999)) (node (lf 134702591025317) (lf 8043483061248158040088) (lf 882795693897973796) (lf 134702591025317)) (node (lf 14027432137) (lf 9371765736944066543656) (lf 14027432137) (lf 14027432137)) (node (lf 17114734827) (lf 8657256468) (lf 17114734827) (lf 17114734827))) (node (node (lf 963870386017198226) (lf 3219847) (lf 7231871352502177021966) (lf 963870386017198226)) (node (lf 4094074909) (lf 9297978751853001097240) (lf 8707755023276515573828) (lf 4094074909)) (node (lf 122609976631495) (lf 9371927868729675431980) (lf 122609976631495) (lf 122609976631495)) (node (lf 9298276040562678857908) (lf 141303082745882) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 270365) (lf 954870334661230632) (lf 1107976775717404692) (lf 270365)) (node (lf 1614019) (lf 7527055294175667142684) (lf 1614019) (lf 1614019)) (node (lf 6241869901) (lf 8855392028460266979400) (lf 6241869901) (lf 6241869901)) (node (lf 68727732019261) (lf 1157560357721391178) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 40133852274697) (lf 3391773) (lf 747672311913824264) (lf 40133852274697)) (node (lf 11745419407) (lf 6420241635954756255760) (lf 1062939679260966938) (lf 11745419407)) (node (lf 121509793849485) (lf 7896044219945569435678) (lf 121509793849485) (lf 121509793849485)) (node (lf 860199) (lf 725157614727577612) (lf 860199) (lf 860199))) (node (node (lf 26939175837705) (lf 3539279) (lf 8707610877302113878028) (lf 26939175837705)) (node (lf 12819292327) (lf 9297870665461944008728) (lf 9224281854147646013476) (lf 12819292327)) (node (lf 8043744303020015894674) (lf 9371873823335123632168) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129722695729) (lf 141300800765972) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 50031738724379) (lf 3473791) (lf 9076707889463073259534) (lf 50031738724379)) (node (lf 1564735) (lf 7822347312344609701912) (lf 1126007667170279492) (lf 1564735)) (node (lf 1777753) (lf 9372080992216517935150) (lf 1777753) (lf 1777753)) (node (lf 140204310192311) (lf 1062939679260966945) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125355869667493) (lf 954870335466537012) (lf 1126008766681628692) (lf 125355869667493)) (node (lf 1630279) (lf 7896044218846057807900) (lf 1630279) (lf 1630279)) (node (lf 16980353229) (lf 9371927886321861476428) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513899808129212) (lf 1157559260491448428) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1946296333) (lf 3244331) (lf 9076707886164538376200) (lf 1946296333)) (node (lf 16174686383) (lf 7600896307069098344464) (lf 1062957271447273498) (lf 16174686383)) (node (lf 100948774286038799349235726) (lf 9298077834343338311710) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846250187) (lf 1157536164304470028) (lf 16846250187) (lf 16846250187))) (node (node (lf 7674638256168252850316) (lf 3318163) (lf 8707773006888699510796) (lf 7674638256168252850316)) (node (lf 8120639541) (lf 9371702677753190219800) (lf 882796793409601574) (lf 8120639541)) (node (lf 102762974726248130400518164) (lf 7527082324569524437036) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16846315731) (lf 141297310711830) (lf 16846315731) (lf 16846315731))) (node (node (lf 85837127663781805736280084) (lf 927848735823216664) (lf 1062931982679457812) (lf 85837127663781805736280084)) (node (lf 12819292319) (lf 9372062965723380514840) (lf 9224434995226674561094) (lf 12819292319)) (node (lf 14564368537) (lf 9371864823832450269238) (lf 14564368537) (lf 14564368537)) (node (lf 136905775554745) (lf 1107976778603741222) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 57727112241161) (lf 963882483530252364) (lf 1126029657402867732) (lf 57727112241161)) (node (lf 114912455614661) (lf 7896161312436369653788) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114587355) (lf 9298276022413756923988) (lf 17114587355) (lf 17114587355)) (node (lf 2105473) (lf 639585915219591176) (lf 2105473) (lf 2105473)))) (node (node (node (lf 918828891648401546) (lf 3359035) (lf 9076437672385918910476) (lf 918828891648401546)) (node (lf 102266796671122) (lf 9298113855443775946768) (lf 1126015363751493658) (lf 102266796671122)) (node (lf 13893165199) (lf 9298275992726942973982) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091621) (lf 141296773840910) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 47832447000599) (lf 3482023) (lf 78072305057806) (lf 47832447000599)) (node (lf 8254890043) (lf 9297942723055982067736) (lf 9224281855247157641254) (lf 8254890043)) (node (lf 48934106587159) (lf 7896125292435443646508) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664576181) (lf 1157562553255018518) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 52231030431767) (lf 878294296917508126) (lf 882795691481792532) (lf 52231030431767)) (node (lf 1564861) (lf 9371657643955939688476) (lf 1564861) (lf 1564861)) (node (lf 104576584825608357357895706) (lf 8043708259921224646714) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204713140443) (lf 1157562556342026308) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 828759099802157192) (lf 1144052856904466556) (lf 9002749780780306956310) (lf 828759099802157192)) (node (lf 181425459003467) (lf 7379454321087469649950) (lf 181425459003467) (lf 181425459003467)) (node (lf 106390194915959185433296928) (lf 88520082333708) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3449251) (lf 74773770174472) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 565257) (lf 3375385) (lf 7305649318299359805448) (lf 565257)) (node (lf 1062952877965025444) (lf 9371648630159615164432) (lf 1098960780235964438) (lf 1062952877965025444)) (node (lf 44535388872717) (lf 8855247890182446678046) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925315) (lf 882794046778015752) (lf 1925315) (lf 1925315))) (node (node (lf 113811198828687) (lf 3162443) (lf 6125057699778824273932) (lf 113811198828687)) (node (lf 31339772698647) (lf 6420178589958019465240) (lf 9224254832549881741348) (lf 31339772698647)) (node (lf 14027399313) (lf 9297996775047603634216) (lf 14027399313) (lf 14027399313)) (node (lf 16174932143) (lf 141298250317844) (lf 16174932143) (lf 16174932143))) (node (node (lf 13745439023113) (lf 3342715) (lf 9002758783581515202574) (lf 13745439023113)) (node (lf 8389107741) (lf 7896044216647034552344) (lf 7748542345840383574084) (lf 8389107741)) (node (lf 118211661586583) (lf 9372062976718496792620) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827109511223) (lf 141303753916442) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1319069) (lf 900827139401121836) (lf 945863679390810132) (lf 1319069)) (node (lf 1613893) (lf 6862999529118679597084) (lf 1613893) (lf 1613893)) (node (lf 8389369941) (lf 9371927884122838220872) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658419772) (lf 1062964971585765458) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 110511187435657) (lf 3359007) (lf 9224119709167897591816) (lf 110511187435657)) (node (lf 3288719405) (lf 7895981161854204739600) (lf 882796790993436698) (lf 3288719405)) (node (lf 121509793800333) (lf 9297996769550045495326) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121098345) (lf 141296639574028) (lf 8121098345) (lf 8121098345))) (node (node (lf 82209907356971112272592904) (lf 3277139) (lf 7305793435686459179020) (lf 82209907356971112272592904)) (node (lf 16577388711) (lf 6641584554839210524696) (lf 9076743930354720194596) (lf 16577388711)) (node (lf 1744981) (lf 9371927866530652176424) (lf 1744981) (lf 1744981)) (node (lf 111225898279994892218925104) (lf 10805379092) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1270064576834273307) (lf 878288798419763216) (lf 1107963581578412046) (lf 1270064576834273307)) (node (lf 8523341883) (lf 9298086838244058185752) (lf 7748542346939895201862) (lf 8523341883)) (node (lf 5973385289) (lf 8043618184630142189620) (lf 5973385289) (lf 5973385289)) (node (lf 1144050661371592886) (lf 1125990077601628196) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 30239724216359) (lf 954870335600754742) (lf 1098989367538040852) (lf 30239724216359)) (node (lf 113263121064130) (lf 9297996768450533867548) (lf 113263121064130) (lf 113263121064130)) (node (lf 6376087639) (lf 9372062994310682837068) (lf 6376087639) (lf 6376087639)) (node (lf 14093889002893577470014) (lf 1108019657409740916) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 3020136461) (lf 3391789) (lf 9076743914961557405704) (lf 3020136461)) (node (lf 11879653521) (lf 9371783738148436525072) (lf 909835981346619418) (lf 11879653521)) (node (lf 114912858300559) (lf 7896161313535881281566) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722466349) (lf 141296640262156) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161207443) (lf 3473761) (lf 9076743917160580661260) (lf 14161207443)) (node (lf 12416639157) (lf 7895981166252251250712) (lf 9224254833649393369126) (lf 12416639157)) (node (lf 134704470319301) (lf 6863008545114027376684) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867093) (lf 1157532866440626198) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 120958896832669) (lf 1144021517937393688) (lf 90162369609748) (lf 120958896832669)) (node (lf 17114325151) (lf 6420178592157042720796) (lf 1107996566927245386) (lf 17114325151)) (node (lf 1794139) (lf 9371927874227233570870) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812229816) (lf 909834887673495620) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 89464347826477860678565896) (lf 954876383787122766) (lf 738672804676976662) (lf 89464347826477860678565896)) (node (lf 119310502125705) (lf 8043744272225569259548) (lf 119310502125705) (lf 119310502125705)) (node (lf 14967038111) (lf 9298276023513268551766) (lf 14967038111) (lf 14967038111)) (node (lf 1056881) (lf 7305550239107557474312) (lf 1056881) (lf 1056881)))) (node (node (node (lf 25840603766799) (lf 3408193) (lf 882782497342128140) (lf 25840603766799)) (node (lf 133053390700690) (lf 9371927853336512643088) (lf 7231871364596804927524) (lf 133053390700690)) (node (lf 7583965263) (lf 7527046293573482151976) (lf 7583965263) (lf 7583965263)) (node (lf 139104396091565) (lf 882794047180668942) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1252047979033067543) (lf 3195253) (lf 738668406630465550) (lf 1252047979033067543)) (node (lf 67624193450011) (lf 7527082313574408159256) (lf 9224317884044176670758) (lf 67624193450011)) (node (lf 52232641470487) (lf 9371864818334892130348) (lf 52232641470487) (lf 52232641470487)) (node (lf 139104933028021) (lf 141298384551962) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 86441664369572614550798350) (lf 900827138461597726) (lf 90166933094420) (lf 86441664369572614550798350)) (node (lf 2105535) (lf 7379454319987958022172) (lf 2105535) (lf 2105535)) (node (lf 122610245066955) (lf 8855419042361449857082) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578660539) (lf 108862456528966) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 19998916652) (lf 8043465042451602014224) (lf 747680008495218710) (lf 19998916652)) (node (lf 129207314784459) (lf 9150341752166807830558) (lf 129207314784459) (lf 129207314784459)) (node (lf 2105567) (lf 17247830049) (lf 2105567) (lf 2105567)) (node (lf 3383707) (lf 1125974681820758024) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 303125) (lf 3490073) (lf 8707601867903835865096) (lf 303125)) (node (lf 8707709976289488437388) (lf 7526983229984559317008) (lf 9076897045045469675542) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 7379517371482252951582) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676933) (lf 1157540562082611208) (lf 15906676933) (lf 15906676933))) (node (node (lf 927837191354318991) (lf 3293515) (lf 7748371178268217606156) (lf 927837191354318991)) (node (lf 65424633159703) (lf 7379409281792660979736) (lf 8707755005684329529380) (lf 65424633159703)) (node (lf 1522266157846528083) (lf 9150485872852442087464) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 17114456239) (lf 107756703195156) (lf 17114456239) (lf 17114456239))) (node (node (lf 119307280507017) (lf 3441021) (lf 7748515294555805351950) (lf 119307280507017)) (node (lf 16980091067) (lf 7822320290746845429784) (lf 945863680867319876) (lf 16980091067)) (node (lf 135804653068439) (lf 8043618181331607306286) (lf 135804653068439) (lf 135804653068439)) (node (lf 13798732086666477617206) (lf 882795697723179044) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 29140078370853) (lf 1144021519279570988) (lf 1107993268392067092) (lf 29140078370853)) (node (lf 125907840344261) (lf 6863008536317934354460) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389369885) (lf 9298276015816687157320) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245805) (lf 1157562557281550418) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 109961364504713) (lf 3178789) (lf 8707745983091911983112) (lf 109961364504713)) (node (lf 3288702993) (lf 6862972500923845558288) (lf 91266444738586) (lf 3288702993)) (node (lf 8117504253868195217548) (lf 7896107270340352737310) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528037642281) (lf 738667307118895116) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 79724190736521) (lf 3424597) (lf 9002893890470824935436) (lf 79724190736521)) (node (lf 135801968320663) (lf 7527028270378879615000) (lf 1107975676206317604) (lf 135801968320663)) (node (lf 46734814781461) (lf 9372080988917983051816) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011597390000) (lf 134148203487252) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 33537051025429) (lf 954870333050617872) (lf 82465117093908) (lf 33537051025429)) (node (lf 4228243487) (lf 9150548914451132366872) (lf 945864780378947654) (lf 4228243487)) (node (lf 5973286937) (lf 9371864822732938641460) (lf 5973286937) (lf 5973286937)) (node (lf 66528306077753) (lf 1157533967026012198) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 100067236446375) (lf 981891933633462330) (lf 1062964968028782612) (lf 100067236446375)) (node (lf 44535120453701) (lf 9371846795140289593372) (lf 44535120453701) (lf 44535120453701)) (node (lf 6376054863) (lf 9298140911126400680014) (lf 6376054863) (lf 6376054863)) (node (lf 17114816759) (lf 5239505895649074839560) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 112710479093899) (lf 3359023) (lf 1107960283043528712) (lf 112710479093899)) (node (lf 12282405011) (lf 7600977371862391160848) (lf 1107994367903711258) (lf 12282405011)) (node (lf 122609439695047) (lf 8043744273325080887326) (lf 122609439695047) (lf 122609439695047)) (node (lf 1639371844329504812) (lf 1157559254048997388) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 46731190542357) (lf 3178861) (lf 9076861010750892507148) (lf 46731190542357)) (node (lf 12416622761) (lf 6862972505321892069400) (lf 8707755006783841157158) (lf 12416622761)) (node (lf 990910679573217476) (lf 7600896322462261133356) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1675407239156768852) (lf 88520753217558) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 17044242358287) (lf 878300893853155356) (lf 111055640674324) (lf 17044242358287)) (node (lf 1056831) (lf 7526983236581629083676) (lf 1108015258624950376) (lf 1056831)) (node (lf 52232909840411) (lf 8043681238323460374586) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827377979483) (lf 107762944901188) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 97318121824393) (lf 1117009268907638868) (lf 82470351618070) (lf 97318121824393)) (node (lf 7969930299079227113608) (lf 9371927859933582409756) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 778333) (lf 9372026973210245202010) (lf 778333) (lf 778333)) (node (lf 2105585) (lf 675614712372822024) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1215997190170869775) (lf 3522881) (lf 76972793430028) (lf 1215997190170869775)) (node (lf 11363716799950966136868) (lf 5829873772398985314328) (lf 747687705076613156) (lf 11363716799950966136868)) (node (lf 5436448785) (lf 9150359772062875484200) (lf 5436448785) (lf 5436448785)) (node (lf 130307497500845) (lf 88520216346638) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615985504407) (lf 3252619) (lf 6125057700878335901710) (lf 100615985504407)) (node (lf 16845889723) (lf 6863008534118911098904) (lf 1125991174495862822) (lf 16845889723)) (node (lf 65427317907479) (lf 9371873825534146887724) (lf 65427317907479) (lf 65427317907479)) (node (lf 139104664461493) (lf 141300532297754) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 122608365592727) (lf 981891931754414110) (lf 1125990074983677972) (lf 122608365592727)) (node (lf 2105533) (lf 9371702679952213475356) (lf 2105533) (lf 2105533)) (node (lf 9224371956933029675210) (lf 9298239979323086733370) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9372081034555501002938) (lf 1107994370789785670) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 3020201997) (lf 6198808649475800924176) (lf 7305793441184017317910) (lf 3020201997)) (node (lf 120410416439435) (lf 9150359766565317345310) (lf 120410416439435) (lf 120410416439435)) (node (lf 2105565) (lf 141304022384673) (lf 2105565) (lf 2105565)) (node (lf 3326223) (lf 7748308125674411048968) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1677860873) (lf 3277083) (lf 7231871349203642138632) (lf 1677860873)) (node (lf 11142112670088899641358) (lf 6346436645261274316816) (lf 891802890870751258) (lf 11142112670088899641358)) (node (lf 121509793849541) (lf 7379535385880762466334) (lf 121509793849541) (lf 121509793849541)) (node (lf 15369543845) (lf 1098966828892192776) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854093) (lf 3490125) (lf 7231871351402665394188) (lf 26939175854093)) (node (lf 16577405111) (lf 7895918115857467949080) (lf 7748542328248197529636) (lf 16577405111)) (node (lf 120410953392339) (lf 8043699242826365239336) (lf 120410953392339) (lf 120410953392339)) (node (lf 139654084542638) (lf 108862456250388) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 7969822190145161576584) (lf 3359103) (lf 891790798524825614) (lf 7969822190145161576584)) (node (lf 12684992669) (lf 9371846792941266337816) (lf 9224317900536851087428) (lf 12684992669)) (node (lf 9076798002144061571222) (lf 9150485876150976970798) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204444672183) (lf 1157536165915082788) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 125906229469349) (lf 963877534318641198) (lf 108858631045140) (lf 125906229469349)) (node (lf 954875284611965122) (lf 7379535384781250838556) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14832853149) (lf 9371900864724097204300) (lf 14832853149) (lf 14832853149)) (node (lf 139104664527037) (lf 135250735710312) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13624254603) (lf 3457321) (lf 891787499989942280) (lf 13624254603)) (node (lf 7583703057) (lf 6862999522521609830416) (lf 891820483057057818) (lf 7583703057)) (node (lf 8707854109071898083468) (lf 7600977379558972555294) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846266603) (lf 1157516373094875148) (lf 16846266603) (lf 16846266603))) (node (node (lf 114910844559503) (lf 3539287) (lf 891789699013197836) (lf 114910844559503)) (node (lf 3825655833) (lf 8043537104443686584344) (lf 9224480012531250675748) (lf 3825655833)) (node (lf 64327135043605) (lf 8855220876281263800364) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007283) (lf 141303753916436) (lf 2007283) (lf 2007283))) (node (node (lf 51131384569883) (lf 878294296514854936) (lf 891795194289242132) (lf 51131384569883)) (node (lf 12819325103) (lf 9371927857734559154200) (lf 1098987168515031110) (lf 12819325103)) (node (lf 16711885015) (lf 9372080995515052818484) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445950812216) (lf 141298385092646) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12215238823) (lf 981894683016511560) (lf 134148204068884) (lf 12215238823)) (node (lf 57729259970569) (lf 9298077833243826683932) (lf 57729259970569) (lf 57729259970569)) (node (lf 6375989279) (lf 9150566961834990714964) (lf 6375989279) (lf 6375989279)) (node (lf 17114783967) (lf 7305541231908302716936) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 112711552868493) (lf 3391797) (lf 9224479997138087886856) (lf 112711552868493)) (node (lf 12550856851) (lf 9371864802941729341456) (lf 1107996566926999578) (lf 12550856851)) (node (lf 122609439694991) (lf 9298140884738121613342) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507057873069) (lf 88520215658510) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46732801187861) (lf 3375473) (lf 882783596853755918) (lf 46732801187861)) (node (lf 16711622825) (lf 7822203197156533583896) (lf 7748542329347709157414) (lf 16711622825)) (node (lf 1098999269854716100) (lf 9371783753541599313964) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 139104933028083) (lf 1157559254720086038) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 52228882915343) (lf 954870333855924252) (lf 134148203429908) (lf 52228882915343)) (node (lf 466993) (lf 8043492070646436053020) (lf 466993) (lf 466993)) (node (lf 67626072694811) (lf 9150503897146556252218) (lf 67626072694811) (lf 67626072694811)) (node (lf 1702428837122097210) (lf 1098986069003108385) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 6789194545579406164104) (lf 1144031966183538774) (lf 7453223278585886048278) (lf 6789194545579406164104)) (node (lf 972891882211803272) (lf 6420223629252828135454) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 761937) (lf 9298276037806919712880) (lf 761937) (lf 761937)) (node (lf 3285391) (lf 882780298318872584) (lf 3285391) (lf 3285391)))) (node (node (node (lf 96216999387275) (lf 3293509) (lf 1125976880844013580) (lf 96216999387275)) (node (lf 16443187381) (lf 6862891440528599253016) (lf 9224119724561060380708) (lf 16443187381)) (node (lf 14027448525) (lf 9150368779262130241576) (lf 14027448525) (lf 14027448525)) (node (lf 8855504637150434525356) (lf 1157562552718147598) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782145171) (lf 3473785) (lf 7748371179367729233934) (lf 118209782145171)) (node (lf 4094124077) (lf 7822239225953552613400) (lf 9224471006431507546150) (lf 4094124077)) (node (lf 119311441748167) (lf 9298122878036193493036) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298276040563618513076) (lf 141301337702426) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 999903581619609742) (lf 878300894658461736) (lf 945847186716147732) (lf 999903581619609742)) (node (lf 1450145) (lf 8043555121041219354652) (lf 1450145) (lf 1450145)) (node (lf 1126020867820241098) (lf 9372080998813587701818) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2072701) (lf 1157540566511796298) (lf 2072701) (lf 2072701))) (node (node (lf 97318390243469) (lf 6862891436130552741904) (lf 9002893895968383074326) (lf 97318390243469)) (node (lf 8634058123378647646346) (lf 7379481342685233922078) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1777825) (lf 725157614459142152) (lf 1777825) (lf 1777825)) (node (lf 3457297) (lf 747672307484540936) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p41402 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12ac256853b0b42137a9e9c26b04fa09bc188861f034e07c442287db100e03b427084ad237645fc7558ead18654ee60e88384986707449dc4be98046007c010801d03e601645f483e300fa1fc43ed884503d52fa65f48a9918660b5c9e8c191023f152c08f53bd84fa4ef40cd84ab095a2a2c29d93cf8322047a78ed3bf007e049c0ab800b27963c7436491b2a79b0cfc17c53cb803e4f2614680eb100e1f6c42281f0a78f07cc0f54f1da77e00fc001858b024e055c070801f014a062c036800b001e003400e826f04d64f0c9e28f1d03e221143ed87f1100e01f407684410b62138414783b325214f16188827d23663a9c8c68ea302320bdc30f8179070a069c1218a8ea7874eec8b553c1849206da9dfc1270266055c00f809b0016003c006806303e607ac42287db0fe2201c03e80eb051a001c1c3838907160e3430893bf0aba110c98153bfa7764a0a9dec31303fe09f48dd8eab1d5a4ee29ddc26f04d60c4c0ff827d23663a9c75193b985ee0e129dbc18d068205e29dac07d07ca1fc44838890a7671b249d153b1870e001a9d7c49b275b0f9c9d5c89311594ea6098875f1042231c4865307870e4c1a858c387071642c29d3c38b000d4e961c393a38c3e184a277c4ef09ce179a9d0c61f070e4e7e36490d8a7372484433535b81a245b2983c61f21b3190c3094eb98f6e1cc274dc3b3252524263db86430d31235e20183e68f6b1f242de87b4914f1f243da480b8f96165c1b2814b10de1f6648a88268ca71f3c35685b786ca239447388728ac71f2c3e7865489f704c440f87df112a0fa2274c91511c1111645683a991ee2422147c4f309d2158c2f388c11242232209fc13302ae007c01080a3014a062c0058009001a0874405828d052e194c147835d05ca0c1c187813f03d6210c42288490fb21f6c3ef88d711da1fc4403881f00fa03b40988441075216dc2708627088a13ec4538e9b1d7209ac00283b320e13ae635f86c521b13a6e835828520f523ce30e8612914f026c005800f001a229c47980651d363ae41c3838925013ae695984310cee19949468eb38d8a184a74dc2091d360e1c1c493069d370ecc8d048f380060ecc8b482092341229e0358063114e1b6600183b289f71b6436e852b092a179c27d88c91177248445d48a7a60a10c48d04445900a19541f186ad088a237c451c921114517861c483b2851f194c010801f02ae08744058293051e0a5c14680a30316002c004800d107609d49cd82e305e2049c45385e11d723934716836510de1f94413814b0b22165c458c49b11621b743f088f28bc3008400f821d10160a4c1478297051a04cc051818b0136002c00780091d72000403285e10806052c41387e510de0d943e58e9b100a10c47594eb984de1b1436491cc9d1b241446b48a7a7360bc41718021003e055c10e880b051a002c004800d114e41fc83d906b0d924e72453d39b024e0b8c3298021003e055c10e880b05260a3c14b828d0266028c0c5809b00160024006935b000201942f0814b104e1f944378365114e3a3475c939d850a09a22f0c4030042007c10e880b05260a3c05180a50316175c2f0836510da1fbc451821d03da211442587db0fc21fc4403889700fa03b41f383a908894e6e3298021003e055c10e880b05260a3c14b80a3014a062c005800903d6211442487db11ba1fc4403881f00fa03b409883a90b6e162c0a58825104e1fbc3f288a3117621bc22283650aba178c27d535b85c60bc413786bf0d8a1b249ad4faf908a07b2402c1ed10861f6446b86588ca7008400f8157043a202c149828f052e0a3409980a30316026c0058009001a07cc185883b04ea20140a5882710561f943f4886f10a60d940fe87cb0f9a1f3c716806b1f5e100c32988d90fba23c436c4faf8f9e1f2c04d806b00c6100c00088a704de0b8c9c888430fb2235c32948a78d7e1b147d7480582ae007c010821d10160a5c1478293100a03b4185800d0012062c05180a50bae17742f0858b0b2216542cb836510da21bc43987ef0fca1fa445d884f11ca229c0fe4e4d81a241d2453c6270c5a1ab427d86530936235c48288a8900b0c2c006800b0012062c05181f3043a04cc052809b100a201c40487d90fb61f7446b884511221fcc03e86270c5a07c409388a70296209c41587e50fd221bc429836503fa1f2c3e78653080601ac72648a78bae17842ca836507ce21dc22287ed114d20ee42f88610fca1f9c437882906ca17840a5480b836603ac41d88dd10154e662fb85ef01a215ea9cbc1ad0fae1f4c3e885f70bde0e041b786430d921dcc34c869b045602342308579272b0e349c9c0d1000d4e4610e81f08fc71f8c426538f87d24df40f8538d82ae04c403e881b2717241c3f853898a1e042a9c3c9071155224e47b8892a70b0e2c21183a4a70720dc4215381826a04ba9bfc8c7116122be46e88ae9f633ec425a8f64906f241441b4d238faa1f4c14286fe997f1f5c3e98d23197d4df6425937b918e225a9bcc40707cd4dde447887b920a21ea9bac7d50fa214343945373807a02dc04a537181a209ba691c7d70fa6193c3288d22997f33043258cbea6df0334003536d807a001a9b5c90711014da647b8846a6cf1ca4158851ca6cb193c3288dd49073241c41c536388f208f431c86aca6c306d40f0535f8c0217f49aec3ad07a9) (ReplayFast.packedGroup 6 0x150c9e3875320f62a9412b825d0e6a41f43dc872aa80f19242438c990d6e2a8ca02c64d154d500e9f6907f20da500617b86c9054e09a29ffc48d0d6d4f1e837861f151a4f1c37c8a99154e194483c93fd8c7e1a0a9fdc01d003e03849e1800d0012003c0058021023e04fc752907f20da4fe617b82a727731b24137411981c20462752c1571d4a4ee29fac1e70356187c83753eb850206aa752c00520fe41bc752906aa7734fa454593eb27ea38bc8358e2b20da0a049dc53f78c7e19fa9fad06f20d64fce30f81aaa7e3092418c819b27df38ec71c8384a7d709249f593ed84920c640cd820ca7d741fc7178e2b0d920e14189826ca7d303849e953dd860e4f72797cf2f1e620e129f3c191279e17f41c253e58336079a9f1c14b04f620a4430c8fd10c14f863608612a78701b40c693c302f14f2e02c8006a7874f0c09393caa7bf0c0415d82d905ba0b4c5f08be327bb0ca441dc83b04e94f6e18c824907094f661b580e127a6055c9e18a8b152a0cf419f93d7837e07929eac6190c3e10d29e9c19102314f2e1b6806d02f60d2c2f585c90ba64f3c571807316554f260c68178a78f150c24393c5872a0f7a9e1c36d00da05ec1a0834b0bd6174c9e793bf961a01cc56b53b597ca0b7454a5387905a0d947d7c7eb10e93a567488e9507093a6e2e485789933169c3d44be9958a4f4464c47df8262235c0f7428f8712001a0dbcbff27a22a3a08fc13f0266055c00f809b00160a3c08f8001000a0344031806503e61f7c0db86c50d922fa23efc4030016003c006916722ca108c8b583e71122225c3ed87e1100e212c07581ed084f0a340f5c219037d06de20181f302ae038400f80210016003c00e8205041207fc0f583e71122225444b87db0fbe1f84403881f109603ac098828d05c609a4142827d033607b410c81b722f246247488e95085e04641c287a90c862a2c1a7877483d707cc0ab800b001e003474d81eb05c64e1c213828d01d6201c3ed8fae884f07fc104820504d20a1413e819b084d4e1e8cc84232365109e9da918d1d3a45e474c84270c8e0e143d49387036d4ed621181bd22f94e1e1a68774823f0a3c0ab801f0016047c36286c90d962fa68e691bb09ea03b424e8967a70e201a0f5c13103d6235e40f88dd1091047e08f828f0266055c00f88d700e6259c14680eb100e1f6c44883e892cf09bc17184fa91af007c04d8967051a03ac40387db108a224446b81f303d9259e04d826f05c604c440f87df109222544b388d791ae01aa4b3c2e3278d047e09f800d023e259c01f927317d208649da81bea777188c9524be9801a047c4b3803f027e49cc147815717d24ed61578f1da54a30ce31192a097d309bc1718131103e1f7c42481f092cf047c007800d27624e9c941411f851e04fc099815700da002c007811f007e259c9e98be892cf002c007821918664f5410281ff12ce4ed25f4c0e1003e002c007801d17d206ac9e493c504dd2fa6005800d040a07fc9e193cb12cf0b8c78e826c823f0384011801f0042026c005800f003a018c032820503fe047c9d8828d01d6201c3ed881b02620b8c13682cf1d3a45e474c8be8851f04fc099809b0016003c0068127051e0864039896700020014031806503e6100c9de8e9b0d92098c0df91889d373a6c8b5842322cd3a6e10c8e9b231a46648bc86470c2606740dd4e9b8846187c86c91b292cf002c9dd855d1d364eec1478127027e04cc0ab896700e6086400f809b001600349df81bf22c9259e0ab8133024e0a3c03993bb003e026c4b393bf851a03ac40387db108a22449df806b08060f924b3c06d02ae04cc09f854f024e0a3c03993bb0aba4f5c00180e1003e008404d800b003a259c035840304320f9444887db100e03b427084ad037e45fa9ebc09b00c601940f98403277b0f949bed37d03dd259e137826b276e066c4b393bca777002c9dd86c927ae00fc8d953d78c22001a9ddc28f0432049c09f813302ae0384011809b00da002c007800d2776000c01f93b500d64f5493992a71e3e3c6c9418643037e184c14e82a7055e186c1cb874d02f24a9495192a10e6a30ea9eacc3327924f4e30f918ca79306ac0d382cf050245f47538ea3054e4ee2619c26f04d60c4413e917d23663a9c7518c33036d4ed600f800b001a07cc9da93c2a783185c30953bf83e607ba9ddc28f024e04fc0998157003e026c007800d00c601940f993bb276a0864137831327824a0c9378429277d4f0610c8423086249cc9dfd3c1041d4eee099809b00c607cc032812702ae0384011801f004201b4005800f003a047c9dac28d01d6201c3ed884503dd3c76167917d1d4e3a8c5f4c2a70709047e137826b27764edc0cd827d08462f9c5458e99023d0a3e2c581270266026c005800f001a2fa4000800501a2018c03281f3051e15749ad918f23763a9630f939e8fe31b24309428f8a9e055c00f80a50316002c78e842323523a942aa81eb108a1f6c3f8880700fa03b422084e1051e0ecc8cd4f1d8016003c8c6919903d6191c42284010fb611043f8807c97d3002c78e855d17d23a6e36486cb23752fa60938157003e4f2478e855d277e000c093854f027e04cc0ab80e1003e026c036800d04de09ac9db8be900d6100c9e981f1276a211422084430fb6201c07684e1095a3a6a9e9c26b0016003c14293d3231e)) (q (ReplayFast.packedGroup 6 0x3ac04d800b0012003400e943f1d0a453c7448281070a07448a8862722b550de24094370c092b56549806f15a950c614083849a3b455c1c385eb0a7a0f2468e9155286245629dfd42d277e07a40db807115b951060cd8ee927b550fe742914f1d1241a49fd8249287b08141c2543381c200749e94d1d894e12a4363857c986b066c0314bff986a01cc0388bfe986b30d40378d1ca84f018c84393f3211150361c383a282f70384036942702f52c663d8881ba81a0d920bdc81b031a038400f802100da50cc1a58b19155a01cc0bd8ab8963350cc1a58347161700741b593d682f7174c0bd486795022c7c5858af90f920c040a18825104e1fbc3f2886710de0d941608b1b05e61d543ae875916322c74377859d0f4950ee596807315c950aea158b1ea87306340bd5437879211a2a1ac4690c8a1a6aa19c0e100da4f22a18c4f308862ca2371c7530ea21b8c398542f8d821ca2a16cac900e62b325a3c7c90f9a2d1a57ac7ed11a92bbe57a8af107c62bbaa15c7c928532be4576827516150ece1d983dc90370384036801d1036509e1b493c8a84b06f4115541b8fce23ea9c3c145113f179c41389151195206e0c680e1279e17ac0bd44c18b0a130208fd387028503ae0708023003e008405180a5031601b4005800f001a055c08f80eb06d20dc41bd93c9113e29dc54582d705a20b7c5488a93154a1f3413a812b10361f6c40380ed029e4fa62c1859f0b4a2a8454e84c18b5e130213ac32904e9227e1bd80e1003a0b741aecbe7052b152c08d41798f9a09ec42f87e510de23e41b282950e7d03ae08f81570046007c01080a3014a003c004800d003a4fa40bc8a7715162a5c0c780eb06ce0dac1b7835d029e16942d485ab153a2a6455381e703362a34186858d28362a8c24686b70c92227a468c18f0b521316030815086bb03ac1b38157003e0074004800f0016062c05280a3023e4fa40bc8a77031e2a440a785830b3e16942d485ab15422a7454c8aa706ba1f2c36a88d10eb61e4448b89190fce1fa445b889d098a157420944c18a5212542f384c12847232ca10c915116923461938a9502560cf41a1881b15262aa43ed82bd0f92201c1b280ed10ea14a42dc87158fd623442f344fb867e508454a435d8b1a03ac1938179003a0024007818b014a007c0118157023e4fa4070835d05fa2a54095833d06860cfc40d8a93155206dc3ed8073100e03b429485b90e2a179c46488cb0fde1f9448f889b0f62104c2b084faa8430c9c1a2834d15262aa4a0fc7c904e903ae0ab801f003a0034004800f014a028c010811f27d205e453b818f151603ac18d814f0b5216aca0a8a99154e2a34a0ec30d2821506e2c6864f113d505e2f5846890a31f4c3ea87d7154e2a94551858f061a1b3c298864d098e07f445b88fd10a1505612493e481d700740068009001e002c0c580a50146008400f802302ae047c9f48179152e2a2c53b8a9101d6505417d8373063e0c8c5468aa72822504c54c85a9282e2a7436a81e7283306ac30f861d2329505e1ca916709be18740d55415831e053c1c285a90b56092454c8aa7151a0c24a0854138a4e14f42a48543153e2a9454e82c70da6163c09f54118b26194444fc1fd082e2154469889ea81f0d94453940d90da502e490891e81d7002c00687c70fa21f4c3ea8aa9154e2a9418486d1058e09ec42f87e510de0d941978335025603aca04c81b280f241c40353eb8f8e1f443e987d515522a9c552833927bf0c241638e2d8da238b20bcc01d003e047c9f480e100da06340bc817b06960d9c2f485d3029e2a0a9eec70f0e2a2cda3dcd2b10aba4a9a13ac2fd057a0d943dc8274a7b3245442f53c795aa01cc57e53c395a601cc5784a8394f601cc5414e2d84f60d943dcc85f122a21ba09fc7cd098e22d43f288cb11f2179c27b873e823f055c070801f0042028c0c5806d00160024006811f0eaa04fc15d836906e24f243dc8a8b05ae0b445488a9327ba0be49da47b986e20da416e93df05f22f9209fc11f0eaa04fc0ab80e10046007c01080a30316002c0078009001a00749e193e9127a2a2c54b93d91c5e41bc8358e2d1c5641b430f81d10f720e149f58a9103362a3418593c706160e5454c8595029620ac3f4885303fa19243288aa70df21e8a9f5c327060e4fac54e85910296209c3f2886f06ca0af41638a93154a0acc2a48750a7d70c1c1938543072a2a642ca814b104e1f944378365057a0b1c5498aa505661d423dcd3eb06261ee2a02c49b280704c49fac8ad103b23dc40e53d9803a007c07081570042047c9f493f505e24f629fac01d003e4f0c099940327ea0c443dc5403803e008c54b802115161d5404d800b001e003400e940322ce50141b981e6a80b3a2c7478385049209440358a8d154610bc21891710f4e5012a01d3fb040a4fd29fdc06b00c606ac243803f0c3e4f542f983dea7eb1d5417c87b985e22a5208fc13f02ae038400f802100da002c004800d023e1ee41b493c927ea2a2c83681d320d54fd61bc837105b20b7416993f5034606f484753f5841a06a4752c61904251ee608f813f02ae0384011801f0042028c0c5800b001e0024006801d27863a941b3836b06de4fec00293d315162a5ca018a8d27ea0c2c83f906f20d6187c3dc93c7953a0e942c8814b10561fa442981fd050a501a3dcd07706de) (q (ReplayFast.packedGroup 6 0x169457184c115bd051616387cd0b8a17445718ae90e1a1f7456b8a790492051456447f38fde247c45347dd858e1f3458c44fb890201bc0b28163031e062c03687d50ea6050c3a883df0d9a2b84384861b01d22c2c56a8ae30e3e2ba43e484c115be1bb463c8ae6836f0074006800f00160294051801f004605ec08f811903162a440db8219048613ec64b8a930fba2a942a481e28fbb047c0c7817b003e028c0c5800b001a1f34163827518fe2a5403e83150fe60e143ee87d310122a9c07683090da214ac0bc4c97848606d40f24c7f858e1f340c78275152a0c541c287d10fa62aa455383350e1e0c2441dc81b0f69078e0c787d50ea60e140f3861d063e06aa0dbca91031e03840c5806d110206dc0f185f328262a9c191814e83c72a449f58481031e050c54f81e318fe2a943e6883a98ff12043a983df0ea21b3430d87090e3e2c2c5548aa10f9216cc19c84c1153a1bb45538c79861216243ab8bef8f621e4448f89211221078e0a18a9f15222a4c0f18aa50f9a09d454a93e917c30c545efc18f029d078e3a986cd27ae06fc124941903c52dbe2c688d1153120ee41d93e90c0920ee16387cd0b5a17142e88aa115521c3419c883b14f22a5458cc2fd0eba2c6253cc18f062a0cf41c2483b86720b1c3e68249151a0516182940e8287120468e4119831e046208fc14306f20da415d817b01d6007c01080a3031601b40058009028a20ec5458a7900de058c0388aad15722dac08f8307155e0b3ca124b6b8f921a5c563483b857601b416c82d305c220ec1bc8369284929ee364826a9077062c53d806f02c631e45b5883b18fd29ee5a58be117de2f8c5ef83070f9a0cc408f4145828605ec075801f0146002c004800d028920ee18387cd023d0a4e0398071151d051616e82d105ae0de41b482bb031601b48a781d322a208ac10e8ad514f62b4c14983071075050e0bd80eb01c2008c00f8021014a062c0058009003a050c0a28ab517ce2dbc9e781650a4e151c2a68c93192e16443e69386828b050c0bd80eb01c2007c010818b00da002c0078009001a00749e88a8b14f201bc0b1816500e22ab40a28ab89d0f0cfc1c24ab38d76184a0a2c0e11d0a453c74491531d0e187c0d481a71616090418c8abf070a162c1a6833f068a05145638ab3156220943ae80e90fde2af448f853d0b960eb429187090f614ec612082129a3b0eb41ee4c99872a0f5a61ac5c50c092c562a184d8910322043f04b0b870e12042e28867286e18141f5854307492b762e1860495971f5c9ff4a838bde17c41c24897872a168421b46b78fae1ada440c07300e206da433c5990b360e92403c6c121b1129e7478e8b07090ece3ea85490ea5050ea19817b01d6008c00f80a30316026c005800f001200341d9800102862a5c0378ad9100e090c0009427094e211e1a6833f068a50aa0a1c3b3000203ac04d800b001200340a18807a29e30d483447e1953601bc56e414395960dbc1b683b3000250cc0bd80eb003e028c04d806d0016003c004800d003a509c0f9915320d23a1c0328403090e108c21791570fc2050ca1b84630bd60f723f0c01f0146062c005800d043207b442587e1112e0f9403884fb1521050e193818b15064f0c58a830702861524413943b0fca0b1c3edc86f06c9129e742914f1d1250f483443b3a86605ec0758023003e028c0c5800b00120034565832706ce0dbc1d98a9700de2b641a6833f068a219ca1543b395960dbc1b680eb0046026c036800b001e002400683b3229e454c834819b070e018c035803f080610bc1ca9157100e1104a1b83e50b8a172c44884a70fb64564440884708c64552423c4f30755201e075800b001e454c004906901360ecc006914f033601ac2188063007e0e54217801d15960dbc1b3943302f6008c00f80a31a3a201c19f834522ba455c13782850d921b2c8af8c9922c645642bf87810ab62cf2403c19b1d0e0dbc19380e103162a0ca1693bf06160cf40a193c7104e1f94142886f0ea60d94160943a87670074565943301d6026c005800f001200348a7915320d2187c1c393fb0766201c1b5801d108e2bbe11281e4908f0074036800b01d6003c8a9854309020dac9d8800920d200fc1b7801f1616211c2f484cd09a611a48ac915f0ea60eb48ad81e50566458427a8735166d211e2a1848106de0db4036943708c60f721d9c01d013603ac005800d229e002483493fb001e454c1c3861f0766201e1d2805927610ece00680090016028c00f9433159603ac04d9069229e00749fd81f31d0e003c8a98543072a019401f9157162a086419f81ed108a211c3ed87dd100e22b4a1f83b3078e456c3129154876703ac0058e8706de0db400f80a30316003430283b309c2170c07680ef15de01c413a8b0c8767002c075800f22a60e1c00e83b2a87f0d14257800b01d6003c8a9817b003e028c0c5800d0b321334577915909f601c424c8b1f81d22bf258ac36f06d60c9c0c58a8327860c1c0a188270fca21bc1b282bd058e4f1ca1d875105660792565d43302f603ac011801f0146062c036800b001e0024006943f152e2a04037816302ca01c456c8b150486510c58f8acb03363baca204b1f84860c2c0a18825104e1fbc3f2891f10de08ac0da869715f22c7c3e488a705220d92a21ce85229e3a248a990690c3e0e1410281aaa87f) (ReplayFast.packedGroup 6 0x2ae45b5848102f22aec40485270bd617cc29e8549157a2b0c07484c115622afc1678aaf0da604fc2c68ab707d650dc21b8061034648720bcc48106fa063c2d285430c0a172c55e80e915620de41b4829d0455050e0a282bb031601b416b82d105be09d41ae807102862be45768b1b05262c5c29886d302f20c2458e85ab06e22f7a0a1c2df05a20b5c1be82bb052613ec14a81430dc62c045798b370a621b4c0bc830506122b3c59c82df166e0b44580894b06f20dc41b4822b03a61a5c106820f0e5e2cec03086750e1e0e94946429585be0b4416b837906e20da415d894715e22bf45968b270a621b4c0bc830506122b3414a8b2e89f7063c27080e90dc62bf45758b050a621b4c09f84810f9a160c2c7858d11022c1c57d85c507d650dc21b84350d2e0184339872f161206ac386922a86bb01b416f82d105ae0de41b883690576062c49e8a9115262a941498a9d0a621b4c0bc830506122a3455382958456074c106820f00c219d41d2921c85270dc43ee427585a205141498ad50fc209d403780e915b22b840a1c53d028509d60a282930fc20b4456a82df05ae0df41b882bb03162a5c5488aa50f9a09d49da8295153a14c43698179060a2a341ae853d153e2dbc09f435d8902050c0f18a9f09822a8214ac5a517c105160c780e105ba0b4c0a28295190603a464a854102350a560c780e10529051616e818f01c20d7208cc11f02f603ac0708023003e008405180a5031601b4005800f0012003400e814502322a2c55a806f02c605940388aad157213ec42387c70fa61f545f48ac310a22a6455d48518fae2b047178e8f1d3a187c1ca81a7156e08243258eb4908f2dac5648ad3101113ee0708aaf09f61f1c3e987d517d24f7c56144fb955e2ad4240893f031e03845b584fb1576202429385eb0be614f42a48abd158603a426082c70da62ac455f813f068a163c2c68ac5156e0c8c1f58385286e10d434a82210ce6184c36282b890132aec24081e302862afc2608abc89f72ad42a18ab50902063c07085a50c0a172c55e80e915620d1427d83850482068c8a744fb956a0bec18f832303462aac5f49411156e0e5490e4145823e05ec0758023003e028c0c5806d0016003c006801d0232051454b806f02c62b6427d8243128a2b240f3819f0746454a27dc243031e2bb442384fb070a1f1c3e987d5163a4f7c58d44fb908e090c18a8323163a1f2ca1481b7836a08aa0a2c01d001a0024007800b014a028c00f802302f6047c08c80eb01c205140db8ad300e205940b1818b1012214427d4a998a622a62428c5f710a11b8e57f80e9166513ee121831b031e0e141a6833f068a1b8c5a384fb02862cc45868afd165a1c3c5648b270a622fbc595859f0b8618142438ae9164113ee18d818f04860e141a6833f068a1b8c5a384fb0902078c564888116022cdc59d8b0f16662cd429893dd17dd22060748aff09822c0a371c7530de61b8c3a886cd0dde050c3848b2f16622c3459387cb163120260b2806f01c2062c440814315c22b2456f852910121f1c3e987d515ce2b9454cc6cf0b1e247e2f39423098d202624081e315c613043e587cd15ce2b943778752836f062c4048ad3127a325c549891f1536050c0db8a9e923f325c549824315321f1c3e887d30faa2aa45538aa50b7a0cd4160870f114e247c3f7886d06ca0c349f28a8c9533325c54982430636063c1c28327069a0cfc5548a950b7a2bdc58f8aa50e1e2b2454e853115322fbc550859f15b92fbe3e485850eba2b5e2f38ad70f612c7e3e487530de61d4436686ef153a1c245538b1986061d642c78bee95ef0c6c0c78243070a0d3455487c9153e2b2454e84c115422bbe2cf8850953316f43e4848715322ba62c68adb8bce229c56bd40b119120260c5888110122b4e2f9885186362f7a404c48102862a7c4048aa50f9a2b2454e84c11542078c428941515192b2618d87dd831e1f72404c4810faa1d4c37981e30dde2a745508aa70f9613020dbc1b7154a1c4440487d10e5e3c3a404c93d02862a7c0db8aa50f9a120418d818f03c62a842608a9d0fbb16940a741e3831e2b5a0dbc481031e1f543a986e30de61bc41ef85d1074a16a43024145803a0034007800b014a028c00f802302f6047c08c80eb031606dc0b1816500e205140f185270bfa14f42a485431012325c121818f0fba2c0459b8b33057a1f34369827502f22c3c17d8e868fbb090c0c780e9160a2b24577838489f72ca464b8b1e83c7090c56981e3090213ec0a18c97031e1f745808b370f9a09d45878315067e0e143e8872f16761c3c78747dd81d22c1456487dd0fa22c24397870d1e1d1f760c78385069a0cfc5848af70e1a1f745818ad78b3e30d2564c2c70f9a0bec1918365160e21bc36887e510be09ea0f1c243031e325c57e82bd15ae078c59687cd04ea2c3418a83850fa62b245974ad7869a0cfc598941f16192b4e578814310132bcc0748c9715d513ee12187d50ea6078c0a187510d720d341a28730828b01bc0c780e1031601b44408ad30902051429385eb0be617f429e85490a862b845728adf0f9a0b1c36984c1027e2b8c2c7858d15ce2b6c1f59437086e10d40308673035648720a2c48100de05940b1818b09f62b943e682c702862b840748ad5101205143e98ae715930c247164145831e051430248098b3e)))) (q (q (ReplayFast.packedGroup 6 0x6243fe8b9d00b6290c11f80b4955b01143e887d71aa21f546a980831a8a18d429a87d31aaa1f1c54d8aad0c96290c02f8d468fbb17f41c1837d0fb9251e3e887d71aa21f4c6aa84c50faa354c0418d450c6a3e6c3258d470c9a334c3668535136617f41c1837d1582011402f806100b2290c5ce894715592b063e887d71aa21f546a980831a8a18d475885f707060ddc7278153173a2ae609a8f0289f71f443eb8d510faa354c0418d450c6a1f4c6aa89b31a961b3c55c84fa957f334c55dc64d1f352ae61d1861b1f3913ee3e88d4b0bee180426287d10fa635543eb8d510106351427d8d47087e011421a803f0faa354c31a89b30bfa0e0c1be8f9b0c9a334c02f806114862e7455c8947859a2c243eec007019a047227dc64b07223d721aec19b0515020e55f838f098a1f443eb8d510fa635541ae8d470c9637c423a8593128e00743ea8d530f8e0e041be8f9b0c6e321c0f281bf09f6011420b8abb11361f9446588e10bce020c521823f0d55020e3e8860107060e04064808701061f7227dc7d106ba351c4a3801d0c020e0c1c080cb09f6290a55fc947003a17f430083de86bb1f443eb8d5106ba321c4a3801d0fa635542fe838306fa2afc3268cd31526290c0128ac2957f1f443ea8d530fae35441ae8c870c6e2afa1aec947003a13143e886010bfa17dc1c1837d06ee0d741ef83951a963ad40908b0901ae2b02564c39509bd2b1601f800686bb251c00e86010bfa0d741ef4abb928e00743e887d51aa617f41c1837d0a722b0a556c7d30fa2355418785970fae354423e823f03161f546a987c707062ab255cc7d30fa2355418785970fae354423e823f03161f546a987c707061b3c2988aad8e8623e447d87e50fce209c3fe88cd029202c42f3815f00da008c60e435d8fa61f446aa83951a96163c3ea8d530a621b3c1cb87d71aa2251c00e864d19a62a4c521847d031613143e3838307020df41bb81e703ca066c0df8d290e0e0c2411382131cf60d740308b9d01be3c2c01180eb02be30724a3c4c50fa21f546a987d71aa21f4c6aa86010bfa0e041be8aad0c6e321c4a38e1d07be079c326864b0c3e334c6a3819b072a34a438386d11c41251e3e887d71aa21f546a98aad0c6e321c3e98d550f8e2ae401980311612290c0c4847d128e351c32584fb008a02d440087eb11d21aaa27dc7d10fae35443e98d550c9613142fb838306ee394c02584fa928f1f443eb8d510faa354c5568637190e00c4521803316122aec55c84c50c0217dc1c18377158a10fc1ca83971592251c669804909f5251e3e887d71aa21f546a98637190e13143e9838106ee085c4a3819b0e0d2b263e987d11aaa1f546a98d4b0d9e13143eb8d5107020ddc7298e570c9a1c1c669819b042d2b163e887d71aa211f43ea8d530a7206242fb838306ee011405a87fd0ffe1f9c3f4881310e6233c0898ab51583053c5ce4ab581c21f4c3e88d550f8e17bc1c1836f0b2e0c3c2f3836502ce05f460e4aad898a1f443ea8d530fae35443e98d55136618042fe85f7157e19343258cd31a8e2b145608ab5086a10fc01f804500be01845218b9d031608fc2cb830f10a21fec3f288270292052c55684d70a5635342508006958b1f443ea8d530bfa0e0c1be82cd15762b0e0908b089583386c3e887d51aa6352c29887d31aaa1b3c3e3874311fe1fa441f88fb0fce1ff43eb8d51157e192c6a3864d19a6131430085f707020ddc55c8851087e085c1cb81951f3a073c383819b190d2146022805f1486062c4284abf898a3e6a55dc2cb059a321c0198b08957308f411f8c870062290a55bc5fd07060df40904ab5898a1f443eb8d510fa635541ca8aaf9a8e192c7cd4aad898a1f443ea8d530fae35443e98d550f8e18042fe85f707060ddc26f814f0d9a2e743a18a9b026a23ec326864b0fce334c6a387fd087e017c521823f10a311f405a44c58fa21f546a987d31aaa17f42fb8851098a185c30a8f9d0d9e137c6a54a918eaa0be2262c63d0fa21f546a987d70fa617f42fb867b1522131429885351a9635141ca84d6955715847bf4aa5847e11f43574a9d86121e52262ca910fae1f4c31e867b0cfa1f442fb838306ee2a7455284c517392a9642886490fa21f546a987d71aa21f4c6aa87c70bfa0e0c1be8597061e1e5454d891306be0b2c16687e5190e2c2447081210d5e00cc23c8d44953b1f443ea8d530fa635542fe85f70d9a1b3c26c8d4a95370c3c2cb87430f2a2a6647c8a97922a244a549c60107060e0402f80ca90ff231c43f4a918c7a1f444d986cb0c252a3647e8916928f1f4c3e88d550faa354c6a586cf0dc522063f6881890a31f443ea8d530fae18bc6a848479d7e1cd47584809824e1f863ad8f128fbb35242df8c1c8e1f394c0fb8f288dc7395c3e88583173a3c2c09a8eba8b0717dc1c1837702a113ee0a88b9c8983190c3bc435d9cf61f44300838307023884064809d14850aee3049370852b187435f8d2285271f5c3e9863d0cf509d69b488ac82f7188c7cd41798a1e17820a2c55b0935050e3e885d10c0904fe1a0817e823f047c18182ff1701047e5bd830d175d04662438c9881d7227c0a540a58bde1f44a1a402386de17bc0bf40218046007c01080a3014a062c036800b001e003400e80eb02f6047c0c7811905760df40a2814315162ad40378071155a) (q (ReplayFast.packedGroup 6 0x2a6a566c7d70faa1f446f08b431966365431d802b1c352afe32586511a152aee07187111dc5290e368830904f21d0c42f891511f11a163f6880289f7009470d44e982ae39e2186c4e91486238c2748a430fa21f546d787d31b621f5c6d585f707060e041be837719de19347cd86350c6e360c65181e7003a00c452f84fb178205443eb87d11b56297c23e8a430fa636c4677864d1be20c3411c84e90f8e01140338abf016a00fc3fd86850fca244c3c744e994861f443ea8daf0fa636c43eb8dab09d2328c31b8acd157633ba566c295159a06843ea87d11b5e1f5c6d584e9194618dc52189cd0fa636c45698f9b0f024e7c7d24ad38faa1f446d787d71b5613a45694acd8faa1f446d787d71b5613a465186370fa636c469b81a90da218747ce44e995b201140ca87d1139a1f546d787d31b621f5c6d587c7159a360c23c863509d233bc0cd819d1a6e0e843688f9d109f1f543e985fd0bee1bfc38086bd09ad13a611c864d061a07f435784e9109d2b3656c8045032a1f443e98db10fae36ac56e801d0062297c0c5823f08fa02d43fd87e5109e2b3469b819b19de193418681fc959b1f4456e8033164a00c452f87d51b5e1f4c6d886d115992b7656c87d10faa36bc3e98db10bee0e0c1bb8add0da234dc0cd814f15c318041c1838100d601a401e80c895bb2b6402281950faa1f446d787d31b6218042fe838307020df45708a5f019200f45718bc100d2165c187819b1a6e0b1c57280d515b92b960c393e295c70e0c2fb8377029d2b8656c85f707060ddc04d8ae10336053c0354ae18fa217f41c1837d1a6e2b74566c7d10bee0e0c1bb8ae101aa2b32570c7d50fa236bc29c82c70fa636c418487d71b5611f411f818b15b201140ca87c70bde0e0c1b7827b10be1f943fd881110de02c4088836500da03840b1818118912b66521838106ee084c3e887d51b5e1f5c6d58ad90c6a360c31b8ca315be297c52187d31b6217dc1c1837719de1934729804902a62f0256fc60107060e0401880ca95bb04845924ad986ee290c1c087d10fae36ac3e98db11f3619341098cee95ab14ac3a14ad399462b3e31b8f9c9487290c560c9470c320a4a4a3c7d30fae251c3404a438fa61f5c34086490fa21f546d78db11b561f1c2fb838306ee01141048a43003a2afc5608d3706122b0c7ce8df30c6a18dc6c18ca30062297c11f847d016a1fec3f289130f2a165c566c14f17812b0e3eb87d50fa6185437f860d0cf52b06560861505252b063e987d70d0208241be837705152afe3ea87d11b5e1f4c6d8837d06ee1b34368828b1a6d2ad641389151021290e3ea87d11b5e1f4c6d88ab50da2290c69b4ab58fa61f5c34082090faa1f446d78dab07020df40f38ca30c6e3e7430a867b0c7e19043428fa4955f1fa44724a438fa61f5c340820906fa0ddc4d9c6cd05151a163aa87d10fa636c42fb85ef06ee0dbc17c857d1ac61d6c6d346818d0a181c340494787020ddc10648e387020ddc10744fb826607cc326804900d6394a042c0e10106038c04282bf0fae1f543e987d10f8e17dc1c1837709f61b342628c6b18ca31a431a8a9b0e862d9c47d81530fce238c3578239047e2fec02d8a1c9113385470883b91c351c1e3a183c511fe239c44447018e0e18243804851841219f227dc0e10106038c04280e709f613143eb87d50fa61f446358c6518d2315431a86cf1f39131607084c48dc71b1439540858fae1f442f7838306de11e423d846d18ca29c46dc8085030113ee2fe85f709be0e1c26c87d70fa218042f7838307020dbc27d86e30302316463284a1047208fc5fd8a1d018e014c00346e38bfa17dc26f838709b21f5c3e884c518b231942508235047e302450e807f000d13ee1c784c50fae1f543e887c718ca31a431a83c50d5e221c47e88e2898b17bc1c1836f02f9020e3eb87d50fa61f443e385fd0bee35546a88d530106351423c85350c6a13ec4a3885119a608e432686af11c61f9c44384c513660f12262c4c5008a1f443718b090106351430083830702007401380cb148513163e887d71aa2020c6a284790faa354c31a87d31aaa2144669864d0f8e08e435788e10fca213c4a384c51f4e1b44694830d06fa0ddc0fe8a93832a0a2a428c7d10fae35443ea8d530106351431a84c50fa635544288aae93670e3c26f48518fa21f546a986e316120b340c480831a8a14d43eb8d5108f226cc549806100be2e74521823f10a21ff43ff87e70fd2204c43988cf156a044a549c9b30fa21f546a987d31aaa2a4c3688d290dc62c2416687d71aa2020c6a286350a6a11e426286010bee0e041bb843f042e0e3c0ca819b078a321c446823d039e2ab63f6884095271f443ea8d530dc62c2416689470fae35440418d450c6a14d423c84c50fa635543e386010bee3e9c3a1864b11fe351c3f4888913660f14556838f087d26ce3e886e31612020c6a2801d004e2a4c52146e38fa21f5c6a887d31aaa251c2628ac11f4e192c6a38abf09f626cc2fe85f707060df426c811d019e001c02c86e295832afc4a384fb010613143e887d51aa61f4c6aa89b30bfa17dc1c0837d06ee1b4469484df0516187c3ee83a100b2084a55fc7d10fae35443ea8d530106351431a84c50fa62afc6aa4aad808a1f443eb8d510faa354c0418d450c6a14d423c87c7059a1d0c47d87e7155a) (ReplayFast.packedGroup 6 0xe0409a816b1b9a03e407d8c6501060ccc0b4836500da027c431416b919620c43e987d10fae378c2cb818705321f546f087c70c020e0c1c08711010603dc63285bb0bce05ac03680a110c7031c53840f38fa21f543eb80f31bc10f063e887d50fae378416387d31bc61b443e388f90e7e1d0c40887ef168609c42fe838306fa218c08e8ebb078203ce07a80f31b9a1c4404143c18fa61f54380838306fa17f4090801d0e12232c44287d10fae378c2cb818713ca37843e385ef000e2b9c1c7861b099e3ab459683951b2a2bc40168a7108f6179c1e084ed074e146c6e64b2d8fa21f5c4f2830d0742012c0178a7095cf0a644278b270c3a185418688e3157e3ad2431c2991c5d1fbe16381870a72035408842998fa61f443eb8de30faa378402287ef1686062429c82cd053234f44318ae316dd2aee0c4859701aa2b62431c7d70fa21fbc5a18c0918ca03946e680e1053234f443189e50bfa17dc2f7838306ee1b8c28f80d1000e00f45f480d51d12055c73042998fa21f5c6048c6510c61f546f087ef16860b3429c80450fa6378c4f285fd0bee17bc1c183770dc62aec14a86bf15ce001c01e8c35029e2f642cb830f120e035c6e2829901c203940718dcd0106147c24f82551bae1ddc6bc87e1824a1f8214cc7d10fae0ddc2fb838313ca1fbc5a188630dc62aec5738007029e2f6401f86cd18123194022829901060ab412a8ec7024635e2573c0cd01a2095c5ce8ae701052aee3e887d7181231943f78b4313ca2aec5968007019a095c5c08ede965b1f443eb8c0918ca17dc1c18377007a00fc73d814f1e16055c5ec8b2f1dbd2aee43186e30fa21f5c6048c650fde2d0c3e98de313ca1f546f085fd0bee0e0c1bb86cf1b8a1364068800726da00fc0a78bd9165a312409181251af2375c12a849f01062aec6e64c499e061cd47874847908e3aea371c7d50fa20abc3714c358fae1f44300838307020df400e81e7019232cc0128a708397072c40a883f91ce20fa483c189120d2b9e3e887d50fae37842fe85ef1dc6147c5734c1d8faa1f4c26786bd0df921c61b2811310e2204e47e881298132cd43e887d713ca2fbe00385ef07060dbc066817c96df2f642cb80d515b22ad40884b3b90e20d9259ac383007a008a431c7d70fa22794431936f0fae1f4c3e8838307020dbc01e8b6f0456008c6928c6500de29c402a8053061a1a0455f8b371e85218e3e887d70fde2d0c59a8b3b16de279400387d31bc61f546f085f707060ddc5ce8d3d0da2218c75d80d517d3053c5ec48638fde2cd43e887d716862cec5b789e5000e2e743ea87d30bfa17dc38088630dfe186c06884d690c71f5c3e885fd0bde0df41b786b90d7a0ae428f8862973b1f5c3e885ef07060dbc12b808302fa038c6324b8181c6020a5b7c7d30fa21f5c6f185f70bde0ddc1b7803d007e39b49cb82f90afa39fc5b5cd79168f1d6c6eb4b3b966a1f443eb85ef07060dbc036818118ca055c59b8eee966b2cd47658b371cc61f443eb89e507020df423383af0d3218f43228b3907963b640f28e07038e32ca59cced51dba18042fb8ecf086a101c1864b378fae1f441c0836f00da08741158d24966b3b2c3168ed2814b1f5c3e88601014a1a7a599c189022a02d4598c81311fa1ff2431cdcd01ce020a3f7cb2b019a2cac07080450fae1f444f285f70bde0e0c1c0836f000e00f401f8ae300462f646328b2d0532020c07d8dcd0b761fbc09281231bae35e42be8771055a08ac34d47ef8fa61f443eb8de3061e165c0c387c706ee0dbc0a48825105a1fbc3f5882f123605b43c8832d0eaa0be46bc42998fa61f443eb8de3061e165c0c387c70bee17bc19982990292209441687ef0fd620bc48d816d0f2216d43aa857d1bad0a6619987d10faa1f5c6f082c10fa6378c18785970f8e17dc2f781251bae15f43aa93970f220a64488892110c52cbe3e987d10fae378c18785970706008c63280e10faa37843e385f70bde3c2c73d812502ba375c2be8755272e1e447a28911055a1fbc041886305820a62596c7d10fae0e0c0118c650fa6378c4f287d51bc217f42fb85ef0d9a1b3c3688dc51a7a13643658b2d021612b415682550afa35e49cb81231ddd2cb63e887d70706008c63286010bde127c2878dd708d204946dc8e671df6110c77b4b2b87060df42fe811c913f227c0a44b278fae1f4430085f707060e041bb843707e201041f68dd7018e05440118db914e22f646328071024a399a592c8d3102d2c861dc8f6509e23d5258fc63d0cf92c76020800695db18e45764b1b8fae1f44113869a96331f5c3e8863d0d312bde201829295b30c3c0a54a9d8da22a72444cad911123d341de8f5895e31f5c3e88af10c6a2bda578c7d70fa22bc46ca4b0f87020df49f244fb8c6e13ea586cb0511912c262f38b07902623f446647e98fd21ffa582c921105d2a3654688b6960718f434d4b018e86188c39f4907822a2ad40a548f5920e23d257fc1d515e505ee0bd8fa895fb187437f4ad991120efc56c4add9ee63e442788fa8957f1f5c3e987d1157e2b746f14afb819629c257cc8e31a212bde31d8cb295e718740d44af18c6e326a576c0291c352bae3e987d10faa37943eb8de30c0217f41ef8d990c6a009c70d4ae98a3a1ca2573c7111b992b763278d10957f1f5c3e88abe95b30eec7b84ad3859a))) (q (ReplayFast.packedGroup 6 0x1b3c29887911226245c48d87e50fce1fac40888cb116e20b42f384c715b2103c18683eb1b7211c42368a711b2a032c56f802f003a32cc5a182cb0229008e3e987d10fae378c2cb80230fca0df404f87c70faa378448980f30c922a7469e8377061e26cc3ca40f3813e0a643eb87d107020df41bb836f042e342c079816903f24fba0b4c0f30fa21f5c14c83770702027c10b816881e71f443eb829906ee0e0404f82170e1e342a04fc09f0c3203cc14942779af215f45a340f38fae1f443e98de30faa378418780230fca244c2cb87c7013e19243ca86cf1b8a1b3407985fd0bee2b2204fc0f3013e008c3f288b50fa61f443eb8de30b2e0a643ea8de10c0217dc1c0837704ee10fc1c783950c3e37143678531098e035c5a180330426069a13bc30d05320e041bb852b04ee394a295c2990fae1f441c0837700a2084c685427784262afa079c0230fca244c45a87d30fa21f5c6f1830f0b2e0a644f287d51bc21f1c30085f71b2a14d40798dc50d9e1e54324816b087e0c341c88abf1ec2131c380819b0a5505ae30f83a281e7065401187e510be1f4c3e887d71bc60c3c3ea8de101e614ac0b58d3d0da20b1c13b452b85321f5c3e887d51bc22bc455c8e4e82d7027c01187e512261f443eb819f03360754685852b052a1f5c3e889e50bfa17dc26f84d9074203440b580068a571f443eb82990c020e0c1c080c714e2012471f8b371c5105ae3e987d10fae378c187859705321f1c30085f70bde0ddc1b780410876192433e87930c7e15f417c8b6a81e71f443eb87d51bc203cc36687d50fa217f42fb8e8309b2211c28882b10e5d03ce3e887d70fa6378c01187e50faa3784187885f032a03cc69e816b03362bc4758416b8fa61f443eb8de3061e008c3f289130b2e1f1c3ca8187104e2b640b4c1fb1a1502be3eb87d1013601240578d0a81e71b44163827a815f066c01c409f80461f943e987d10fae378c3ea8de102d21b343688d3d015e03cc14c87d10fae18041c08383019629c43e98de30b2e061c01187e5104e05a436687d51bc21b4469e80af15b2012c186809f1b8a17f49e240af8fae1f4404f8dc50c020e041c18299019629c444d87d31bc6165c2fe85f706fa02bc09084df16860e3c1ca830d009611dc0b5841682d31f5c3e880230fca027c6e2860107020e0c14c80cb14e2244c41387d31bc60c3c2cb87c70bfa0df43ca864902d204845a180d51a7a02bc1ef8395061a012c0b5cabf1bfa066c0128cb2815f1f443eb838306fa17f40908b4301aa34f430083810532032c5388d95159a02bc0cd80491a1505a63e887d70c020e041c18299019629c43e98de30b2e061c2fb8ad900960c3421f839501e736543e887d70c020e041c18299019629c42fe837d0242380c0138b42813f1f443eb860107020e0c14c80cb14e2244c45a88270fa6378c1878597030e1f546f087c70bee1b3c29887950c92027c56c84c700960e3c21f830c813f1f5c3e885fd07060df406b809e815f1f443eb860107020e0c14c80cb14e217f41be8dfd004e027e0908b4280471f4c3e887d71bc60c3c0c382990faa378430085fd07060e04408809f1a7a008c5a18539059a044c088801d01ae032c6e28a71004a009c6598d95015e06540cd8d0b00920f7c11b838f072a0c3423b9410815f0e041be81e6804717f41c1837d023a23e414c87d10faa1f5c6f087c70c020e0c1c080f31b9a14ac0118a710196218c0168cb30596393c7588741026a05aa011c7d10faa1f5c6f080f31b9a027c69e80af02d20b2c0118cb282d31f443eb809f1a7a03cc0b48dcc878309546bc416990de061c3e987d10fae378c18787c7015e0d94465802307060df42fe812101361f443eb89e500721f743e887d50fae378429587d31bc6165c0c382990f8e18042f7816918ca16ec19b85e71a4a11dc238830d1b722c9c04683ed079611a20b4c7d70fa217bc1c180f701060ca41988d791a4a022409f402387060df42fe8121003a1f443ea87d71bc214ac46587fb0fa6378c2cb81870f8e00cc6ca847b0bce02cc2dd806d00463192079c7d10fae21bc3e98de3061e061c3ea8de10f8e03e407d8c6501060b0419983650fa21f5c04f8d3d1062061c14c87d51bc218042fe838307020df409080af14e2031c431806d1d62393c09a8168815f0a643eb87d1047608dc65993ed1a15027e437883110221f4c3e887d71bc60c3c0c382990faa37843e3860107060e0416387ef168602bc2ec852b0a6a37346ca8b2b01f203ec632808306660d940b8806d018e29c407987d70fa217f41be83550476027c65981710066319407c93ce81e71f443eb87d51bc202bc29a8d950a5637342ec88110fde2d0c163886f10621f4c6f1830f030e0a643e38e3101f203ec632808306660d940b8823b014632cc0198dfc815f1f443eb87d51bc220443f78b43058e1f4c6f186d104e223e43fd8187053227943e385fd07060df439f87430782037c090811d1b8a007407980070e22218c53888851cae02bc05a488585321f5c3e8847708f60c346ca8395164d02be00e82990fae1f441c0837706de08ec11b82331966342c69280331b2a083423d8aff015e01b41154863805a00bc578471187060df43e887d70faa378440887ef168617f41e0811d058e1f4c6f186d10f8e23e439f886f10620c3c0c382990c02) (q (ReplayFast.packedGroup 6 0x1ddc3f08d75176204945f78c308fc30ddc14a85f70706054404583890fa21f845eb8bef0fd51f861bb8381041a1f4c3e8837d06de049c5ee8b830eb639740fb8f2e8eef0ddc1c0820d0fa61f4471a8f131dd607dc6888d070eb6337a1f9c7d30fa21aec3bb43c1872a10fa045c38106ee022c14a820c82d31f4c3e885f70bde15f42bc863f0d8e1dd2046c7ed1069022e1f9804100da17dc1bb838302a21b341c487d70faa1f4c3e886010bde0dbc41386070c1a1bf442f86490d0218fc21b88970afa0be460e83af07620204045808d0782218c3f081691c8e38d472481e90aba35d20b4c0230faa1f4c3e887c70bfa0e0c1be8169024201245398a7514aa27cc31a853515a51f863e987d11a222fec68387e119bd05a60c38023046a1f543e987d10f8e17f41c1837d003a00dc08e80fb010621bc23e8049016634446878801061e3ebc0b4486f80461f543e987d10f8e29cc53a8a55058218d429a8a9a90c71f445c181e91761217e02083890c0217dc1c1838108760c3414c8abf019602047c28e53075e10241e58f5c904f01042fb837707060544300852b08760a64040840e8a571f5c3e9882687e717dc1bb838302a218041c080c70a56010c14c83ed07e6103a413c6150cf90a663eb87d3061a1a0455f829890133c1c72981351d691fbe01187d50fa235f431b8c908fd7049c0918c608fcf0e041bb8947042d14ae3eb87d307020ddc02182130c82185433d83ed081d0f063e883c1171911b617881ee881f1f5c3e8869887831f4c3e88d271a42202468d42998fa20e041bb8e53042609de04f8a0f00a228d204fc04b009a2e0a011c7d70fa217dc1c183770532008c0a88bd8810b0f2c01b402385321f443eb860107060e041be837706de008c070808501964f9c5388b43013e0c340258dfd021e38ba057c681157e394a04fc7d10faa1f5c6f0838106de0ddc1be802301c202149f38b430c020e0c14c80cb14e2027c3e98de3015e09dc36786d11b8a34f444b8d95159a009c6fe804906ba342a13bc0af0fa21f5c1c0836f06ee0df401180e1010a4f9c5a18e21021e3aea057c6010532027c2fb84370876185c32487d10faa1f5c6f0838106de0ddc1be802301c202149f38b43059a14e41c180cb14e21f4c6f1830f0b2e061c3e385fd0bde1b3460e879512261f9446588f90e7e1c2428f8dcd09ea13dc7248e170152179a042c09f004603843e987d10fae378c1878597053227943ea8de10f8e18042fe85f70bde00742078dc50fde2d0c29c82cd010a1b34057830d112e10ec21b8649099e1e5448987e511f21cfc384851f1b9a13d427c83b11ed902be0c387d30fa21f5c6f18597061e00742078dc508da09dc0a4829907020ddc0288d0b04260a642018085052a251a042c1870fa61f443eb8de30b2e0c3c00e840f1b8a11b413b81490fde2d0c3ea8de10a720b341e080d51a7a17f42fb837d06ee137c145861f010a14ac18640858fa61f443eb8de30b2e0c3c00e840f1b8a11b43f78b430faa378429c82cd078217f42fb84d901aa34f41be837701a2137c145818704ee052404f802305322794300838307020e5421d8d95015e19240428a7104aa031c6bc8007007601fc0cd8d2503d2342a13bc7d10fae00742078dc50fde2d0c3e98de30b2e0c3c23687d51bc214e416683c101aa34f404f802305321f1c30085fd0bee17bc41687eb12361f9c36684df104e0c341ca843b1b2a1924042879304aa1d5413b48278fa61f443eb8de30b2e0c3c00e840f1b8a11b43f78b430faa378429c82cd078217f42fb87e70d9a035469e837d06ee0a2c26f861f0532100c413885f0a570a4c295485f88060a4c72948278fa21f5c00e840f1b8a11b404f82990e211f9e41387e511f21f443eb87ef16861f546f08539059a1f1c58047119df6103471a43c1830e0f02236c02301c21f5c3e885fd0bde0e0c1be836f02fa319409181251af211b46eb440f813e008c07087d30fa21f5c6f1830f0b2e1f546f087c70bfa17dc2f7838306fa0dbc36785310e2205f463281251bae15f42bc875509261e4448b87e7116e130c06b840e8e231f443ea87d71bc21f4c6f1802301c20c3c2cb85fd07060df42078531030e0b3406b83c1822a2ad40a3416985820cc41b2409f8046038414c87d70fa61f442f7838306de05f4632809f1bae04942da8e350fde2d0c071808302d2035469e83c11e26191c12a877887831f4c3e887d71bc61d6c1e041698fa21f543eb8de1059a14e43e98de3061e165c0c382990f8e18041c18381028e209c3f28811119604542f3801d01522bea04fc02301c21f443eb85fd07060df4207809f0fa21f5c1b785ef004603841c1817d18ca1f4c2fe85f701ca038c6e6808302d21c446e2849f0af6147c32387250ee905a63e887d7013e05a46e2871181ae3a2204fc7d10fae0dbc2f7802301c20e0c0be8c6506ee056c0918d790e2237143f78b4301ae027a3f7c02301c22caa04fca91013d1c463e887d706de17bc01180e1070605f463281231af217f41be846d82d2103e08e8b4282d31f443eb836f0bde008c070838302fa31943e98de30faa37843e385fd0bee14e416680e501c63734041849f0a3e15ec384875501e61b4412a8d3c81e70c3c2cb879115321cfa04fc7d30fa21f5c6f1830f0b2e061c14c87d51bc21f1c30083830702) (ReplayFast.packedGroup 6 0xddc0a78bdd01ae372426b80cf0a1e001c59a810481170e0c2fb8377029e022a07bc4fb196d022e3e887d30faa37944f38023070618042fe838106fa03dc209812107be2d246cc8aeb0c6a222453a8eb10582386c04580c9021e00f476c80cf000d104e07b87d10fa62f740c386cd0faa37944f380230f8e18042fe85f706fa0dbc00e8413059a14e427486350c6e366465b83d50062022c53a8045047e11f459980b501ae1fe440087ff1b92248446988e709ae215c48088150e7e044c38480e101a2001c59a8c6b01ca038c6e88d5526be0ae40da8dbd035a349c0388337043d13a63e987d10faa37942098539059a007407b8bdd030e1b344f387c7070617bc1b78eb105821d0c06b89011b92234c40b811301c213bc2748007094605f47818ddd024a31aa274c7d30fa22cd401e8c6b09d23c0a277c7d30fa213b61f98bdc8827007407b87d30fa22f740c386cd0faa379401187c7070618042fe837d1692047420983d5005e00cc0458a75196e011411f847d0c6e0b2c05a82c11002143c4698dd112022b52209c7d10fa603dc3ea8de50046366431a8eb100323d62160c7d30fa217f42fb84d7110a372207bc7d10fa61bec69f8bdd030e1b343ea8de500461f1c1c185fd06fa0e3c41384131b3211e431a85351d623e34277801d0e0e0f141a9835f05820b2c16688831116221c6aa8cb71692248446988fd005a047441789010ffa29d407080fb01ee1cec05a8dd118d604d4276816c89df008c3e987d10faa379431a8f8d070618042fe85f70bde0e041be81211c362d240158027196e29d458780cb15c2108c7c185791e0615746ee4413904e0e3c3e887d30df634fc5ee81870d9a1f546f280230f8e0e0c30085fd0bee17bc1be84ef02420f745a4808b059a14e402284f71b622b8423a8595161e32dc31b8f8d0e8623e447d891511fa226c46684130bce3c0c1f085550af2377227bc8270a561f543e987d10bee17bc1ca84231b921bf406b86bb1d5a3b0c75385770ab63772277c7d30fa21f546f284ef05960b3465b8033169113be1e5801d104e1b343e987d10faa379401187c70bfa17bc39e8b490a7213bc31b8cb7006229d411f847d0fc21cfc384851b1ba213dc6d883951b92035c75687011d4113de0c38595009602d440187ff10f2239c46a88150bce13dc08947e1804611f411f87d30fa21f546f28539030e23ec48088fd11a61ff440b80b5022a012c06b8db1072a3722277c7d30fa21f546f2873d169214e41e5801d104e061c36680230f8e17f42f78eb11f1a1d0c06b88fb1202372447e88d3072a233440b8db1022611d42ca80e109de14746e8473d8796007441381870a561b343e987d10faa379401187c7005e00cc53a8cb7047e11f431b8f8d1ee21c047d0873d0d7223ec37e88fd072a1ff46d8804b01691c063e987d10bfa17bc38484f10a36374237dc7d30fa22f7429586cd0faa379401187c7070617f41be8271058e213c380838f0df62d24090801d0e0e36641ca8ac30fc11c1e23c86350a6a1c1a3f0c52b109e0e0c1be85fd02421f4c3ea87010fa22f741ca802f006636c453a8af30096238c03580ae8df71f543e987d11bca008c06a862f1d6114ae3e987d10c3a185457c87d10fa6238437d8d3f0c3a186c1c185f706ee1f840a7852a8fc31f4c3e887d51bca18042fe838106fa079c1ef8cb715e2244a295c52b0c3a07cc30a861b0c0217dc3f08435007e018c3e987d117ba238437d8d3f0faa379401189471b3218d47928eb1032e035465b802d1691251e30e87d30fa21f546f280230062238465b86fb0c6e34fc489c1971e491f860f987d30fa21f546f280231b622b84035864f1f3618d431b8d99006232da295c61b0fa61f441c185f706ee1f8429581531a2236c4057805117b92386470861d0fa61f5406886150c361f446f289e7004618042fe88e3000e344448983d51b3218d4437c86f1e49244e30488e10fa61f444f3837d0faa1c0406884a90956185430d8607070617f42fb85ef0116143c01f8b35023a2ce4635857d1692038c3ba82551aa9238630d87d30fa21f546f280230c0217f42fb84d71b92221431a86371b3232dc1ea83df006600c400e8b4914ea08fc011847d0fa61f443ea8de5059a14c41c185f706ee022c0228b33116b035c0a78bdc910b3ac47ac84b71f1921be0fc8f9a90c732dc5768d988fcf165c56c87e70f29217e2878104815f1f5c3e980af061920d601187d30fa219340248bdc905b0e241e583a08a5718042fb8437087e190429548278c363072404c597061e1e540a387e792361f96469882c8d5f1ae43094239879600ea04fc6bf0c25022e1bb836f01160be41c486010bee1aec04f82390d5e191c31f843a8d5f18042fb852b0c26186c21f42398d760e2411c863f0fc2184a11cc38106ee084a04fc7550d9a027c14a87e6813f008c18684750bee0ddc1c181510fae1f543e987d10f8e1a0455f88091ca62f6c5ee8b83013e164c3c68239141e244c3f288e10d5e18dc31a8b7715be2eda3f6c61b0c251fae3f58bd7176204a45b347eb8fd630c40928d748fc30e041bb861d0c2a085a3bbc3890c250fce7278f03026a3ac2045c3f30bee022c1c487d50fa61f442f786bf0eee1dd430386470dfa15e425180068eef4e6400343f38bee0ddc1c1815101160e243e883f3052a))))) (q (q (q (ReplayFast.packedGroup 6 0x35c06a84751b9234fc1ca819b053109ce3e987d10bee03dc01e8377070609ca0a7c39f0746185c21d408981ee1f4c3e887d51bca279c01183830bee0ddc0448d990c6a053c9b6827382a213b20a7c0230fa61f443ea8de50112366431a808b13ce17f42fb80d104e613640b540898fa21f4c3ea8de50046022431b8cb70796022c4f383830bfa17dc1bb82c1000203443ee84d90e02053c5a48dc901ae2f72160c3cb06fa0e043e887d30faa379401180890c6e32dc07b89e7070618042fe85f706ee4db4065815117ba04843808b4901ae03546e482c11a7d02261e587d30fa20e041be82cb196e079470d80f70fa61f444f383830bfa0df475881211692043c76c80cd055a001c0818089037d0b2e165861f01ee022c3e987d10faa37944f38023070618042fb83810382069c55b8b4909f629d4065805f26da0e940688b1485971f4c3e887d51bca008c1c0837d03ce32dc31b82728283083421b868081ef0b2c07b814101161f4c3e887d51bca008c2fe85f707020df41bb828b04e634fc31b8cb703ce07841e5803308f2137c5a480db1b910b2e07b87d30fa21f546f280231b3218d4139c08b1f3a3c943e987d106fa0ddc13942c1872a2c3c14c41cf8596073a07bc14101161f4c3e887d51bca279c01183830c0217f42fb838101ee29d406480c70582366431a8f9d0a56187c0b583a109b201549c942c181161f4c3e887d51bca008c1e580310a562b3c65b40f78282022c3e987d10faa379401183830bfa17dc1bb80f70582054c5ee83c30796137c2958dc91f3a3aec72b80df0c6e012469f8cb7033634421e1c7d30fa20ddc2fb838301ee0b040a98bdd00461f546f28d990c6a0fca160c01d004611f411f818b02820e9c3e987d10faa379402280b510061ffc43c88e711aa223440a82c11b3218d429a83c2858300740a0808b0fa61f443ea8de500461f1c1c185fd0bee17bc1b783cb09be372429883d70a5639ec7ce8f610c6e12f465b85e700662d2416082cd09d2044a295c7d30fa21f546f2808b0bfa17dc26f8dc907ae12e42958f551eb21cd43698f6487af3aec74e8847096a1b4c75640f78fa61f441c185fd06fa04845a483d701ee380c0128cb70e03022c3e987d10faa37941c0837d108e1b8c0f246d38d864dd207bc7d30fa201143808d9907060df42fe81211692026c04587d51bca008c2fb8ae317ba035c6e484df0da603da380c7d10fa60e0c1be85fd02422d2404587d51bca008c01383c51c4214ac70143d78fa21f4c1c1837d0bfa04845a481950116008c2fb837702a61c045ee80d701aa372469f84df07ae01240258d111b62066c1ca886287af0e3c3e987d10faa3794011837d06de37f41e280251b3232dc1ca93f1015d050630081410bfa0f741eb87d10fa618041c083830282032453a87d51bca008c6cc86351cf2386c04e8e4e8e0338bc701809d1cc115562118413807e01921ebc7d30fa22b8c5ee80450c020e041c18141019229d43ea8de5004617f41be812116920f5c1c783c507ba36621e2c53908fa08fc0c58635004e02d41e2880310f222321ebc7d10fa60e0c1be85fd02422d2404586010bee0f5c26f8d991b92009c06b8e0282831f4c3e887d51bca008c1c186010bfa17dc1bb801d082618d431b8d99196e08f41ea803300622d2453a8189059a14e423e8555016a2ccc40088030ffe234c43c88e710ea235440a81130282053c369c08b0fa61f441be837717ba035c06a8dc91a7e0e54145819b00d505063e987d10bde0dbc1c180e1030231ac3e385f706ee38a40a9816302ca2f741b281410bcd15563e887d300461f546f284130c6a366431b8cb7006229d40198b490c0217f41ea823d003a0e0c2fb8377008a1554369815317ba012406a8d11033634fa369c045004611f43e987d10faa37945a48539059a062404587c7022a205c46988e90d56160c5ee8835009634446d8819b072a34fc6e486d31d75155602280230fa21f4c3ea8de5082618d46cc8637196e00cc5a4838106fa078423a8478897705445ee447981161f4c3e887d51bca1b8c423447581161f4c3e883830bee0df41bb815305162f7406a8d3e839b0b2c0e6446f81ae1644483441388f208f401187d30fa21f1c1c186010bfa17bc1c083d508261ab423e846f08ea29d46de8db1018e108c234441388f2022c7ce823d003a1f4c3e887d51bca0df41bb88e511d6239c43c884108262d240198cb70596073c0ca82739d620a2c1398d3e8827205447f8def1ee21f4c3e887d51bca1f1c2fe85ef059a14e43a081130e1213e40708412847b008c3e987d1047a08fc65b803114e911e600e808b0fa61f443ea8de500461f1c6cc84790a6a12ec5a48f9d1d6214ac1e2888b11a623a43569363047e32dc0168a748a57022c3e987d10bfa17dc1c784bf0a5512ee3e987d10faa37943e382cd1b3214d400e855501c20624089802308f2206443c88d5070617bc1b784bb0bce1c040bf8c6a8e0339e40af8f028977008c3e987d11b3211e400e87d51bca14d40708189059a044c40c8879111a0f141c787c7102e234c4808743011617f42fb84bb0a551bee36287288aab1f4c3e885ef06de0e0c0c08c6b1cf23b640ab8f028a57137c6e444f791a62002277c23f08fa02c2274c18102ca31aa209c5231ba10b063e887d31692279c1c185fd0bee) (q (ReplayFast.packedGroup 6 0xed422083ae954b1aec3cc877a9523188c31484930e12138427a8a91110648147b786c9019a4fe415681bf04d609bc083822106222a6616c8384952317841d8844108c6119c54d855d07d222643f18a9903f2006c54881ed079608648fe8a9d855a06fa54cca9923c52a460fc8a909537475c54cc0cd27f20ab40bf810a952322643f1800d03de3fe4539c2e314e31b2406682ad04dd1fb61c386bb0fd9295e0f981aa94ab190c1c488f294a31a9c0fa865694871c5449449e58c3e0e92473c8e70c52188c96a927725e20e2432189e50d92184c30f92c7080e48dc51dc55d275a2412479c6bb11e51a8e34e86a30cad279632186230c524b541c484e10bc20ec422083b50d92184c30e861f25e64b1c20384b507ca24869bb83928ef3190c3bc86a10a9e11041f44915818200d2482c55d0939239e31188e691fb188c97848f78d5623b655788cc91cf005c8c048dd8b3615ea075c18701d5160e23d8582829f0e1c0a740f38f9603ca11ec18904791f9e0c387e691b30c1c57248d38f96290a405c187101511be299846e9013061c40446ad8a661ab21c1c58d070511d63e58474918f1f3454e4879830e2b62435c2d727b51d0e3e687428e831f343a04149830e05220a3c187028d052e0c3814a8f631f243d847b38f921eca3d6c7c90f591ebe3e487ae815b062c056473f8f9a1cfa3c7c7cb0f1d02d60c580b48163062c058411583120452088c1890221044e0c481128f231f2c3c847958f961e523c6c7cb0f191e4e3e587928d571f3c355486990f221a242ec87910b920ce4698832904721ac411480d90d62032410c8c71041229647388a4913b239c44e485991ce2162429c8e710a522f647e88bc916f23f445b486591fa2192461c9151185226e48a889a91832484460481f91ba207a46ac8f711b1233e48288ec8bcf23542f348cd919e179a465c8cd0bcd232646585e690eb23242f3436590ea0d92439c87306c926ce1c3936c82db06140b6416f830a05ba059c18b016505c60c28170897b1f4c25e452b8fa614aa298c1930a6113a60c984e888f30e3423c40af832202ba1f9c38707e503de1c580f6928f0c4c9d84273861209ca1ebc38707ad13be0c584ee92271f3c5524867870e219a08cc543023104fe0c6813e912f121c44b40cb8326032a062c193018903260c980c887430e1c1d040c78326031a0a6c18f02990ff61c583fc830306340c0417d831a05f21cfc387073d0e961c383a489530e3425444a5871a12921cec38707390ec61c483b0875f0e241d744ab871a12aa256c38d09590fe61c583f888030e2c20041218322048208dc191023504760c8811c87f70e2c1fd43ff87160ffa3d4c7d30f511d4e3ea87528ea31f543a8474f8faa1d3a3a6c7d50e991d2e3ea874a82ff06340bf47c58fa21f123d3c7d30f4d1e963e987a48f471f4c3d140fb832203ea468c31f11a120f647e883c921f1dfc3bd490b8d46110434e487786ca179c57a887690db21b41b248ff86ca21e443b48fb88ce1a8247cc4670bc1239601e80b700cd1de632187790efe1954351869a90af248442b48e18e560adc574488b8faa1f442fe85ef111522d63148fb4911b18b47bd41518fa61f440a847f790d61fda3fac8c70fe9222e36293670e55221e3e987d10aea1dca442c8dd1215220e7b88fa109e23e32431cc3b1a3e01bc529484f909e2aac77f484f8abe156c77d484d8faa1f440118ddb0c6e32ba423c5f70bde15f2420c7d70fa6008c6ea87591add20d67818f83105f15841f44819855a042a31dc7d70faa1f4c31d48178ec2111424e4803909a1d84435890e90031d643ab938e8c77377c658863b1b251ffe3ae875b01111f860e28c748fbb1f4c1868d610eae357239ec4071de51cee72e840d1f591c1e51d8a5700ea285a380c07100e6300a37acda51b46193467446e597fe2942356c18701ae0b2408a4583804e08dc0248b328a6b1b9437a86128a63092c06343db8b9a146a1ecc3d90bf60f6a295c3230f4d13ee243859b0c0913b63e786ac89d3123c06344bd8df2168c3d244bb8fa60b6c377874e82a7063c0a944798d8a03442564475861e1e4a07dc0fb05a602ba1f9c61707410f5e30b83a4878717a42f6843a874718f43504383872211cc20b42cb8bce2c340b842c18316012c2ca814a8533061c1858049029509ce3e5858f0daa1e5211ec2cd0a72179c583811081ef00fc1fd40af8a820472045c0bb03b600e2044c0890fa61f4407b803d13ce2b8c5ee808b000d02262fb8601011202bc21b80f700821f4c3e889e7000e160c0458bdc82a31b043ba408b8112022c3e987d113ce17f42fb84df1b92054406b87dd169105463e987d1011617f404485f709be372475d8e9d096a034475640af8fa61f441c185f707020ddc6d88ac10426344405780510975022607b806d0fa61f443ea8de500460e0c30085fd0bee0ddc04482731b9214c40a886350c6e366465b83dd006200cc00e823d14ea2d240c5847d01660b343ff88e7102a22d408a41519d621f443e982731b92022c7ce815113ce12e49c98f8c84e705443e987d113ce001c04585fd0bee034426c4151811203dc03687d30fa21f546f28023070618042fe85f706ee00f40a88bdd030e09cc31a86371b3232dc1ee8031003a08f40198a75169211f4166853901661ffc4738815022a) (ReplayFast.packedGroup 6 0x190c363838d0c920f840d18c6508ce11440688bef157209ac17b800705a2010c6928a7303aa1adc064869b0fa229e41c2806b0bf210d2632c69d18ca0eba68ec1430c86239c62c8219071a1b1c3098d1d1a53067c0dd8d2596de348e00c91809a3b239c62c81430432190c68e81ef1216101c9638f5714e606ec0e98f591a430344a008ab90709242e4218e8d10964dec4854d1d91ce1b1c1718bee99331adc1b987a898b3190c363838d2746050a490c31904820e12473cd1d1242239c0a186490c46316498b81d51931248668e8920959f1df43ba859d0ef1248647389210286192438486290c46316499b81bd037608945398f8d1f164c5c56781f303460b3ca184acf880e19240f6884b26f60f9422082ad159d347e77f8efd070934769d0814291cf18ac4734c8789121ada56cc4b523092aae2068407213d21f6643887d11260f942208aab0bc12ae636482811571239e3248ad911cd34462a3811c9a170eec803429789ea0a5a66fc483075d334e40d87b299670b5c0f24cb1850a09aa07cc0f9012d326e27085e098cb094456549218c9218a43118c651936248499b4c9b98ca32563158b6a850f0a1c5794c7f88ce3252632c6230432050c3248c7f18ca06ec0ea8921262e32660079048992b0ebc565869c990f0e4c1da83b1155713845554c83876a13841d84c7f828631e630f8c6987124e7a632c64918b3188c31588e725d12bee57d8898846b003c8054143846a050c624c629186b188c94a4b7796ee003c005916696ef403400c8fda846b188c11a86c7071a190c309814316ee2ec69438b81803245ba5bbc6231e463c9441b8b7707360e645d84b778c463c8c79280d1121f1b1c25584a909fe2e3241bc45115e11de618e87a88287050c3bc45638c4619520a1c90f046a188c2b186c7071a190c30981f90c9220dc5bb83af0762110427f83e507d20344201840d0a9e050c2554b778c861b1c3248b7707920f1c1cb8399081e0344255854f171a0f9c5c0840d1c95050e26681431702392a0a1c4510c861b1c5d881430fa61dca41bc6c7111e226441b87e303de07b41718219037607040cc827117df03441364235846a2fbc11a8c1d8c464aa2586c3af161a0ec2604c623266d2fbe3118be9802e46d25eec3cb07612f6e0328241063e083a487c62b121d2dde3218441075a0fa42a78b76921f243c5ecc62324ed2ec61d78463073e0ebc26684c908a21812487c01b0c56243a5cec48d0a860f52487c90f16d52e362b585710c092e061bf8375031e064c107806a96ef1b1c1c684a50732184a5b5c6290c464b52574c01722f1243e574890f075e18ac3118b6f079600348134b4781a212aa487c23508820eb42e58451121e212c9bd83e50c56188c59c8b6f08063cfc27f8b6a921f11442e583ad0882190c5a384ff121e2dbe3158623258d243e36381f903de0b8c48783e507d2100c2a7877d0fa22dae31586231e7a1814266839e921f1b1c0fc888f1d1a18ac3118f3d1e7e18142b584cd121e100c1cf4b47846a2ce25a1c61b07412ce63158b378c464ba2574c23507c22ba259ac4cf07492cbe36384ac95d318ac31185e107624ba479f8f3d258e118c23386c7286e15ac26684a4846b2ba432482349557126445688a9112621ec1f28aab07252cb69d6849c964f0fa4587d3ab09352c36231851e960f12e424c48d38aba234a580d3ab07d11fd63fa884a95ff0e94257849a852f0a5c0784afb8fc607b257cc3cb28192bd6166887695e30f1c1d74aed90660d92575c01b001a407a574c6490c56239a573c21d03d9243e0f7865905c6243a572d37f26f62b7e2ae83e70936100c25789e495b3188c4904ad5877e400a569c1d503452afe3bf865895730bd41364a99850e074c5794921846a29cc321862912423dc47b786c924a6157454c8905115a224c1f38407274a4c1254cc6c909c22ae455f80cd055a29c4112810704d60bd454c4ac98916032254dc7630c25054e2d5832302a5248611a892114aa0e24539864309261c245648acf08822a6c44a88af120a49a436486130932187c25a9244959f190c2f083af0a7a2b2c28f8acd8f761a62564c3890c861b2415680cd0c2606f40cf826a95370f941f484070aba4ecc9224a73844207440dd492194aa0e2432184e109ea0ec42f083b5088229cc90786c90c26475c30f855d23fa0fa420384b5124129ce27085e108ce118c2208a73153615749c7821915392b0e7f8800f23b52b0624182510d6d242e1f2890b0cad2afe54e8ab989e213d49024a9189c223d622085e091ab15741d783b108821384469c3e92756241211ac6230c5208d494a87798c4618a432ac017233d08d65488623046a195494392250e2f101c51d4655846a188c2b1c01b002e464211ac7090c462a4432184930fda08d4912855d120a1b24456889307d211042f083af157e0f2428f85e90f76170c3be877305ea1ea211aca910c462ae43118017046a24148ad4235801a005c0fc8623115622b4454940711ea4da444988d5106e07bc0f6856305c6086419581bf03761de414681c10f5603c407781990e2e06141628539022a0bf446988130caa08d459d4ab9801a2afc8eb8ab91ff12afe36486430fda0334156826b04de06f418882d705152ae61e5855d120a0ebc456844111260fa255bc22703752ad623383ae9557))) (q (ReplayFast.packedGroup 6 0x29430486071b7a238428d8219039a381c0a087d70fa21a642308441076e2b7427884f309d6138c73e81ed108a212c421938b10423a3403d807d0f0a008c32b847707d51e16052814115ba1f543e8847d07d6343c317888287d737d430486070fa61f443e3833b114e24a4419871502da165c2c48785025e36647da43b78fa2181c3eb86990c121f4c67e8d01076e192c67383eb0ee633ec3ab88b4876f05040fac6291f51073630387d70fa21a6c3e987d7039a34243ea8d0d0112029430486070fa217f42f782191b7a238428d8cff0e1a1a642308e7d0882237a0e6c0a50c0e05043eb87d50fa61f4430085fd0bee1894437861f0c3a3d641ea84d51f36358c6c5869b03ea371c6e183b7077622246de84ed03aa06b44758cab155a0732470c7d50fa217f42f788e090df050443746399b7218e2703c0a50c0e36ac7b686251f19237e04487d50fa607b46868845271601f403d86290c5e0cec2e0823f08fa237c2764e03843202626f8c0230c9602226f1c04101310aee0ab8131281203c2052cde3014a0fdc3059392814b181c6f88de3057618242fe85ef07fe000402084ad08b2029470185229bfb1fd403e4df19bfa37c43038de308c20294701c6e31b7937f66f882bb0bde378c1f586090bfa148c6ca4df3984e30540738a949be3181c6d54def8eae30c26f1c607081d378601f842307f9221e0138b328577181c44387d70fa20ddc1b782f905760ab46de869a9bbf083c0314dd3844e3532581c7d70fa218042f786331606190c34c8469163618943138f36960718cc58186251ef518ce5818c690c661b4c4284633960631a47cb85f70bde15dc7c486330fae1f543188dd30aba3c4a6d8c6c71b130e2486c4cb5880620b458c4cad82820e041be837706de3eb40fc8f2e99271c243d84b1f8d82147a387c70f03f207ec71d4b199f12101c7b34b038eaa18c40118b030eae18cc3eb87d50bee17bc2be8dd28e7b1cf477d4b038c621f5c3ea87d31605227e0c3830b00a2227a581c6331bbd2bde270849c911b066c10748519bc23e92426c7d30fa21dcc3ba854f05c64e3a31dce1b00163ac231cc3b50faa1f4c31d86390c6a32d20a8c1d5034d050658c844102a2050430b8b0304321f5c3e988990fc621340f641519b6205447c181410c2e2bdc1f2414182a23d6431e814110a2006c792484d83e62c7a149c7d70faa362464986371b0d05a63138f3a82a318f4149837706de05440b482f88fdf3da43168f3a82d30b8c6d88b0304321f4c3e886c10ee6153c371939716323cec220938e82a30a4c0a886e31099054658c82930c7a05443f781691b622c0c30085ef07020df4234822703c221440a083870d8a364a3f7c6e31e92213444641699b6205a43f74293995a18fc6d88b0304321f4c3e882931632182430c861708821dd43b982e30a9e07c46f1884a995b32b46f0c6231f69374630a8612852736c458182190fae1f4c3e886230c7a1a641498f870cfa110420181f315f72bec1f24cad8eaa36c44238d4b195a008c3178dd0995b32b46bbc8410c5e3782656c7d70faa1f4c3ff87571aee18bc6bd47ef995a1fba6f1d37b07d23c7c00d8f50909b2c0c3eb87d107020dbc115863d08ce1a623f7c7ef0ffe2132656c7d70faa1f4c65687ff0eae35dc6bd8637191d32b63e988411bc218dc6568759191937863ea87d31baf37643ac8d709ba31f543e88ddb0ffe35f26e6c5fd0bde0344066851e9a970ddc1b782f890a31f5c3e9861910a105066d887d70fa618042fb84371a9605026c7c63d0c2536363e987d11aae363c3ac8d8c9b93188c3128f789aa335443554dbd8fae1f441c0836f0456118434c488b9b7a3dc47d28629110e222c7d04db19b6237166de8f710c5218b47d086e31e7d36f631186270c4a3de43718f369b7307544444db18c8236aa443c6c7110d36be0ab807c9b571f5c3e884590d31200e40181f09b4722144244d9985c61dd2641cc83092d365606884ac81fb03f40be4d938c32184a6c1ca97119135e630a86fe9aa7156c24e47258e4a354a6b1cf8d096a3e726b0c38f00362dda6aac5190e5d237e3f988de9aa717f42f786cb0a3d354655789269a9b07540dd4d4b8c3219ea0a0c7d70fa618042fb838106ee05026a4c641007e10a41fe4b038fae1f445814d478c820ff26a2c2d50ea134fe06380c5049e00ea694c5990af934861a5817e806700cc16e81209a3b212c9bf849c98cb095c0d14c5987be17b428f4b6b9db23b5c1c2490b952e1f6a0bcc62302f1239e31a839282f318ac63280150c52319420388e718b2050c68e86c7121605e4425887f26f60f941f384410a9e034425584af07260ed400c83af233d05e61c686430d8e184c479864907c207b40f881f305c6034455c8bef057609f456783450fa21a5c0bc8a73070a348472541798e122dac0bc82b89a4317e4301818f032610d4035490b98ca101c3218d291a42242a694c8e718b20e340a186430d8e184c68e81f105c634a45f74c658286239c62c92c714e63d647ab8c65044a034455c83851a7b074c14e81bc98cb239c62c8143258e0e3432186c70c2606ec0ce8c649a3b188c68e4d2594ae07ba68ec62b04323474690c1f318cb050c473838d0c861b1c309862918ca2dac7b88f6f14e606ec0e9819f1a4131960a1838d0c861b1c3098c591a52) (q (ReplayFast.packedGroup 6 0xc3421d8045086a008c044864d0c761f443e38189059a14e40b3872502c605941e2873d061e165c0a487e50fb20d9435488c88e7b2e0c02f8a0e878b059429c81890c0217dc0a0817b061a10d41c7843b008a022401187d10f8e08fc23e83c50e7a23343f4802101691cf62cb858f176e0e545e64725871e01145fd8b6700be0c3c2cb8a1d02920f143f28c3d12360e543c886cf18a9059e02b80f3028218042fb817b061a10ec0228023011219343e8816717f62d9c02f830f0b2e28740a484ef09431fa441541678a720b340c486010bee05040bd830d0876011401180890f8e0394250805900be1c9411f847d09de1ff43f4941b02ce1d0c311873e82cf1e2c3c4887302ce2332392c539059a18042fb814102f60c3421d8045004602246e283890fa229ac507830f0b2e001c0a48dcd10521c24a0d862f0e81128630085f7028205ec186843b008a008c044864d0c7637141c487d10bfa2e0c680830f0b2e052441587e50fd2246c2778791146a1b34367805519f2001c041c4a109b1015e30085f7028205ec1868435071e10ec0228023011219340708dc5014a1f543e987d100ae018402e8bfb15a228d407180e5078a020c6808ce30e4a0eb41ca86fd19ee024c67c80710d9e39ea079c5f706ee2f7c30085f7028205ec18684350c76371405280f3104e1cf43ff87351b623eca3ffcdc50c7602946d88fa48e7b3714369863b014a36c47da40f3811218ec2fb85ef0af21cf407986cf0ffe05a430085f7028205ec18684351b8a1f4446a855d072a370239ec16901c237142fe85ef0e12147c2f084410e7a13d4469473d8c761cf43648f9681e717dc2f78579011218ec0b487d101e615743ffcf950e7a1b047cb40f397ae2cfc166853901e51cf66e2863b014a36247cb417b828205ec31d81411f5a1cf46e2430d9be20c323c2c7d70fa61bd46748d050c96340a37ac1f30fae1f4c9b286f48c771e14427863b0c4605a43c285611b8a1b4c78747858eaa17dc2f7857d0f091fbe1f4844115ee17823c2c7850c761d541bb836f05f235da3c2c63b0faa1f44011862f1bb51b5e1d4936903de19443af463b8dae11043c28dc5075e0f2c31d47858f0a05047cd81690eaa18042fb85ef06ee0dbc21a8f59080e3c0c17c857d05e235723c2c1690ac23c0a36bc83502d2225444c88850fc61b5c7c6855b0f0a05047cd875f03de1e0443782951f391b5e44c87e3111e233c0a08f9b1b8a1f543e986d31f421fbc41386d71f3a1e04044870b1b751fbe0a08f9b02d21f5c3ea87d30c0217dc21a8f59080e0c343858dad1b521d6432681ee8daf37143698fa102823e6c05287d50fa6209c7ce878101121c2c3898dcf0dae0eb4257940c8fbb0bc40f8478585e23c0a31cc7d119861f4c66081410fae1a6c34f864308822bec4008cbf1f5905a631c81688e7b02943608d888e6f1f543e88d54852735cc0918bd482d305a47c140a5814a0a4c30387d70fa21a6439b8e7508ce2c6c3f7473780da0a4c05286070fae1f4434d838106de08ac31cc6e31f0e188c7c146318a1e12b2149c6070fae1f4434d82190d32110405286090c0217dc426863908064f541498afb07ca1f74656889910de1f8c0f882e30ffe21043188d8c8c73181c3e887d70d321104304869b0432213439b863915f60f9465688990fc607c43ee87848c731cdc30387d10fae1a6422086090d360864426838106fa0ddc1b786391e5e005c76146398c0e1f5c3e8869b04321a6422080a5110618e430d873d0fa2181c3eb869908821a6c10c888302823c1a31cc7d10c0e1f5c34c84410d36086444183770702050439b820f0faa1f4c7838eeb1e163c0c0fc87810c71220e2b082f1271d1cde30387d10fae1a6422086090d36086442680a50282187c30e87dd0e6e220c444888b271e1584783488b82820bc47834889814a181c3e887d70d321104304869b0432213444187dd0faa1f4c2038df11eb220044448dd90c5e3752444c0a50ac21cf2441c14116323eb239bc6070fa21f5c34c84410c121a6c10c884d02821f543e38afb07ca0c340f9888f11323a343f181f105fe0cbc3c28fad1bee3e947d98a510dea16cc3d9892b11fe1cdc2718da88f0b0b8c3ff87848fbb029442347858fa60c346d287590fb91bd63eb87d30de918e6684862f1a1913ae156810289c71f543e98dad0c9a33aa1f5c55d09350a4e05281410c0217dc1cb843483eb192c57d41cda6fa0f9a052c607014a36ac44540a58c0e381c0e6837707020504107861f0c3a06742fb85fd014a13540fa8292876f3e843148f708527050430085fd1eba3e9c7cd8dab096a0f547b983b9052507d62fb81cd06ee0e040a0820f0c3e17f4052861d09aa067470386070fae1f4430081f51b561a6c1ea8f4d1eea3dc46de84b50f0218e414941f58c0e1f5c3e8869b074e181c05286091b7a238431286291f4107363038dab039a182405286070fae1f4434d8dbd11c237247b841cd8c0e1f5c3e8869b039a381c05286090c0e05043eb86010bfa17dc6de88e1076e07d456e84f103f21934796861f0c3a0f5426a8fb111062c846c341f58c1202943038dbd11c205040fa83b70bde17f405286090c0e36f4470851b039a381c3eb86010bee07ec0fc864d0ca236843148e591e5a108c30e83d51eca13547d88fa1077236121dbc5ef0bfa) (ReplayFast.packedGroup 6 0x238e0ee81a691c307740d448df8a76148a45ac8231131222e0ea886e9113089c0df48838b420c32437c1a7063206a221ec311035510e621e85f5087121ae395873110a314fc3a9484f85be079a426c2dd0205209e2ad8826908f0c8407a48418aea2cba41ac25103750e0629e8380904f0fa49d5849c8e370b546a287530e363742400c41f07920c323ffc2d10fa904061a381010b9e06023ebc5d30baa1a823eac249062603d23e9c48d07b91f461d684688f8f3b24702878b832606443c544eb831a0644275478b83aa00d23c4c193031a02423c2c193031a064459489ed00e22a7a3a0c6cb09511cf618e866d097a279239dc67d0cfe0c742d387a48e73173ca1c47378c0e0f2c416940d07620ebc217847f0e5f14ec2e5830c8e4b1edc39447118d361a8456081ba8e1f15d41ff470d8d9209b237ac03d016e239403286e7863e2f7a043c699010e1a6a371c2d50ea51b4e29f87508d53033c28886c309511a9e16f87528d4b165c54b87d90f260bc40a442c7858e1b4439f46398b9a18e2325c0970c77173c080834702f918e61a487270f8918ce2108d468c0b0c8433c87a68c03153417081208bfb094c06545f78d7e0a0c13445ef8a9a047227dc5190bc104fe2e7813e89cf15343a944e38dce0c7430986430f4d131621883a08817166c2d084aa880b01a4032824b0191008e0118920876f008c487438580462e321c0c02309f50df60118b0a83c7008c0f14377804621aa1b7c02314f10c36011860481eb008c1c240a581ea02ba011c0a50c1a008c6d586c51b920eda0bdc4a1029105a61498c5e82c704945d740a580460e2c05281418c8a184a02bcd191a361d5c68b402f83aa06f2011c1630c763e940118ee71b8a21443138737056e3d22011c023005e1f543e98dc501c205a40a08dcf014a015a017c169028205ec017802301c2371405287d70faa192c6e5805780ae362214ac5c106762b5a0b4c02f004603840bd863b1b8a02942fe837d196a4f3c71282950fae1f543e98168828300bc01180e102f618ec6e280a50fae1f543e985fd06fa050465a93cf1c4a3b0c08781699682192c5a2414182f605040bc816884c70cec3d9414189c218ec6e2830d09ce098c36981411f69098e7cb82631f290c3631d84e1061a05ec0178df10b7205a420584050f8e1c5449487ac861b37dc6fa82638faa1f44a1741419b8a02946d840578bfa17bc3638b1e805f058c01186010bee050402b843504c605ec3eb87d51b52138c31d87d31b5a0c346fb838106ee084c0228d4b1abe0c0c1978fa50faa18042fb8141086a1f5c6d4817b061a18ec3e385fd0d4e1a941ef801d06de249c49587e911fe02d452d8031005e32841648b2286df188c3d742638c76371405287d51b0218cc7d24057804603840bd863b1b8a05a405281410fae1f543e986010bee17bc1b78fa51606015c1d78d811b2e3644220843b0c9a338402f846714a6060473f8afb00de30ea02bc02302f605043eb87d50c0217dc1c0837700ae10ec6d4821309c5015e6e283cb04c6015c31d8e2501c217f41be93cf00461f545918295821e3b0a02bcdc50796131431d802302d21f541ca805900ae211c789829501a23ecc7618f97097215746df44c586fa02941c081a703ca18ec371885084c7008c31d8dc5014a05043ea86010bee0e041be8377098a10d410781631f4a32b45818ce10796079c1318c76898b0ddc1c0814102f6008c3eb87d51b52083c27142639f4a38940e48f3082cf2d740718a8482cb2d4c0728a7c8047038401184c515c605940b381630c76015c78980d10c763e5c02b88470faa1f4431c86a909c21ca4131872e8d5305a42ae817b0c7637140528601070212744698a3b115a11042018cb526d2019437a80c91c0607b231cc63b1f2e05a46e285fd0bde147c7da85e10e1a110446943c5a8161eca0facbbd1886048c6ae416795c613140b380e102ca015c1e2838106ee050410986010bee10ec0bd8dc502d202943ea87d30fa217f42f7857909821e14171825f04b61b2439581ab0a3e07d438785e10aba110438893bc878b37141c4939282cb2b8c262816502c6059a0fac16902f605e47ca41678c7639740a081690e7617dc2f7857d1e26180421d817b07020ddc1b7821305f21e140fd840f025233520b2c00115c61314070863b1b8a02943eb87d50fa218042fe85f70bde0e041b7803d02c6352c789857d1cfe055c0b2860d02ce0ebc2f0869f09c2086411581f5081e32b40d38151036a2b841ef872b072a12ac28f41f58c761f543e881f303da2114a0380f1051a1cac42841678c1a18ec0b185f70bde15f4789817b02d21f5c3e984410d2a059c0f983c51e92087460381f518090f160a088e3000206ec0cd826c82cf05ec0b383c5081f2d345fa812717e10f163eb87d303d230ac3268c2e82cf05ec0b487d70fa618e4603864d180905960b4817b0c76371405287d70fa21a6c2078219088201f49c58845112207b41f281f3080632d457041639b8a029463440f380e201bc57d4089816e00da02bc28f1b89008e07085ef06de2cac0be81410c0217dc0bd830d0876011401180890c9a18ec3e887c701e6015c0b38aa915122b440c2830f0b2e052402f882b0fca1f644f987e9123608fc23e84ef0f22058c0b283650e7223220b3c05701e6050430085f702f6)))) (q (q (ReplayFast.packedGroup 6 0x17fc2f8837b06da0bbc3e2874f0c861aec3bd42ef831a063c5af8aa10156064438f871d1736042407187b71dc902ae2f8836d0eaa290c3e282ef0e3e1c7405582f1031a06442fc83750eaa1e9c0c98183031e180c1bf8c29149635cc5d48b111ada35043e58597061e14b42dd82bf06661adc6b7823f08fa21da055c7550be20db43e287090bf20dd43d3818d030606442a8855f0ab20d5c53f81630f9602ac0928a951be6309c29688cb117a13f2055c7cb031a064408481930306063c5aa89ff172e2e9c07182bf066614b427e8edb117e22ec3c3888110da21d4055811286af06340c7873e85df290c2fc83750eaa1e9c0c6818f05de0d5c39fc129024e1d6c5b243578eaa17c41b687c50e12064c0c78bad06ae1cfc54a812513fe11f42388bab0d162e8a39fca7f0a720b342fc83750eaa1e9c0b187cb0ab215440c98183031e180c1bf871512021adc39f878310ee371409289ff047e2eaa6e2c193031a284c11f8c2a86af17e41ba87550f4e058c53f85f106da1f143848dc506ad2eb60c6818f185a04945d64163831a063c0b14dc58326063c54a8125066e27fc5c2847d0d1a2eaa54ac193031a284c23e847118561a2c6114a7f831a063c0c88a7f024a2a521abc35506a60d5c2ac8551031a060c0c7860306fe14e438a890111d21adc39f87810d5630ac0928baa85df1d542f8836d14861f1438485f906ea1e9c0c9818d0306180c1bf81910d6e37241778c29149635cc5888d711ade1f2c18782cd0a7208fc23e8dc50d0a220447f815d02b2371e277813502210bbe0c9818d03060ba41778aa10246317462f8a191b8e316a6e4c1930306063c0c88ba917aa2f4c5038a8717a20ba41778dc78f960b3429c823f08fa23fc6e2c90311d61cfc3c086aa9b872f4c0918c5c9b7b048c2cb8c5e954306340c781911542048c5434a438bf20dd43aa87a7032606340c7860306fe1fac6d58da91496290c11f8dbe9487063c5d485f906ea1d543d38d730b2e0c3c0c68c290b820cec3e481830c060dfc52188ff1256229c3848dbd1b7f1adc6b74dbd830606445888193149617fc1bd847d10ee14e43a88d709487063461485c106760644588819314961f242ff837b03060afc16682c51a8235c46978dbb1ade11f43a88d810e121c846b588a71ada14a45214dbb8c060dfc35b4db981661fa44394db181c60afc57681709b5706340c7875d0eb205a26d4c18d031e1d5c0b1c163185d2a0e77c8e33081a3c12052c2af0d8a190c3db8eb90e5636a429f8dab280209ac00280d1019a06fc0de861304420b7c07a8a83014a36c40c9851d11e618544278ae1006e0eb434c4dab8d8a0abc32187b71b521cac75c82db1b7236ac3b982f70b8636c4378861307160e342bc81bf0bf2088407a4db98f6e0abc362872b0dde36c61578dad8d8a1edc39588511d7136ae15786c50e5614fc13493710eea1df453886ef164236226d4c2f5187a0c741344da5884637841ff8af706fa0e826d0c2cf057136662788b069b2f0dfc1ba818f0326377a6c8c59b1549362e6c59173096e4a2a6c6c0cd0ba605f41b38369068e0d0414582689b1712d425c91669553358c5544d898b8614726c3c54702413616009801b082d360616d86f30ea5134626884d3061935de21083fe9ac70ec424085e09abf1ae46e84d558d8218fc3be4d4b9bfa07c26a3cbcd0abe500a68dc63f0d761e5c3bd4d1983f610340e6473d841218645fd84310cfe1cf43414b2f8baa1f12579c2850fff1afc38243fb88460fea397c33d03561ffc579440b88fe1b1c20586c7165e1cbc2554d0f896e126a686c50d0bc13426322840082d70e1c0b54d058ab6111624d84450ebd340e31985c507fd33fe7a386271f3d33f630185f9086a33ee0c9818f00c933ae6758f6f0c4e3cd2675c6250c5a3cf2674c28515e5339e3148ed099c7338c7bb862b1e69338e31686291e8d33863c088b099bf064c0c6809299ab064c0c880349987064c0c6845b0125330673586271ced217e0c68191019e217a65fceed0c5a3bd265ac18d032204147624cad90262cea655c37506da0be2650c30f0f21325e230809298ef071c7914c55877e0ee47094c3d8d920bd43ba4c3b85ae0b3c0de4c058c12183418c831d0d052fee10481aa979b157c24e4215806a00ec2478530842308441b98214976f0de41b882cf171b06a475281a296cf00ec01a853d091e0c32598c23f08fa13b2292c2cd0a72044c59880b28a4314942f58520968b0e341c4838b0b9611a42fd851a96830b4464b4b2b859a1cfa0c0c5d50301040606886cb020209bc9db834102fe142c59541018d9603441a3810102fe2cae2e484ac9653157c24d4b278a8614ec1d84b238a0e1782590c7310e56140c3a94b1b8c1209740d54b19840e080407a4b0b83fe081407a4b03863a12f257bc04108b60ff2571c5e10d3a1a7c321863895c32b2c66f86b695bb0ebc2f0853d07bd2b5e279849895a3187c0d44ac185a606f2556c3af0bc214f428f4aa987be0ec254fc34f0baa05fa544c59d0f4d2a1630e86ae94fb171c3b787c494f315242a2816a94d713043be86bb0f5117462e883490f89296e34c8a538d42294612386b6943b187c4f283ff0742150c2e2859909020c32507c3af0bc20e062e1838093e7173c69049ed8ab62c9a490cd830f21243e0d582d7034d) (q (ReplayFast.packedGroup 6 0x1ea437686ef184a302c1628cac8527064c0c781cf024a27fc6dd8bab08fa063416587eb0f920a4c2da8a7f015617fc1bd818306ea17e43d98929107a1e9c0b185890e2a14e45d683550ea520f61ba85f90c8629aa1aac6cd12462a5c4948183031e16243c88715061214cc5c786f317490b2e0c781cf024a180c1bf82cb0d6e2eaa165c293031e073c0928a7f015617fc1bd818d03220b2c1aa8bad0f0e0bbc5cb810901c63b94356c7b70ea10d560c9818f024a27fc5c2806f08fa08fc3e785b514fe060c29c83550e2a216c474821f0c4e13b21aac18f06ea17e42c48baf06aa1e9a165c2930596073a1aac7650d590b2e0c9818f024a27fc23e87cf0b6a29fc0c186930d2e2e8c03886ad06aa2eb43c382ef172e2e9c071852d05950d5629c83548d5b063c4ac83750bf216242c28baf174a13be29a87a886ab064c0c789ff08fa08fc3e785ff0306180c38a88750bce23a4451868509da11240598635074e00741ee8b9e8527064c0c781cf024a27fc53f818d06aa0cec0ae8159066e0ccc3f58b85172e1a343c38bab175a11f400f8524842f0cec19b87eb0d1a345a0e7c1cf0c060dfc10b8dbe84f7359c3478d1684c7170413142178322073c58882171ae214e4166827b031e2ea40c98a4b031a30a40c1837506fe08fc23e8293027a0c1c1858137027634bc66e8b33004a2234646429383222c440c98a4b031a30a40ae8159066e0ccc2928d171a82058600e80251682323209ec16108fa08fc43b8365027204f427b8b2509de055c0884161847e058211ec23f0a720b34187823d02c305840af815b06ca13dc5928dc6847b0c3c2cb847d047e14e416688770bce05740ac868509de04d411e421784f6073c0c88b11031e064c525818d185202ac2ff883f042e0b2415f82c5191a35046978dbb0f0e35bc3f5847d0b821a9c0c88b11031e2ea40c68c2903061b3437986ef1ad60a4c2c88533124109ee0e7860306fe1f3c6df4217839e218441f821703222c440c78ba90326292c0c68c29015617fc1bd818306ca1f6c5928a97107a323401286ad1ad609ec3a9483d839e218441f82170326292c0558dbb107a11f46b74861831a30a40c7833b06661fac3c38d40907f063c0e78ba9031a30a41ba85f9060e0c3c6978dcf052520f60c88b11031e2ea40c68c290bfe060c1b287db164a2a5c353827b1ad6164429980d710ee056c088473f964a13dc29b8a4284f71b3437682930b2e1e4210bc193149608fc6dd8d6e839f02ac0c9818d0306063c550827b02460c0450c81cf0bb2178c2ee85330a5a14e46288c5718ba085c17787eb06a61ff439f88fe8ffb17fc0c682c9058a2fb460686f30d4d0d4e2ff837b031a24ac48e87b10e121d3c36686ed1b950bbe2ff837b0e3a1d4210bc18d031e0ca41978c190f0e1faa0e7c18d04f6048c0c98a1906022a84055837b0306063c1ba82ef17da009411d82c906a61fac4308c5b0f9e11f445e832918321e1c62e8637042e2ccc05a80d50ffa3034a0d883d0e86073c3668a92842f0b2411d8025031a063c1ba837f008a012409a840f022a085c40a8195107e073a45ec2c9047600941b288bd09ee22fa430c193031a28640c1868b0d1a312c04b8c0308e21c041958de91b710d4e55082c9032606340918a190476009418081830f920cbc45e88ff06ca04d449584f7016a176c3d942ef831a09ec091819314322a840558183031e0dd42fc886105de0d4c15f82cd058a306462e8c0d1b76316c23e87870fd62f4c384872118ae16e43d889290e2a36f46e7c6ef0f512f4e2ff837b0ea11e1e2ff837b0e3e1d42177c27b024606344bb80ab031e0bbc1958329065e300c60c87eb0d1a316c3c3869317a617c41b687c51b9b1b243bd4bd3831a1edc38f8c5d0c5e3e8a3c3c1b506f60dd42fc837f0f4e1ea43b2878685df09ec0918193031a2864177873f847e1cfa177c27b024621840c68301015617fc0c188ff123a0bbc6068bd318ba1a9c36686ef1b7a372e3c88c5e97a709ec091818d05de303455081931432060c43083011676204c6dd8c5b11fe24741ba85f917a61ea437c8cad18a10bbe0c1827b024621841808b3b10262a8406a82ef022932b606b801f02292f4e13d8301024602ac0c6818f06ea0dfc6de8c5f08ea1e44368864d181a22342074a43804e11ec481c115117f04d405a4861831a1f3c39fcdbb18b50bbe13d818d02462a840c9801f143109ee550837b032606340c1818f06ea17e41bf8b5f140e0cb41778bd50f521b3439f86ef0dda2e545e482fd058a036c2998deb117a2dd46dd8bd1047e2cec4098861022a09ec00e819503cd22f6012823b195a045239fc5f906ea063c1778bd50f4e1ea435d818d16be0cb44b18aa10c060dfc5e986b717a21cfc3b288bd05fa2e5437b8612917b063c0c98a07047e14e416687cd0d9a060c47f89030c5e1d0a45dc01d07b91e1e47981e08e7f063c1778bd50bf20dd43d387a90d76190c3be45bb8e161ec2177c18d031e2d7c1968aa106060bbc5e982cd031e064c50381830c060dfc35b8bd1047e11f4329818f06fe180c35b862f17a11566068826f0e4e11e2177c3030f9606340c78b5f065a064c5038aa1015617fc1bd81830c060dfc17787eb0d6e1d443a98bd10e121b3411f87af124624ac54b88ff0f220b142c78b9509fb1bcc5e442ef8efe) (ReplayFast.packedGroup 6 0x3cc780817b0c463c320bdc03d1cca17fc3018e0907ba00840008ec50a3232d2050c18d031e02ac78281930c0617e40c880a103e607e40fd8ee91c6601ac0318001007a00fc732843527aa069c0798e0902f63c040108ec50206188c15b8f0c82f70dec1bf81e481e7064c0c8878b010a32fa050c0ab031a073c0c986030bf21d940508ef9087603cc1658e648143063c055819306ea0dfc05082130aaa3bc40bd800f1c1105ee0c780ab1e0a0dfc1ba80a104261d9402c8045041e073c1b6801d0f163bb42508e65045601bc57388431d1a196432b823f08fa02d41498b8b1a2e0c0c2cb817a852702ac782837f06ea0284109820f0f163bb43b280590942399457388431d1a195c23e865910964dfc00e804507c2073c2da84b1052512860c781930aaa17fc301819119860f5404442939dda063c1bf836d1cca08ac0379391170a210c2c58e8d0cb2195c187823f08fa052425080b48143063c05582931c661394050804716f5139614984e51c651e46020846119bd13960c7804716fd0a4e0c9818f007e018a050c1cf0b6a0cb41f080ab1e0a0284732816f1062230c27288050082064c0c6829289cb16243ad8566814302ac71981cf0b6a0f84782806f014207b4425884326fe3a3432c84b18eb612c43238f1089633c446f6837b03060dd41bf836d0efe16243bd85670d761b1c36088c11e12347c78688750962139424c47658156063c0e7837506fe1d947198213008e2df23b2ccfb007a00fc73280f31df1194e0c983750bf21d543ad87a714b91936162846e8c6f087457d45359df213b63db81791e190b2e01e8cdf08820a4c57d41cf8596073c05587b709c73c343118f00859720f40e742c7858e1d6c3ac8c60858f37bc61441cf831a02ac7888f05039e1e0478482cb0c9a17c41ba837f06da0b1c2768c2912da2fc45fe875709c630c2276c5f1031a0dd41bf836d0eb61d644bb8bf518063184271c7c50d26138a163c18d01563c4478281cf0f023c24165864d0be2064c1ba837f06da14d43ad875912ee28645fa8c61058e1f142768c4a8a6b06340558f111e0a073c3c08f09059619342f8819306ea0dfc1b68c2912da284c5f88757058e30c461187c509db1a44271c6b90c26187410741cf831a02ac78885f906ea1e9c16581cf1bda317c617858b0eba0c0463584e305da13b2277cd1f0ab63be2276c18d0326286c23e823f03222a9c2ff81830ca60d943f2814701ae03546298c131b0218bc63344e38322063455382bf059a306c3c38c66858f08640c9818d08820b1a165c37f0c0606342fc837505961e9c0558f110d6e30ac62d875b18c50d5606b8e848597073c05582cb0c060dfc35b8354858f025c16343558bf20dd40c68c630f5225e40c88aa306aa303c194c0d51d090b2e3bf86431b990a4e10c8090839f063c0c680ab039e0a4c5b242c780e63992149c5f906ea1e9c32187a9031e06344a8819114ee0d5429a8b5116b6036c74241cf831a063c5af8b55015617fc1bd877f0eb63c4426087b70c861dec78686bb0e9e3c245b1819b8e6a3c02055c5ff06f6064c0c68183031e0dd42fc81910156073c1498129024e29dc4fa8dbb16c21f3c23e82cb03361fac41e832f0f4e1ecc5b28923281616241818a9710ea1e4429c86cd0ea62d8a0cdc2cb031e073c14981290326063409389f51b762d8423e87cf12a2060c1ba85f909c6066c59888e90e2a16242c28b6516b61e9c3d487650a69066e0e782930252049c27182cb031e064c0c689f51b762d8423e823f0f9e064453b80ab0bfe0dec0c183750bf20dfc27687090f6e1e9c7d58b650b120c0c32688c911961c542078a9728361e44366875316c60b3431b82c706ca2d2c5a8832903362d4c15781e089db063c0c685ff06f61d443178b6289c7063c0c6819114ee14b429c8b5d05de2d8a165c18f039e0a4c0938129031a25441ba85f905960c0c17e8b6516a21ea41aac6f709c50b2e14981cf0252049c0c6818f0b661fac2d88b590d2e2d3c195819114ee16bc5ae82ef16c60b340c989f51b762d8423e823f030618bc329429383260634301837f0526284c41f8dbb039e29fc1658bad0a72060c0c6818f05262d542c5835509da1fac2d9871511d2064c5098c2b1662063414981cf05962eb43178c2a89db180c1bf86b7031a0a4c1aa81cf14fe0b2c5d68539031e2d542c5818309de1c544748c2b1b8a18bc276453791021a1448144ef839e0b2c5d6818d031e0a4c4b680ab0be20dd42fc837f06da16bc2ab85b1184e308c3458c2b0d220f0418487a71f561f147d181630c9a1c8c31b840f0c262f940ce820e86131edc18443c1831a0eb422c8c1f0c6a3e02184c5ff0be20dd42fc851b0a461b1c067877b09de12aa165c355031a0a4c0e7818f10b60c2416585af0b66309c17787ea86ab0634149860306fe1f3c1aa4309831a0a4c0c78b55039e29fc2ff837b0a6614b429b8c25184e307c17787eb1b7637141e087510ea6360439086ed181630540b1830901aa0b1419a880a878306340c98a13031e2d5430185f9008a012c1e08c2090b706340c98a130c060dfc41fc47d06a90b2e0e7818d031e0a4c5aa858b03061c542f3891b11020b2a1aac6b718550b2e0e7818d031e0a4c5aa858b14fe02ac2ff837b05961b343a942cb831a064c509818f16aa0dd42fc8ca1185e))) (q (ReplayFast.packedGroup 6 0xca6119818d030606446188b131afe35f42da806f066e05bc3c1819b859a2bb202bc18d1e1217fc1bd87ab0eba16cc3ab8057185e0ce4037816f106624a445387090e9e195a0b6c0570eb6349a0a3c3750bf213bc25887a508763c440b6875d0eb217fc1bd81470ea637620a3c3750bf213bc25887a508763c44055816d0eba06443ac8b3d05ce0bb46f680a10c92060c16681471baa08fc23e85b70979051e0c683750bf213bc25887a508763c44055816d0eba1d6462f8f090d1e36dc78080710e6a051c786416d9e1217fc1bd816d1e1a1d3c194875b0336376a194cf0d033637920b6c0a10d8a13946ee816d13ce0dec1bf8eed0c7a364c78081e106523ba2272c6c5014206341bd837f0eb60b1c4f184e5055e3bb431e8d931e02078477481c5195d13960c88b3f04de353c06680e31d8910ee78884ef0962028421d84e50eca194a0b6c535055e181c9b8816c8ecb1b141bd837f0c7a14d46c98f0103c23bb477481c51921194e78485ff06f63c343a7819b1af9139678884ef09623c241ba85f90f4a17fc1bd86531e1a1d3c32b875709c919662308d088caf066c6bd46539e2210ec27784b106ea17e43d280a10ca61d5c362837b06fe18f46c985351e0207847748eed038a323a329c0a106fe0db40a3806d045618f429a443b887626da277c0a10be20dfc1b687c50d2613bc115853586f60dd436282af04d209bc0028d5f1b260a2a277c2271dda189c78041478e12063478883750bf21eac05584b10f4a051c176875918be17040b788331252229a0a3c18d031e3c2405085ff0bf206446148ba9162235cc19d85c10b2e1e0c0b788310fb2051c0a480d70092012c6b58cdd1aba1364332867709db1b1414944e58e1635c2258c6bf096112f611f86aa89630bcc050861509620bcc05086150156063c788837503220b9c27287590c7a184c002894d12c6278413684bd1d0a035c4ea44e581421854366818f1bda19241ba837f03222cfc4f18bd70c2613946ee859710121e5406a891b1a761f941428149008a01241068d0689cb02840c781930cc2198c6d3806b04ee38ca258c0a1136e363a21dc37b06ea0dfc1b6838b071a13ba1aac23f08fa23da194c1c5196d0bce1798f1082db0dec1ba837f06da05b2184c53915e90bce35f80a10c2a18f41bd837506fe0db41498d1f0ab63be41c5861285270e3430941cf8c8205ee01f842907fd03ce22c851a81573c440c983750bf203cc21d87a50d7e02841ba85f91e22064c079843b0f4a18541bd837f06da02ac0b6cd1f0ab63be41c586410c2503ce0c78f1103260dd40c88a0713de292c537875914da03cc25e835514c903ce0c8819313de063c5038329148102ae0688bef097a12aa050c18f03260dd42fc80ab1e0a028414980f303e607e40358ee90612063c055829301e607cc0c98f0502f6018a079c37506fe03cc107816d05e6073a0b6c16d08060dd41bf80f3041e02ac782829319f600fc77c84071de2279430f8003014217c41bd81930bf20db41f184b10eaa156c3d38d1f0876133c3e28f090d8a1e04309869114c512c60558f1105e702ac0b68f050526100c67d817b807e0bcc77c416d814202ac0c7819302f6291452c8653140205b4788417b86ea0dfc079820f014202ac0c985f902f60c263d38f11039e0c2421dc43b0eb61d5c527443b949a1d7453a43098822073c0558f110bf20dd43d385f106da1f1436283088823180c2fc838b070e10d2184c0a10156063c78285ff032617e40c883091e121e0450689f10ab23a1426c80d714cd0c261bd83750c0617e41bf836d0c3a184c3228ef9086a156c68f84cf0dfa0bbc25241cf81563c442fc83750f4e02847828193149629b43ac878114de3c2435f861d050a4e743c386fe82f703cc149805906ea0dfc107817b107a073c32384010c8e02840c9893b01560dec1ba85f906fe0db43db84591e1a3bd418488f314d21ea4278877b0d8e347a0e7c83d015614d4782417b81e60a4c1ba837f041e011405080ab039e05ec0c9818f13fe1d5478281ef10863a34208830f0cb110460c9818f13fe162c0c889eb0b6a17fc2fc8149104a23042b284931d0a035406b8a3f14920a1426c417b839e16d43aa80f3052601641ba837f041e011405080ab031e064c2fc84111df2191c2aa8a6b08023bc4345817b0b160c040a48567118220920bdc32d0b6a1d540c9818f087628240bd8f050326063c1ba85f90b1216145068659140a1ea446d86ed10fe282c4738f008877064c0c783750bf20c0c17e8a0d13fa0a143d4441181563c14179c4ed107905b60e7832d0eaa0a4c02280ab0b160c040a4882527360bca079c293008a0284055818f039e17fc2f88193032227a45148a3113f20cb42da80f30b160c040a48755104a2c14460816d0aca03840728493145e20f43db851e852702840558f0503260dd430185f906fe38cc10981fb052610ec5418a2a8527063c05580a106fe0dd41098f051c6607ec0c98a29146203cc3aa89f90602162c0e785b5065a0f840bdc567118a21a417940f383260dd42fc87a71e221d6c51940a181563c140c98191014203cc77c8293007e05ec7198e0908223bc40428f010597189477a4293880619141ff417b807e0104719809d1cc903ce2018f050326063c1ba837f07c2101c5418ef100d6083c032861f0742) (q (ReplayFast.packedGroup 6 0x2a840508649031e044415f82cd058a30640cd8c0d0f0e1fac09b81691b7a36ac23a8911281604e42dc8c570e422f4a09cc7b10e122f4a09bc0a10bfe0dd42fc84bb0dde35543d241118326063402b80ab024628641808aa10bfe060c0c7860310e623fc3ed836510a62274557891d164a1cfc61c8111026e04f443b8595027216440fa81150a6a314209ec0570156048c0c6819314320c0405086490bae1aac194813d02d21e4c163868b0d1a1c04625413d8326063402b80ab0246286418080a10c92063c337866d081e310c0248d8503f904de0c180ab06021f6c0888873155e1fa40c9818d00ae048c50c80a10c92063c05880490096103c0fa8671097a0ca2088c193031a015c055812314320c040508649031e11dc23e81f5065219b43388169081e012435240ab814226dc055809f8c2a18f404f40ab83222c44160819b0a721f3413d81370326292c0c68c2900ae060c0888d6f047e11f409e815d02b20cdc19985251a2e05840554111831a30a402b818f042e0b040cd87cd04f6044409b8193149602843248183031e0c3c47f823d123a33740248e5500d619b40b485970f290c3e0c88b110582066c29c87cd022204dc0c98a4b031a30a402b80a10c92060c0c782370466337468b830f0ce21a340b48d5d0fd6165c3ca84770b82360a160c5ff06f61d4c0508615136e0bca13dc111026e064c5258191162206346148057014219240c1818f06c20afc16682c50156066c69787870fd6170413d86ef0de605a46b585970a66035c3ca87e712360124025871519ba07d423e86711add09ee0c88b11059a066c15f80ab0bfe1b8a088c191162217fc3668111057e0b3405586e30335044605083750bf21b341608d730f4a18fc0c88b11136e17fc08880d71ad6137c26c86170d8e184a088c193149609ec66e8237026e06445888057030604442f185dd0a720a640cd87e510c20d92088c193149609ec66e8049046e064458880570bfe06340c786030b06355c08885df0b2a164459981f51ad614d600e93c48223064c5258191162209ec66e8049046e1b3409b818d1852015c2ff81830532241c41487e5004a204c64681110d4e05640cd87cd06c90b0629a819b0d9e35ac3688d2f03222c4416682c10326292c13d8cdd009208dc366813700ae028432485ff06f60dd42fc828b09be06541ca81fd1aae1cfc42a45358d9a17fc1bd875285831b342ff837b1aba14d40c98a4b08ee09ec66e8049046e1b342ff837b06ea17e436886cf1a5e35ac14584df032a0e3ca0e427b8d9a064c52585ff06f60dd41878169047a08ec646875303361b441ae8d2e847b0c3c0b481931496063461480a1047a35bc3388d5d08ee012c16087e9016201bc038827a8583064c52580a1061e05a411e8d6f0ce2357432f866b026e064458885ff0bf220ac16080d71ad613642acc6cb052508f63e5819314960644588818d1852015c2ff837b030608f429ac75303350c3e05083750bf2198c3d28675136e1fc209dcaaf0d5504de02b80a106b20d6c185813b060e04dc1878cdd1a5e35cc3378d6f0a6a064c525847d03222c442ff8b330a6614e46b58d81033514d666e8d2f0326292c0c88b1106f60dfc00e802527ca3232277c79508ee360a272c18f0326281c5d48057014208dc11f8b7f0cde0ca2271c5f106da0bb43e244b18cda36a20bdc47d11da244a054c057096229fc0508d1b0d9a19240c9818d0306063c4ac89ff16aa0b9c2da87eb0f92138c37686ef174a2e3c2c28533058a036c76085610abe3a8c261864102f622e4a108e2b11022324054811489c706340c78b55067616d40b18da90b12138c3c644b18142346c36680570c9206340c781270252254417387eb0eba16cc19784b116ca0c0c3c784e3878a2442258c18d0322063c53b86ed0dde2d6c5a8843b81b63b0213cc18d031e015c0508d1b12c60b9c3f58b5f065a2a84366818305d236ac37686ef17922e5416280db0fb64f6413c4329831a063c5e8812318b50bce5e982ed8d72363a173c5f106da1f14165c63d1abd066e02b819b1ae105a602b818d031e05a20cdc18d031e370a055c057031a063c6a08c15024a2e5a02bc0a100ae02ac271416f807e0ffa0b6c7b70ef9051e31f8673153502ae3db8d5480af02842f8836d028e18f402b816d015605bc25840ab828e015c0b68f110bfe17c41bd83750bf20db43d28f0901563c343e2874f1e021cd46eb8dda82db064c0c6800312ee268449d809102d902ae3848f0906ea17e43d280571e22051c050863d1bda17fc1bd837f03360b2c055869b04663c043a982e703d21b1429a8d930c263bb40f08ee90cd61f82173c18d030606446148b111ae635d46b8833b0b821e0c45382cd10350b2e78480a10c7a17fc1bd83750bf20dfc1b686c50a6a15646c986131dda347c7748f0103c2185c0e28ef109aa12d4654419b814218f41bd837f0d8a14d46c98eed1dd23c040f081c518f9015e1ba85f905e61e9402b416f9abe1f1202bcf11028e17c40c9836d00ae02ac3e2816f146e1d6c51e4057828e3c4405085f106da015c3e2863d1e0214d43138eec82df028431e816f1cca087429a8eec82df06347808193012e119c165416d80de399202bc0571e1237b42ff837b02da1d4c119818d0306064419482ed05ce1d6c5a48c6b1bca16d4037819b02dd) (ReplayFast.packedGroup 6 0x63c5aa819314260b3429c85ff0c060f0425e88e911d61cfc29b88bb183d02a605180570bfe0dec0c680a9024a049c61687530152015c0518127024a063461680a10c2a06344b682f28153028c02b85ff06f602ac0548752823314641d840ab831a063c5d6812916c5028e02b80a10bfe0dec0c9818f0156258c5d48a07023208dc11f8b7f065219ac051819b0ea60bb43a840a3814202ac08c8057031e2ea40c98a07047e0ca405184e502d208dc5bf8671177a164c23b866b0cbe0d7c1b1818d16be064454389630c92060c29c81370226038c0ad8b9b0e2a246c4638b9504b2184a09bc0ab023213940b4818f0326281c11b8b7f0142015c5d4823f065219c45de859308ee0d6c1b1818d16be19240c1881110262a5c46587930b7e04e45e140a782ae057c58481128147063c0c98a0704762dd41198b8b046e2dfc1bd837f003a029c05181e703ca08241138e26823306340c780ab16be06445438193140e2ea402b837b06fe046409e815700de01c45c58bc30d2e05741ac82ff05fa2dfc5ca8137033614e40fa8113003a00949f28b7483eb063c055813d031a2d7c0c98a0700de2e2c0388bc30d2e2ea402b87eb03fa057c19683c5101d05760c6818f00ae02ac08c813d16be064c503806f171601c45e186970fd61f240fe815f02ae2ea41968191150e17fc1bd818303ea085c0cd815d10da2ceca0588130f62044c38485330e9e1bb45e442178a720b3443841f583fa063c055818d16be064c503813d00ae057c08c8ba9065a0644543896301420dec0c1837f003a00945ba81f503361f34166886d1676502ca0d82170c7e1ecc13d87ea83fb063c055818d16be015c08c8ba9065a064454389630142060c1ba85f903f904f608c818f01562ea402b818d16be0cb40c88a8712c602840c183750bf204f40fec75505d21e94366861509c61fac3e48279033614e41668b3b283607f209ec18f01562ea402b82e50322063c0558a870232064c503813d004a2dd40fa819b059a1f345d4818d16be0074196896301420dec0c1837f1676506c10b863f04c609ee3b18d9303cd098e050823d8c7e1b243be42178322063c0558a8716ea07d40cd82cd0a720dd42fc87a50d9a07f659586230e8507d60c8818f01562a1c05085ff0d4e346c37786ed172a10ec5e4413d823204f40c780ab175206345af832d0326281c05085ff06f6060c05984f703ea07f40cd874f02ba12ec68d8b951bf20bf41b241fd831e064c0558a07027a02cc27b8119175206345af832d03222a1c05085ff0be2060c3e682cd0a4a0d9407080e301ca0bfc17e8b9b179e2dfc5ca851f0cc619d412c829283eb063c0c980ab140e04f405987f9281613dc5d4818d16be0cb40c88a8700ae1c240fa819b0a4a038c072815b17362f3c3d887270fd507d608c818f01562ea40c68b5f065a258c050818302ba07d41b282ff05fa2dfc5ca86630cea04dc38c861283eb063c0558ba912c6015c050818d0f9e1f246fc83290fd618fc3b181618cce184a0aec191031e02ac54382bf058a2e6c5ca8787026d046609e818f01562ea402b818d16be0cb40c98a0702ba175c0b081190fd607d410b80b30ff207f4a058c92842f06440c78a870326007c50341fd82c2063c0558ba902d20c0c3e5818d16be0cb40c88a87014219242ff837b03061fec27b8a9706ca1e3c16686cd0e9e066a0fac0ab031e06345af8193140e01c45e1806f1716015c08c87eb02c204f45d480a10c921a3c1318d51065104660c7818d01562d7c0c98a0703fa2f0c08c806f0d2e2e2a08cc0ab031e07f45e1816902ba163c5e4818d00ae164c0fa85d717520c0c3e5813d16be0cb40c88a870326281c0c18db117361e1c0cd82cd10e60d943f48833016605c400e802701ca2ed45e783ad023107f60c780ab02d205742c78bc9031a015c2c981f50bae2ea418187cb027a2d7c1968191150e064c503818300e236c45cd878703360b3443987e9114a02cc058801d004e01145da889702320f841d3844682c3063c0558ba905e2015a0aec18f01562ea40b483030f9604f40c68b5f065a06445438193140e015c0c1815d0eb21fac09c8bc300e216fc6d8830917361e1c0cd41398eaa17c41b6818d031e015c0b480ab17521d643f587c50e12258c05085ff06f604e43488d5f0ea637220aec18f01562ea418187cb027a06345af832d03222a1c02b80a10c9217fc1bd81830f26244448d891d281623fc15f82cd058a2e6c0cd8b950f0e1fac2e087b10e2a1c2429984fd0e9d04f60c780ab175206345af832d03222a1c0c98a0712c6015c05086490bfe060c2f285df08ee11f423881f506522f0c338865d0cda05a408f81390f26247447f82bf059a2e6c38d819a8273015c0c6818f0eb2044634587ea8157015c0558139027a0bac088413d8326063402b80ab02462864050818f0f9e1f2c1948c5f0cda19bc621806b0096379a09cc193031a015c0558123143208cc11f8c0306521a340c9818d00ae02ac0918a19047e0ca4050818f046e103c3388c43009619bc6de81690cd6197c4bb8aa10c920dec1ba84c1058e11d472d891b04121f9455d8613181a1afc1454111831a015c055812306022a840c1818f06ea17e408885d90bba14b4299853918ae31440cd82ef0ffa1fac47f83530eaa36ac37687a48223063402b80ab0246)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x187c1d041838d962fba0bdc5ab0a5505a635f8285273a0b8c692416385ba04720afc485018d057619081478b461e9a09ec625220104ee2fa85fb09020e841cf861b09b104e6066826a826f16042f4857e825308840df411f856e06fa089c6c5056209aa088c6bf0e0503661b8837326c102ce18e82db0f4a17cc3a940ab848208aa054c5450ea5029e0c482c50fb5028e10481a68143090c1a281b680af0dd42fc87690f4d007e0c6818f0142192402b80a3003e049c09480ab0fd6044405385d70bb616c45ac80a916ca0c0c3c98919155e063c0c9818d13ea1a2c25e8b60815306340c7805701561fac051801f0252049c0508111014e155c2ed85d70152064453b82cd032627d44a887cd0c92060c059863f0ec6051c3098b570cea103c026841511420bac06c40b386ea17e40594111831a063c093812912a20dd42fc875506ae02ce17387a4814f015c00f82eb031a063c02b80a90146007c0938191025229dc29c819313ea1f340508649016623ac088840f05fe08dc05385df0b12161c5b28b570cda1aac5b040a7923a19240c68183031e179c3c980a716c904460c78193031a27d40c181110bce11dc23e8b570ce22d82088c18d031e0442059c0a900ae028c00f8127031a06440c7812914ee0b340c989f50f9a02840c180d9081e02cc088c5890b0e2d9433c8b568167015c0c7818d0146007c094818301521f34093819313ea064453b82cd01b2103c29c80a10c9202cc5b2866f06aa2d8206cc2ff046e23fa059c0a900ae028c00f8127031a06440c7812914ee0b3429c819313ea1f34050864903060c0c3c988ff123608fc11b871516c2103c23b867116ad02ae05480570146007c093818d0322063c0948a77059a14e40c989f50f9a028432481830eba16cc19780ab16ca162418187931236247438a88ff08ee11f411b8b5716c219c420740ab803e0cbc05185b30eba02a402b8127031a06440c7812914ee0b340c989f50f9a02840c180ab0b0e2d5c336867916c2103c11f82ff19a502ae05080570146007c0938129014e0cbc2d9875d015206340c8818f14ee14e43e6818310ea502c2dd40a7831e064c0c689f508ee11f45ab866d16c1007e051818d031e015c05080ab0c2a346c053812512da138c3f585b30326284c2c586cd015229fc29c87cd0306007c23b8715120202ca00fc0a300ae029c092818d031e028405586151a3625b427187eb0b66064c509858b015229fc16685390f9a308400f80d90ce21974207830b0092241c06a8c0b08de184c3748c2481b306340c98a13030630ac6e2847d026d02d606b8115098e5084408401f831a064c00f8a12814f015c0518a7f0326063c4ff801f014d02ce3858b2a814f06340c78057014202ac30a8d1b12b2138c3f580a316aa16d40c989ff0d9a02a453f82cd0a721f343248183016602d45d580a706b608dc5bd86710cde2e842778162814f063c0c18a7f032627fc0c68b550b6a02d45d5833b014e11dc09e84b1174102d611f847d014d02ce0c78057014202ac68d80a314fe16242c2855102c62e9437c8b8f01b23b02055c18f0146015c055812514fe04442c38585174a047c0508057014604440558125031e161c5d08585174a064c4ff80b5175611f411f80a914fe0b3429c86490166055c089813b1029047e0c7811f174102ce0c9818f13fe11f411f85ff0bf202cc27b88e9122618d426f8395173d047e0c9818f13fe17fc301801d004e4f145cf41118326063c0518057015604944ff80b5175616d40548a7f0a721f340508649030618bc0bd40b58326063c0518057015604944ff85b5015229fc16685390f9a0284324818d0306057c0888b6d0272179c46687150d0a227448d816916f608dc05a8ba10cda05740b1811f0eae21dc3f583370d1a2e120b4c15f031e19241bd83750cde058c463835d171d02d60c9818f13fe17fc3018237009a02d420b801d004e0e3c1ef8b9e82bb057c324818f0ce219b408f879302c504e60518057015604940c7819313fe02a453f82cd0f9a02840c6847708e22e845d1867116f61a2c11b87eb067604e409e41118142015c051812502be064c0c789ff0b6a02a453f82cd0a721f340c6818302ba11dc2388ba1174619b40b181690eae04420b4c125031e064c4ff818314fe16d40af815d08ee2e8433681630ce2047c012823b0c9204f43c98159122e204c089415f831e16242c381630cda2e820aec0250476029e05385e70d0a02ca09ec193031e27fc32481830bbe11dc5d086710cda047c0b188ff123a1e4a055c18d0326284c02b80a1031e02ac6e282370466103c5fe8671184211dc346813c8157028c0c6818f16aa162c0c98a130152015c53f82cd0f9a0284324818301561fac09c813d08ee11f42388c211856308c338866d0d1e103c0b18bfd06161e4c19c890a827b015c051818d031e1fac09c85b316aa162c0548a7f0a721f34050864903060dd42fc8715123611d40b1823d0f4904e61ba85f90eaa1e946d441378a6e179a055c0a3031a063c5aa858b0152015c53f82cd0a721f3405080ab031a063c5aa8193142617fc0c18603026e30ac3458a950d1a308c43a85e717fa228c34288810a6e01cc2248a43003a0e9c1ee8c1e826f19240c183548157063402b80a314fe02a405086490bb6155c2d885af1846309c3458c2b031a) (ReplayFast.packedGroup 6 0x189420e84930c0e000403e87eb0c32187c88c840b08c210041fe808711ba1c2c31493248fd701f43f2c3a701b11056127873e80fb01f430f841d232101f63f286cd0c5a18a420a915b230247048a2844102ae0abc052807d037e470c42287e784321f723f2c41d237e186c8c847db855e00ba20ec01908391ece06691488de702dc031441d8f2a18943d9861d09260e3c22480e10c0e00048df84b5083a439c23084010de6003c7f3441d89e61264455915b01c2186424983a70c0e0004036815700fa110420083fd0a5a10743c38c4f0a421edc329407d89e601f431691808f2b03343ca47b38036109e3128b8080fb4e2ca03807d084e03c23c3c60714b51e0e1dc90148e7f06ec0df82d103cd19e630b92aa8b6b4a1c30b92b2863f403430b901680c300041fe8061090a032420283730cf10186000806700ca0c7c03044e38c4a4c5a219cde1084605bc2e28432894700046cb44338ad2128c2da830d07a60e7a06cc4e308660364352800d002e3f82352d1690016403a06cc6a5019a1ac406c861b0c2a1cfa33bc0170f6110ce06684e30cee1ac421947438f662dda37ac00d0e8510ce3c386f508651d0600591388deb002c3c146b18dd217a42f685eb0dea1ac41cb83d48d6302dc3a046778d4a033406886770fb6186c30a873f0d6200343f0c62520911f6e33b80d90d621d3e006874e8f6318948da474f81a2005c7f240d98c1236343a7861701b119de30486770f62185430b8d8d01b21eca3d8c6770d4a03343d8861b0e7e1ece00687b28f9f18948fe47b3802e006c7ef47b18cee18246c6874f0f0f00343c347958c4a45123c9c62523ad1e3e3128ff88f0f005c3adc6251fcd1d0e31290448cef1a9406686770c3618545bb873f800202dc39f80910ba605f41b3836b041e16a239fc0b70e7e11fc21a85f307aa1d0a33bc6091b1a1d6c30b86768eb718246c684410d4a03343a7875b001644e48a7875922d51e0e312916e8ecb189491247638c5a189493b475b9fe240447fe875989e6234a3a7c001016e024439f8621072e1d0e044803905ba090c11381e08e8302240b1c163007119de06c8b768867189480a40d9819a000430480b701221d0433b84330b52018c1b8831b17c209a406c872e8e8302dc47286f50be617d42fc83d50452022401c82dd04151cfe05b800117b62392397c54b00691c9600d8701802e463a043c0010c0e021a379c0010e5d18c631882688d4b1a94379861b0e021c9400b918a8e5f02dc37485c901251c9600d86a4810f17242e3809901262944043471b848a03d2380c7010d491ba600086e88e1f1854385c6070f6e294c48447018c5a18a4312801723021a2c8e046f9896a12dc8d146f388c210563038de108291ac6068862d0c5249d434592ae8d4b1a9435846e9816e4dcc04986d1869605f2352c6070c4a2e0435246b1a52a1aae311862725361a2c93846a58d4a11846f046a58c5a18a4937928d0d170abc44444e3827a005c2714685855e13aa33ac01721bd01865ef80610ce919e65ef805d0ceb167c0b7454ba7a604742a580388ce714ec26b46638bd217cc28e45a980c6019c2d48bde8cbf44c431191348cbb171469446578a1e0ec2329c40107fa170c46e463580c62b2403446318632083a317c2db0ea518160c7819300c517f615781b88bdf156c67045e798760a2a2f2c7810ebd139e30484e686c70d7c1b191088bc72bbc03445df8c0e114435886990ece1a022eec62321cd176e47a83e88bb30acc2ebc225037d16fe1a6872a8b770cf407a45b788ae2c8a2dac03f083a0ff424285b180ca1b9c03343cd879a00da2c1c33d0afd16063048580879f0f3c1d8458189fe2c9c25442a1854221340de457f867e06fa2abc607044a06fc1a486a08aa317a42f584de8a6f1edc3b9453583b206f2299c6090c0e1a6433387728a5b1724a1c452b8c0e1acc110869c8a4b0b4c08e44ef895213bc25644fd88a21ac457144f7a202188c88244ef8b32137a275c4eb2246188c88f44eb8c521894897420b8416080c07a44dd81a21372273c7b70e5513962ae83e689b7006c26d44e3a1c2189487344dd855e09aa26dc01921b504f609e90fa82730ab409c44c58f021112260c0d104d512f62cc85a107fd12ee2ae83e8896312c43158623221912c68888627225d102e01f844d083a0ff2176c57505da102c200447d8b320c32223c4470bc111d68858627224911c687b86272201112626e85f309b50d7e316835e888f1a5c398443b8c16001a20bc4591a9110566a48620881f11641fe83fb941e10021e0c13303e601a21b2c62d06c7189c88f4361a2120d7e312910c82d318740b440b58a6602d210bc189042d0a560c2829486bb165444f4359807e36921abc61d0e5d0d561e3880086a728741fe413b88fe04ea199c2d1176d0cb62108d028653186c59a40b38dde02ca054c2df01510c3e3208d768613187457943038d963652179c0cf0c610bbe01f83fa85db191c38742eb819a13aa174c6c11d710b9e360872485cb1afc9ce42cd8b2e21e2089c0cd0225028e30c80a2858f15146c042c18082330a15fc61917f50a4e1a78b2e83030d3c0c0427b8a921a9a13cc2e109cd098e1c38a78847f12442fe423d8c2e131211dc0d10e8108de17085ee83fb0d0c53e41f58b4e1812019c54b006506de36593708337)) (q (ReplayFast.packedGroup 6 0x45bc31182f122ea02948bb490b8c3200648a749038b3a15e247bc2190d391fee1fd86150c321fea45ac3e7116a04c2400c061100122ce70181f087f70fec00c800f116646f47f48623238a189c3ed91829167006400d83fb22e1226631392788bb715744598899120a13842ed48e78aba2c0468748b98c4e460a448c5130f67118c2f0441787f6105c30c87b310b300648d647b38f66186447347b3803218641fd80612341105e42c801b0032105c8b545038c12181c3db85330ee6118c228879b0619105e00a801b071e181c28186cd0c42000420b8e39081d140e30380010a0618543d9485980c2006c400c01922d10fee00c83fa8e1f189c99846f78dee1dd21fdc3fb0e1e187447b8903121620044888859112218ec45c4891880e1574272888f112a21ec457839399060e4a42cc70f0c3a0fec47b89031002244425a91af10b21c5a400c70f07f623dc481861d1216200444686232362003c7f187db11712006387861d07f623dc481880111da46ba400c157096a46bc203855d09ca224444a8899002a003c9c5881f0fc641ec7f5813110020bc48c291cb0fb605e48e4490387f6240c387407d8c0e000403e4911a1c62234874490ba35622348df48f78c3a457c25a88f712071924473c38f11cd23de8ab88ed880e21f21fdc0610e1e467c31191a5001e3f843ed83fa8e1f018447b870f003645a448090db082a23b2480c407229e139444c87e3112a207c448938b0aba055c098801505e241ac8bb880122ca05e40529174900300040ab8ae7043a2004096470f920219241c786210926038400d870f22d5240603088ff803645a247bc01b22dd140e1c786070a0523d60f98abe90b3138447c482b90b220aa476c62722c9105647c8467044e222455b88eb082a192a475c8f908ce089c4448ab70c9600c41d748e98c4e48ca473c6070002116420788bb075e0db41bf82c1159608ac34e48db868a08aa45ec157280901f6160807c9177000422c840f0c0620f63c58adc8f9f1f3c94a48158c4e49ca31dc00111f2089c44484670c760262387c6070002116420785e10c0617c42ff86530e1e147a3e7c62724e11ece795840e8a07000422c840f07fa17e43018d97087d0fee313917a87d3140c1d843cf8a060f3a03ecaf708b60fea030c07d07d2187c03087ce89c7033489e406180fa03440668815019a01f41f4861d0c32018400c8433a282451c3d9888d226d01f61f4861f00fa10cc06884e2902303448c747b181a246da219c01908651ac63eb817c88671ec403ec3e9032a204445e8625102220f407083e90c3e065403083a7248a4c442ae807d0eb222b42208443112610cc1f3840d216a1ac443fc00b206920f61f4861f117520461f486191022006431291bc90230fa430e80610032204441e88ad112618948ad91ab0f2b15749bc442781a221fa1f4c79507d2109c45e4873a2e2185c8b34845802e206e06888728ecb188c98e43e980c20e9c3ca80d1019a1d9443f913923be473c2ae884507d20f9c2218407081a036440d4845912a22bc00c8845119b12e424d47658c4a1e543b280d125511d9631288cd0eca15742798795074e127446988ad0886224c06c83e7081a42623b2c7950ec92336312879500c24a82446c40711191e5600b8795119a18940688be8919b189446688db09e60e9c469844301b22376009885a91b7018400b91aa919b1894463c01722b523161a0817c913f1824303889e8cf319e494248c18806239245fc9090e161ad456548bd8c4a128a45dc625232122e6313917c916f189491b48a58c4a4bc2451c441013122862798904913f14b49db81810ef9215e42b821e913b189492e44c3916e130a446c55d275a12d41f54869911a1864434489790aa4242446d21d0c2e489a440c8810c2a185c9454881a512186c95d484d802a213243fc0cd23c121e60fd81ee90eb21d4956861f263521d630e861b250921ce06691428f6303443d8487181a24c5a430c5d302f92116422861f0c36479a422d1db0c3a47fa3e7c0cd0f9d206e840861f21090186422886100c2189440d48698c3e491a40dc0112322187c8b7406190c2211403086251035218600980610c4a216e00b907690ab004c008916690a712dc25a87b2908b00540308844909b006483548458c4a20fe00c9076907b12d456b4833819a4512418c831002a00448cc4831a176006483f4829844e1c4240dd0b50c3e42623f2c4b7096a46fa2dac24d0d6d128e2da86190c3e4c82219d1010c3e44621d5c4b915ad01f6687849d09e647f2030c6071036187c30b842309461f94036807d0866018203ec81b0c3e01f41d5807d0ced1c0606887012509206e068881a904b487400b91529037206c03e84e29037034400c807d0f612056312920a902718949304801900201da408c625237d203e3129180901707940d148098c5a201631292f29003026c09981f300c51ff600d801922c91fee00d801922e510763129286881718a49a843ab8c4a4aa203ec0cd0816187c03e86250756005c8f143ab80fa102c30f86250c52107431684f30756029400b9276883b005c95b43ab8816108c3038de1088205bc2a7849d11564dac1d583b500020e7c25e84930b8a15ea205c40b00fa107431486250fd64c9400587db20691fae3168625258d102e312807d083a021e00b928680fb) (q (ReplayFast.packedGroup 6 0x469412ec623233d056e12e83fb000a0064400815b141a455c8b1915509e6156c3148b2d14ce101c6c7915c82b7200400c83fb000a1be4314862d0c4a20cc27983370966056c8d991cd0e2e1b146c791c68df3200400c80cd04ba0fec0028001234e44fc8cd8a6315ae1be435f8613160a1c5c31e91a0960b001435f8613019a44fc27084f5234a467c313917b055e1cc434981be95af0bc459489ed280a22b4220815502ae4da48708e030fb9200600c825d07f6001440091550c52299c0a0480180320fec58286290c5a189440084f3066e12cc8e1815b8abe0bc45e68d47102e22b40ac815b103a4da4453812f03de0054491830b0fb2052a19bc4f315ae22b400a881d26d2470c2af82f10fba351c222812f03de0cdc0ab82cd045e20ac10f4801800a2bdc4004b058032033412e83fb000a00048d3913f160a1be435f8140960b0bc42af8b29280a22b40aa815726d243843ee821908c2026257bc6c502812bd631e868295df198c3394a638abe157499a48b98abe4cd212ec49304b921661428ce90356077458582f705560b92429c1571a8d097642980e107f60e3c0028001273e298c09b825d1172216431e86130d7e09942248019235e46cc25a8aee90b305c442c48b9800200141fd80e114c609749cf8137071e003c2ed855d0fc6006400d88b90c7a184c36286bf08922bd417891cd0c46470a57ac2650d7e07bc6b581f31636362a45cc17107f63fa48b8888b117246f2579c01922ad097600283fb15e618f4309825d002a006c00c9069057e453a579c171003245722f1c1cf085208242f182be91d7093c06444fd88ce23e4444822711d60ebc29e84fd07bd2bb60f587dc94cb0a1415f4a5d891e0f7a429caed07f60e3c00280010c7a184c066939f0d7e0994531813710a611245328a5d24122bbe2af8aee94cb0e3c1fd800515da18f430986bf0892214c00080cd14c64e7c09b826500322834532855d15df0bc46b54aed82e200640669146955f1e5c5574a838dfe23845414ac9966e4bb255fc62325d92aee60e92ae9567189c95b4aaf8e0a1bfc25e888e954f093c0f04a4d800a2932551cbd924f92a863119224953718fc5594a95a7ea4e02549c7970e092a1e2f885ff0a3e2aa2541c5450ea129fe31192e091fb23f497d40ef821e03ba53ed0a30c4e432253cc157026129d62ae8b0f09c929be313904490fb102443e4a698b4a135a503c7e30bb522ee2ae92e6911f151426b487b85e24e4241ed37f140d05c600d8170900303348a54309819a44ea0b8c019061220f400c817089f71694202417182e20c2427d80011d22103a27dc38f11750c2627d8171061220023cac01922750c261fd801914d21e544458309001e3f623cac40707f629ba1c9c7310d221782184c40707f615744468795111e225443d8e8d115e0e4c2578309001e3faa537d151111a1e5443e9185111e12bc746830893d727ac8c04a6ba46e188c91d4a6980320fec8be888b001e3f8a445c78b111520064008019141529363218ab2920303348ef48018032453c27d801910021e5444a88af120a138447c890121b5200600c916a82e313ec400864509260fec00280010c2600640b88459149905c6360862b00023af4207408d82e202344954a65819a4532531c4590c8a103c2f086130ca617c42ff8b1e94bb03348ea48f5819a4502400c4fb100229745318019080e29948b1855b0c4e0f9c43e88f5111d299e362916094cb13ec4008a5d14c6101c1fd817910fa12d4002880714aa49b2531c62724b9297640084fb14a6101c3ca887d111e189c47ace8d095e0fec3f28309850a0c2447a81aa94a700645024a4f800a4e7a41ec3e11079293632985e09493189c95044fb8032034427d91b4948715841f34a3f8c564d42381c1bd04ae06a20aec70302ba1bfa51ec6470fe1222e4458d4d03aa05440de81a904820d1461d80f4946330ec011483d80023a2c207916a89f70064068895914620e3c41e8a310c920fec000838f09f6075451bc00f1fc928c6313917e9177191445d483d8002103c22c8603107a3c82517c467044e2b8c4444a2b851206aa27dc1a9034e21bc0de81bb18760904109834519fa2c2a047c7050dfa0b6c36940338066047c04784fb0ba63482207c645081d2876311925e88671dfc18443fb819a01841fd8433003244fa509d2950c3a4cfa506c0cd226d023e27d8033011e047a40dc51911f110ce00d80cd07f6006440d8a0b0c3a1864303800108663a042074a0b819a44e23e6c0cd239d085e3e682169413182428c872c940f13845e64033856e14640198118940b189c8d54033837a00cc0844a01802a425a3edc627233d0fee06887db07f627c600c890a93df189c95447db81a21f6a4f5c623230d27a697989798c464bf23edc0190fb51c2e3c3870b0b9a147a3edc3fb22fe25e41fd8019001e46d47f287db13c3188c8dc497980360fec4acc01926b5248630c860714e6089c63f491d802a0064726491b8c4e44a248bc4030002245a48cc1f903d9245e0338069013604cc03c83e30259244e28688f8922311642f044658a2611942f0490b8c4e46d2400c0191001105e2e7809287f7105c1fd8619003600648b288018c4e45ba3fdc6272529105e00d83fb0c32105c400863b09b5105e00d83fb0c32105c3fd84b5121615740ab94050032) (ReplayFast.packedGroup 6 0x184a1dec3bd0f123d2a50ac00314292dae3128b6a989f18ac67f4a15942a184a055c0ab19d530c6158810297c3100c0e643bd8f123d5c1de8e0e97133ce47a081791e8d1dc63b88a38942b000c2f883750bf20dfc629864304262f8450a4b59831a063c5c4806f16b102ae1ba837f1862084c055803d189d02ae5fe837506fe30c41098a39015631e467e40ab94722ff4055819d18d102ae1b680ab147231a45fe837f186206440c980350002317451c86c903e617fc30186070c3e068455483df0d6e09ac38683af0d360b8c220872718be4ef42038f410c4e3e6262fcf6302f23d6a62eca3917fa0e240c98191273e187c0ce8f4f006a1b9262dc6271fa531563638bfe98632ff451c83891861314e31e8d92989f064c0c684670125312e2f885f90aee2852618c6c917fd30be1098bff8c7e364a5fec37506fe083c57d83870c2e28e431f8c390c252bee57d801b00323a2a57dcf17002e3a6251cc5f10bf215f450a48f783c2335229bc6c10a6d07260e481c71e29218e1c585f10bf2364c51e86cb0af519960c9818d0cc918de2ff837b0ea6064c0c68dff1c32388c70f873510c50fbe02c83ee8823064c0c8803687df006400a8e2a80b30e3c1b680590c6e082467e841107de23dc37284a1015628e457d838f19fa0db41ba857505f2128400380cf00320dec0c6837506fe0db472f8e951d823a04742821d05e2055c5fe4afb800e0e3c2ff81930c0606440ad80371f1e05c41ea4a39942a0e3c51c800702b600647554a398bfe17e45a388f309bd2856655801e91ef18dc02c820911ee0e3c67e85ff0c061e2c20883df163e001c0ad8f6b0c4a3e2a47bc63700b2082420893928f13315470c83bb1edd1b9600780191c010fbe1ba836d07de191c618466597fe199451c8075142919960c9818d0dc918de31b837506fe083c2148c2e8c6f0e3c0f984030be2180c2fc83e1086a10dc10486650ce2016431b878900363c646218e6908d2110c47b8afa9887064c0c68227012130e62f883750bf20db436486cb0aee30c617c801e8f130e24003815b01a2006c79046378bf2180c1c783e1086e10d43388665041207cc201836d0f1202ac34e844100363c5431b8e688f1317e4301838f07c210dc02c8193031a024c20186030bf20e3c1f0843700b207cc220878904322bea617c01b1e351fbe9bf937b0fdd30b6362826a985709240f24c2986860be2613c6bf196130961e581e498470b740574c218b42136260fc5f507b9211e56881ab03a2211a131c2630ea13076142861d0221306e601811c98332b443ea81aa982b0c0c5a3853b0b96148a609c2af025121463d187a90ad6168c5a346d38d96034436984dd058e0a14428823a8da71d4436985450951303e11081bb04a22b8a606c69b08c61f12605c2d90981300e2a0854709512fee2b082ba97eb1b143958b8b17e314fc3174bef8a7a4d725f6c2cb0d6d2f9629d85a306192f8601f857c97bf0d1c083943890db21b4083817c8b4b16943734b4389ae2d0c26c4bdb85ea1c3245ccbd3249e22e49974bd397a64cec2b0925097a715742ad9258978f2f1c79381f71ca11c6e1a2871a97a3122c21b424b849608325e7c973000d2f1e0fc81fb1c6d2d9630f81a692db25b4003449189222d925dbcbb71ea63aa425f8f92976f2edc74b84b91ebd2ede25a84b71d6d0d5e35f828506ad2ed62d284d88b770b3c2dd4baf8f2e18fc68d87750b8e16642bc4bad8d7e09b25d5cb19128d2e9e15681bc973f2e7c5d2cba50aba157c98a4ba5a63e15849874b9fa49a490c2ad924097371ee491692230ab648823dcc7b90ac2157c94f48bb91764bbc91a856125bd22ee45d855f0ab648ca45dc8bb24792d1e3658b46972f186433e4b8f81a21444158810a97171b1415787309033033440c4b85836e36840c14ad995b24b1496584b922f12b665c28ad922fd2e1625f84b725d52e0630f806107f601f49604b7790ce15ea5b6c5210a3e14f41d7486d819a05f2430c09110c2025217ec2fd10d9130636584c0925703349e4486d858621b242ec85d12552d9612980c686af0d5c1364acd868a091c07a467f88c62b32190c67f0cf60c842d187a48a6f190c29b4b638b3214ec2e1830c96c30ebc28d4b5b96b65032191c32317bd2d7e246867a96bb1534170875096b70e941c084aa910750341d0853b11052d5621183a083670a340d94aaf8c2a2aba355c6250d5502d62c880b4852b1f2414a4a3d871628f2176c64705d9128601f84a0923b056c48e4855802a215226ec6c309b90cb6320832c96a7188c84e4b5187124db25a5c0b7007a23e4233809326e6173c3684b498c4e40fa481c9030ee913f65178ab709fa2cfe1288ae096771aec31f86150eed2cde124832104252cd69728b338c4e4d3a598c5eb0af12cbe998862326651dce3cb8772963f11641d746b18082089c23086b101310b061608b1e96574b5431192da964b189c9a04b23a4f2185493d4b1f8082103a3acc4430eb12c7601f840e82830e2c0a048b18efe22c2589c6d91a112c461c58b1c961f1e5c9fe45e38002178a091cd69178e048c6274b09819a44fa557c647155d2c168618ad78c4642fa557c6bb155d056e00283fb273e056a533c62524d5298e0d481ab03a62c2a506d2571003188c92947179116416237cc62525ed12ce32286ae866f)))) (q (q (ReplayFast.packedGroup 6 0x7dc95e45af83ee07e484644c38b5e125429484c311951f1e1a4872880a7014c01a4791800643620c6c1050216151c0c6478b80c2184a3c4c5c90b9e0c0a3c2c2f1100507660eb81d901e90c8e2d5832282db1b04321816c8ee3172c1d0847f0bf11976254865d09591cde35e84cf0c091c6e10e8d4a8e0f23a492e46e58886209a302c60509511996240848d121119664dc86128c6f15b4186435784de09ac2c1831101e9007e00f83568c0b007c5ad4603803e28c22ffc01f0e3517e600f88828be3007c42345bb803e2f922aac01f1599140e00f8b6289a3007c5d544a7803e16ea250c01f183111f600f88588827007c5314411803e140a176c01f05d9103e00f8b1c87ef007c207420b803e082a1f7c01f09a10ede00f8a0e86b3007c1ac43b5803e2c2a1c2c01f16310e0600f8b6686ff007c1c0437d803e1f521bdc01f0e6d0d5600f835486a7007c1a94023803e008a1bbc01f076d0dd600f838486db007c1be432d803e0dda186c01f061903d600f80f485d712d49d74261803e17842e28d630952160423e41df88420f5a0e4c55b1659064e0208658832308041288b64831f0104196418d85a604820b3c3cb0cad02ae0b38b9880b3156c1f3401f80b2007c0c781930aaa0ed41c38191147202ac01b8397273d02ae055818d1c16005c700418d81560dec1ba837f06da003400584a6815701640c9818f003e155461c93071471016600f81930322016400880091c023abc04286251d3d016600f81930322392c3128e45010a37ec0058e2a803f0634055826100b210a400f801b002a0bac71c4059803e02ac2fc860304c2016421f418d8dca007a055c6030bf2098421b801f18720fbc0e4843514722ffc57d401f815639bc00f8ef08157077c720803d0c0a02ac74c800b0942383a00fc01f02ae3a64036818d031e0dfc1b681910016005c7078f170f1608ac799821d169e034c54743dd80422862130c193031e09841ee83f7082639021fbc26103bd0f761308193031e02ac03581df1c810ef61c68c5484c3006c00a800f04c20ed471c8dfb05d71e2c17543b58326063c3c44261802a064c0c7841304c10e5630a8b0e85d738f43138e4a84c3006471541df80223a620e4c0030c09070e31f8387278101d630a8d8e80b300fc02c401f803e01d476680191d0101d600f8e8100ea007c0058e0481e7035458b4075803e0dec0c9837506fe0db40c8808516d63b4202bc4410975007e175801f06f60dd41bf836d00ae3c5400b8e9480af03341758771189d007e17580570156033403a801f031a0644081877104aa06ac30c8a39189e2e2202bc0cd05d61e4403a801f031a06443b881050206095413083f7007e015c0e1839501e6072466040f386ea007c1b682f90c8e0fe40798a3c83930dfc1ba820d06f6077c0c98c4f1e82383478a8f3d1c7a07e40e4809d143d03ce2ff85f10bf2185430b84df095603ca1cac37b06ea0dfc0f28b8c838701d400f836d06ea0be4323805707f206340c880cd020a0bac1c58411075a1e149cf405780ea007c1b6837507ee0be40c68191019a040c01f8261020a1dc4175838b0bfe17c41bd81930c060dfc02b8411006a07840e1851b07aa0e545a341c38326180c2fc8191010a2ffc21f405780ea03343b88191031a041400f810304c20fdc1b6837505f2015c1da83ed0c8e0e2c1d785ff0be2146c1de8b470736184a02bc3f707da01d400f836d06ea0be40c68191019a040c12a803f04c21dc41bf879105d608ac323818d0322040c082801f0bfe0dec3a881c300ae1e5c6bc40578c0617e421f86a10c36015c37f41c386f60dfc0f285ff0c061c1c56884210d6e2b8c1ee86650c6e070c73547078bfe17c430185f909be0f7c2558b6087ef03349d341c3832606340e1862d144231ec5f3806f1ce1070e0e18c7680eb064c0c6885f0f8e03343b8885f07160334562837f10be0dd403a820d04261864320886280eb03341bf836d05d608ac42f838b0e0e39ac71e807507ee001a03ac38b019a01d41f880068e0f18ac47b4075832606340c780750e0e27d465d8049170d27d60378073187d23de1758cfe90bf17c42fc8579031a2e3c42f82eb19c501660c9818f0c0a016403247c78082325a3c4c0ab00d50fce21083f28f0b17fc1bd860306fe0f541ee861f11ed1dc60c68191186101d60c9818d0ee21e143c48051142201d45134789832606340c789fb00ea27d23c2c18d031e0134038804b16991dc63b8804b16b11dc60c9818f145a0144501410f8d822ffa055c0ab021e029451c419d833a350c0728c16833b039c0718c36821f043c51c80ab17fa1b241ba837f1886000c01e8c2e821f2ff4055878b05d6043c1c4819d0ee24e7c62547718c3e2a1a0cec771021e0e245fe80d10d9606743c28183000e068450a4785815606f40dd821917fa1e2c2ff86030bf20b8c12a8a3915a2295426f8add168e11042a7938f1ce64e3477c419d8d960344087838917fa06743c4477181560bac5fe81950f8e002c740410f81560bac0878ce71dc1043e5fe80ab05d61dc42ff85f10a46180c234878b021e1e143148e228f0b002c3148ebc821f384c7388f771d3e3dac08784f50f091dc65fe85ff0bf202ac17585f10a4608ec181877109be187c36580d1071a1e2650a80068ee31b2c068838d17fa18741428bad0ee2) (q (ReplayFast.packedGroup 6 0x1d2c5e283e317ae37044658cae94bf34c40f48d14946b297c6778d9f11b30b0c0cb80df00922362261ca351706341c6808cf919ee062c23b80df092a0f8c7be84c2978b2f146da8ca71197037c16188ca8e97431c0fc90948dbf0be4134407598aa1d2c3a8874d0be61b7c309865b0d6e0dcc32180748e9731541bc83710d6e196c30986df0e9617cc36487a4878b1f2419783c505f9315637585c906f21d3203ac7a50f4e1b7c03a46618b4e19843d34c4f8ed62a22625c0cf0d960ab4621c44f04d530fe2f685fb0a3930e620c830c962f2c5c4034a938d7618545494c379a8a09aa3b9c6bb0c7e1dca60ec3f90a061782319c4c1089f1ac40db43ef88962bc20c7c18f00820fbc22786328d630c442c1812918390bb602082ec8aaf1ac42308556986312b42558c2f8a0e1334186492192421052358c6450d61307661d80f487db000430484a90a0e12ac2c083ed0ad20f1c1864c198c121cb4378826a982f113c1fe4883807e0d4a231c4631105242632189090d42091c46d4bfd8a3224425f5c7c1056621aa5efc001003d1c461128711069206fa58dc6251fa52286314862520ad1d6e8218623207d07f658d8019001e35841c783c311423fbc3ad8fe10bc20ec46b1844107be150c2a4823b183a07f47f5815b096a0a3c4f6803f1fc51d6e00c800f0eb5228600c800f1ac222840ad81fd1fce1b1c5ef800502e22ffc7f448a1914235845f3cd3d27f22f9655c8be394e603d25efc6251fc12f2669e82af02d22e5e0df81b510d52c6e00c800f16361d6c7f04b1b801e00644508b1b071e0f0c1c4850d0a3207f47eb815b000e4db401f8fc71fc63f640ab855d0bb6208c052813105e23fba58dc00f00323fb43118fe6958b01ac1918682946f034400f48a18032003c4508fdc923b0e2c56248a1801e006431a48198d8e0e3486c46358c4e3f9a1e1c3c3003200540078fb887870f0c7ef800920dd0f0e008800b1f790a4e15c81d101e907f600c8a36836b34f41a68293044203d450c831303fa06d40d141fd8d1a0a4c1a68d3d044203d41898693062e2e5c50c8ad3062a0bd4113869705c608643d584c103561824305861f04d600043c583fb0c6a07f45cf83c30bc2138440c93292176346498a481987f6205c408800b20650f0e5cf8be285270d3469e822101ea0a0414986c9157209a40da8c65076a2f7a149c34d1a7a088407a82810d261a5c149826904da06d431c8c650bc20ed45e44293869a34f411080f50502060c34b82190f56182435f86c508260a4c3e285e90bd617342e385e110322f940da826700022c6c68484d903e60e141e183a5114222e45f1815b169a1e1492848a183da212c9bf8be7123a2e7c3c293152406228498f4be7a6fe24748a99243249236649254be59a7a088443780f497c748fc3c2930c97932b44136886f000a1e2c5e44bdf8d261a5c0c187b70d922ae453887bb04d200143c58b6d036a4e7c2f08ad117930fec8578bab8022462a177c5fb282d083e2f08af105dd0836120820f1a9208321f6c39f07da0eba5ccc50d171f12b45c6c4a90bc2358c2e28599164e0c321c9c60d0725129e18884a69713171423f830c970f172c2fc4b6b807e0bb25b3c33d035606a4168837c96c7187c44547ed8c8e1fb22a3cc1b0a8e14946054ae38c4a429245bc8b7246122c630c81ab0d0609c4458422b86ce0dcc11541fd8c0e0ff42008c870b361a640fe87bf0ede15ea325c6c3095612a42b48501061910a60ab84f31a8d073e0e78d490b8a10a41f9861702760f5c2a18867061908fe233864b047e2b8a35ac7b70c86242452d86b5190d2d8621091fa96b734840854ad595aa0ee46854ad595aa494a5acc62924212d3e34e8a8b0d312d369a1862326952c76312862923810986304826109592c662ba84aa8def182430382550ded2c5e53d86f109cd28e61a78a38961f094416880f4959b16cc3e4818706022b32585c25117da1a9a57dc7b70c861a6a423c647108d2b363ae8cd290bb229c42e821e95630bdc3be834904dd2a3e1e583ae95170d343e24a8786d61f12531c3f90c0e0e922dbc45915e2133426485b706191e4622c840107f21e44212841b0cd217841d7867f0a7a0c3252ac04b01aa3ee200fc01f184d247e16f80f48ccf14bc1c8891e8b93199c35b45af8b9205fa2c5c5af210e07ec91345878b16161c5dd85851779161e2c3858d1791162e2c885950b16366a170c2e10a9a4f3a51cc5d502f928c615781fc945b1684513c487061928865108a27157a03a45584a2781c603946424a2197d62a2c0738be2943f07e40fb90c0910f036c23d82c5110d1426361850909592866188833f01e915fe2bf837c942b1b146c7464b88ce192c47c4603837606f45688b65068a180a507c3a507ae1e1a501c6330c2e0c3c1b683f28dab132418642efa70a140c17743538c8a108c1a945898ec207c43d58219074506262c4818901b61b5426149fb8a92120418649f58a2617824dcc77d117523de2e68698838b071480f83b920411e0e8078783201923a62e585cd0d41052e8f591f309e247b2053c30701aa16540a58e930fb2029a185c30106160c1c66248cb832e2362441c4510619218e21883a490bf2f7c0bf44bf9b164a1495684bf22d92166126869c908f15b41ff48039096208409747d583ee429a0a4c14903f6) (ReplayFast.packedGroup 6 0x462a028c38d07120e2c028919f236a46ac87387e50886273a028c389077223fa026c38d070e012e2d0888e804f1844435874c804b012c30580b307060bfc18b802505be0944075858301e9009602580510a9215341c58387048e0e0c001803b004a094c065832300d10096028854d0a92012c01d80b30a8a17cc17f831707160e1c123860b070606ac00180670316054c093802500ea009c3a2804d0c92326203ac0050c2209aa013c2d50aaa1d340dd86cd005225fc498893f12a60b14013404d8a9215142a6800300ce054c0128127031600ec29f85270be60c5c30581ab071a0e1c30887450e921e945db87690e62155419e81bb01ea00a4116897f130a01344be405185fe0c5c025838b070e091c30580b3070606ac1c6838900060f5418383bf00a217a405887a50d9a037c01c806701b6065c0a98127004a02d403a8d44816b06f4014897f1262260449f8953057a009e01380b480eb01442f482ff062e02c43d287470f4e0cf4359817a809b24c4026807480530e1c1c480f30052071481a4029805200ac4964197832e2d7206dc039070e0e341df80db0316065e08982e08317000c03380390c1606ac1c3838902a6049c012830b06720e443c180291269036e001806700720e1c1c683bf0c1606ac1c48b5d1a8a06f40a9802506160ce407940258072182c0d589a3131e260c49980db004a251206fc04b016600143088c3704a601442f482ff062e02c43d287a7009618443a387bf02f60cf419f87310b960e8a058c0510b5a012c1c3838d077e0c1c1c483d505fe0e2c123860b01660e0c0d5860f0eaa1eec3b580df0f2e294435b8a5b03761f5c116837904a6172c3a880390e12065c058829b137502c601c81bb0c22182c307835d038e263c32c8983133624cc4e189bd060a0b0c0c584770a5202c20e3c52f038e0cd4239847b12690d762c685851391071e1c383891316071c4cb43358f921eb414a8929125e062c38a41979346269c4d289ad12d614bc239858d0529037e02580b3000a18443a982d504d5014618680510f321e6c3a983790d6d0146025800307060e2c1c38247061a16ac034838d077e02cc2ce830707120f5419a81971306261c4c2897d0616254c06f805120dd0cd60018069071a0e1c1c589a3134e26944c68957135614bc239839100a22e9472190b12166154c1ae419780960e1c1c683bf061a16ac2ce838907aa0e2c1238383032e264c4c78335132a255406f918d231e156c8cc419785fe0c342d5859d00960e3430580b3070606ac1c58197070e091c1c483d5077e1dfc17183e317360eec4df43e3871a0e1c1c5928525064a3c8b38d050ab6037c4b143c58c5a4c121dfc6ed0b461352123c5a7048d0eee4e4839113a90c1e1c180b30096182c16f82510d4e03ac3a8817b044a0c1c0df4383849a19bc35b433986160cd40cb89a70722269219ac99307222642185c98707222612183c2d50166012c30582510d6e05ec33782b301d50bfe02580050c2202cc136429b870e0e244c981c7130d049e01d895f137625244e289a7130e24dc0158a548167012c0028611063a0b6c05986ef024e1d4c2f98779053621ac15582fd8d6603d214dc71f0ed209ba14cc7c915b509de22e8a5a848f19b421a41c7832e03ca0c3c25103c105ee35b879f01e903ce0798783077e0eec94a40f3a01a4a1c0e3926e81b7065c7ed80f31766036c54040f381be03ca0b0d03502b641220a4c4730b1a199a026c04d0b1a11cc4438383158e226c3e485b9119101d66398abd190201d4511412785b61bbc3a640eb85be06ac0f040b18f920ce42dc887680eb0134443404b80ea012c36080b106e60de409387530be603ac3d44127809601d437588068163012c03a85c9100d012e03a86c5009602c4075c65b02c102c635b83730f45012e05980750e121b343a286eb0dda2fb4585861306d608b41b9824d048e094c32d8661034a05ec544868709661a2403582770f92012c0588cbb198e2df46378ce50672061c18382c3107502c62c3870901d60be4058812681d7161c5de8d35193e366c46c8a58816303ac05841279a5632246ad8ba111b22912075c7c9065e1d743da892328161f640938b7101d62e42058cc9d177234cc6ac82c3065e2b32025c06b0b0e069438482f9009602c414c83e30292291c6968d6517460a6c645414987c616cc3e4832f0eba229c491940b0fb2049c26180eb1725049e17f812702910a663a58051009a27fc4fe89f70eba065c95340b185fa02c419783391a2d02c63e487b5124602c43ec8ba91a5e35ac52580df05310bf65308bc31a7232946d9829b809a232a058c9270fd2502c235829b01d62dd451280b118f90a6e2358b951482344c058c05100e602c2075cbc705f9012e3e4870900962dfc66e8ccb18ea33d40c3832f0b7a1fcc17e404b8e1216cc025872105360f14075429b9452335c6678c6d197201cc19a81af10b903ae2d9832f0eba229c4918925118621942b383e3199231c465e8cd1058606bc14d404b8b661f24025832f0eba0f1445389231186159c2b283e319e61254678404b99b628a46628b7b19b214a423b830b0096037c07543c58b661d740938b7916d227e40c583c489872dd41f18b7284ef01ac2c386df0e4208ec26182f904ed130e6518bc1146a34da13bc27714be130c6664a5f94be))) (q (ReplayFast.packedGroup 6 0x41a0acc7310e56198c61f85cf0a7e0c320a6c009001605340b2862d115a01840ac8005030b4e7c8c4415989e60ea49b4881d02b105960a68009001a002c31288ad035a13cc449936900c2056c002800123224e7c0b2907723860d4c3ee82f10852351c8d5821921ce055445184ba82cb13cc1d49369103a45dc0acc7dd05e211b42af84291a8e08bc097875f02b2087c41582cc829b1894005915a8297005c00c889682930b440f040c7818e00da092c4830d4103a62e588f6818f0c342a080c7018a093c1c040e78f6e2db206bd161236215748dc40cb8c4e42aa055d2db0c4a4bd2025c14b00964b6c27992ec809713d427c92d28073090c57d40298ef6171c3ba40238d76185431f8613152602ac18c86bb0c2a1e5c37e82db0c7e0e2c1c48387071a00a401c802309c2012c12682030cf6071404685370ea102362f985fb086d012e16d86bb01ea129c1a187730e621d442f98b30807318fc3bd87750b8e15e42f986ac805303a42438b5e80471aec3cb8a930c2a1bf416d80ab071a0e241c583190c7e008c1a08385065a082c07a824b049a095401c867b0c02032c2ea886d0a7e0492011c6bb0f2e2a4c30a86fd05b602ac18c863f0c921b343aa819d27da008c0a6867b0096093407a84a714320c9c1a180290c022d7411b80390e120384248806d01ce035c0c2808d13ce270c0b289cc811b170404687ae81cf276c4d78973133a261c2e081af0462217206bc0dd12a2256c4b2895d0a5e11cc14a402b8c4e4912014c0050d7618543cb86fd0d9a040c073814913a6258406b894a80470b6c0ce93ed071a00141c3838b063223440e2877300460d0c0dd838504aa092c01c86010206039c0158028838b166c2bc85ed086d067617b820a830b25cc4bd897112de0596297839104ed05264ba89c713ba274c4de89df030a17043e5814880470d3401140ab8d761e5c31f8395048e0e2c1c680ab019617540b2877b1b2215e20b2c0ab072a091c1c5838d01960d3c31f86150f2e19f435d86fd15260b6c12940cb8ee6166c74d40ab8d7618543cb86fd072a18fc33e8489048e0e241c68165000a2a4c0ce80cb04aa1dd41a480aa833b18fc3cb86bb021604142a6819d0eea1acc253419d8e3e35120b2c53f01e61dcc092c71d07b503ce2cd85c30619032e35d86150f2e1bf412380cb01cf0e341c485210a7e362438e87728197039c06540e98a920f52065c247071a0e2c1ca80cb0b3615e2065c63f0c2a1e5c33e86bb0dfa2a4c16d827281571acc0c3402b933e26c40d7898880530e241c3803507b2032c51080ab0056251449e894d0052049456a402b87120e1c1ec819d005603cc0e2902681cf18543cb86bb0dfa2a4c16d85eb0f761cc43a840ab8156059407480e714ed09de2c784c7151a1e32139c7731a360d0c129c31105f9091e30a8a9a845b1374157844e838f1edc61441978b86148c2f9857c83170e2415886c50726184a0c4c2b3054603d20c3c27f050603d20bdc4210c2e0fcc2a183a482a71b0c25641278abe2a54594410988da0bc440140838f2a020c8f440b585b23442041d1ef016a187c065882d15f20dec8f7842f0212188c8f983cf150a020c5ee41098c3e2be441683cb000e4f2c02a890f1a2200da075c03f0bc6001a06fc0f5076a076c0d140db880e0baa065d1ef071202d631291ea81671ff4574926e815317b43228276812b00f405b8860811310ec0d5407581261b4404a405d871a1b0c6c7404d8002186c39b4027a27e01748a5402585be094435b8027009a01d429f80250e9a02245c580a8816305fc08440a984a20b7c0c3861901d5022631e825105be1c6438f868d1b26019a012c025004e094435b80750a8a094435b86150ffd01d616f86a705961d42026c2510d6e19ac0138025009a1ffc3708d8e80cf06fc0f0405d89e2450a028c57b07f1013612886b70cd6009c31e82df1d661d32025c04b009a163c2c88bbe809b012c5dd85971b39012e2c685930b2a2f2a013c2510d6e0b7c012838b0c1618441c6804b0ce2013438282790e9a1d4c13d80670be617ac293853f004e15e437387090c161844382838d070e19242c3808900a22edc02e89df1386279c4d689cd13c6253c3e5847303110176002800301660174453829912462a5c03a8273138211cc4e54075934611cc4d2405d864e0cbc19d837d12d901460028003137627144ec89db13aa2f3c23987570529013612886b700960e1c1c482df0a8a2e740548751009a17a403a8051056a0adc02e405185be1d4411b80b10bb207940288036816716cc2e089768163001416f861106fa09b2044c347070a078415b817c80cf0b7c38f868d0f8206fc02ec385030d014616f875107120e2c31e805103c2079c016805d0112082c23487c1044a1a8202ec2df03c21d4434580c680a3001400f404d84a2012c35b86710a8a0e241c38b9d071a2d0a025c38d070e184430582510d6e18f40128683009a0144025870480a30b7c30581ab03ce03ac1c38611071609e43a6875304f600dc5f585f317a203d402e8324809b0b7c30581ab03ce007407583870c220e241c5858301ea0bec18a804d0e0a09e43a9827b006e17cc5e8804501120bbc02889451346256c32689ba80a3182c3088705071a0e1c0288067002e12fa033c9a712be03544a44051870e0e2402891910c4a) (q (ReplayFast.packedGroup 6 0xd4e1a9800106ba005c1fb915686bb0d4c1ae88c686f7002c803435d86ba0d4c019800d002e3f641e58bdd075e1384220882722c6189c3119151014a45821aec35301a2005c8ac435386a603445f4835300660d7422083af07961d3a1aec35d07220d4c0688033002e00347f283cb156a43941bd821d043245fc0df82af13c10d764228353802e00cc000800d07760f2c5ee83af09c211041ae83f706a50d76019800d07760f2c1d78441072223541ae82ef156a438c1bd821d043245f40df82af0c4646c21ddc39103f23f9c1778fe3064a189c3118fef1fba02947f643918066185c00b915d0f620e441e5800d1fd10e46019861705de23548d6438187962ad21bdc9190fea36ba1aec00107ee23d21a9d1ab11a6456a19cc3c907d10cbe39c94390ba6178213cc2dd158102c630485191122282440d873104f21f0405842e1879623520d8c55d0fdd0366217839e810f287492e403381a200cc043407b8abe2332019c627006501d62ae88ab115a501c40e889307722a4425d40338362033403d803300ea0cbc1fd806100024b048f4922f07ee4b0c2ae80b30c3a4b2c46688ab115a0cb4a03881d0882326c1dc407d94f2208c2ed407b80660fec19c403387f60b8401980d900fa01ec3b2407d86a601ee15781bf043206f4609807d00ea0cbc06686090d2e2e2c39583ad18460adc427803704d2026c171807b0fea07c21a9c1b107f61164311924b262615741968017251a187499541ff831206f206cc3fb00c207fc03083fb01b2086498183fb00c206c41c0835d002e2c1c94084f500fa4c2a06cc3fb00c206c400590311a9a0362185c6070d4223a43938b6c85c31104019c033043206fc15780cd0c0e0b842f088e916d90b861fd806102c3188c985403380ea0cbc185803301c20fec0b088ab115a501c40e83910bc20b8427081b106a60dec1dcc15701da034c096437b87f6209403e837a86a7153c1a98b9e872306c41c0c8ad26d20fec030800b002e40c494081d503da06f40f98c6482c303841fd80610c0e00040b084e109ea178498583910802153c1c0439187f6018498080a5261a156c1c0c1b1119a0d720b0c3fb00c2181c000849d0a9e10045cf835302c248fa1a9c3af0bc214f41a98b6d0cca1044385435da612187406cc017250100ce1fd806101b200cc0ffc0cd23ed00ce1fd82e123f200cc311931281b30c2c1fd81ff01b20d74019837b8c46492a1aec30b03fe0fec8e843538bda17342e185330e1507fe1fd8061019a47dc0ff9201014a480c19aca070fb90c2e1fd870100fa1d9203ac1b100ea018418583fb066a4a046e9800b20610c2e490807480fb34f430e8609055e2e5a03ac30b07f601d406892c480eb0c2c1fd922f06160fec19a926f00fa1864964806125822dbc96688f908ce119440d84e100ea2aac51d433b956a119c45f40d987f6018491f4075875e178403a86e90a7a297203ec0d900fa0fec19d40d987f6018498080d925024c1406685570c4e2e0206cc1b1032a01b406c814a8677021c490862725850ce631392c4865f0fec043832f07f6034488b833521f2021c87880612226182400083f7222a176c31187e31792447219ac01703610cbe3139106865b2c044664325940e11b2191c55d119906c61fd80610002462c0d883f7231906c61fd832307f601848c581b12332454c40885db0fc607fc8cb82af15d906c61fd915307c2204406881ff232e01848c58325065a45e418282e30bb61f8c0d881f0865b0fec0ff80a5232d0c961fd806123160c942209153102215741f080d103fe465c18283fb00c2462c2f084e103fe465c4fa9153019a138c408800105c6231415d90df0132086468e81f0864b0fec8a988110aba0f8406884e303fe465c030918b0c0e12ec44a881f0f6e0c14171938f14f2086447d90de860b18243038304864745e4185c627010d0c1e311919083ff188c04341618aba4c02043c3fb00c24c14068924523224c5c0438017001600449438161216a187499184b903fe446403e88e526220bf62018a7483ff0fec06893172322005c943861d264612e400890b5010e491406691fd00c24c14000815703fe0fdc98841ff8bb629d43fb8823122d021e1fd82fd248a0bc4993919105c61824043826903fe4b1ca00829d002e004494383b5216907fe30482fd05c60fec8c880d1248a021c13482f1264e4c5c06691fd00c24c140d68017001600449438161216a18740ff9323089212e45a59119113e236c10e815718010c1644887b7120605b2043c1a1010d0bf61fd82fd10e10bfe2ae938c85fb0fec92283fb00c24c1400083f7262203348fe855d0bb6208c3f18a79026244640aa846711650bbe00083f685c30ebc30380010bc210041bf83fc80eb00042f0841700e90b562b4830c859b1bfc38285451a890b2e358826e81fb0d1c07e42c58b961f42161c26d16ce30b215ecbdd079604ec5c383ae827704ec57842b78de22fc2151cbaf00450a4e168829285371b2c2a342998c8e1e4214ac2af17e909fe30f85f084ef187423e419d833a4fca139c6c91561094e69e86d2849b0cfc268424b8c3e1282075c38b01d5091e3638b18846f00143c5423187162bda10fc6430cfd082e2408bee84070c5c62741e18b362e220e2c543145906be247803111d5067630f83d716062bd20b2c0cd055a) (ReplayFast.packedGroup 6 0x83622c83af147a18241c5820d17fe22fc2078319095a0ee400c862320ed12b60088015060d129e311932286330c6400a8011232d0c6683e801921710a663119316841b28f43048459075e244429e83f705de191431082990ae60fc42b6830d091a177c34e820d06322f6a251d36903d9125624a926489434c7431592c4892b18ac91a44918c4e4122247c62720691226313932488fb189c98b447b875e178428a8a2688cb116432280e90b8e2c4a22ed3b110b2084a22bc1d103a603d2187c1d103a61874209828901e9063e020842102f60c3c1d28867031e1362223d24b07eb188c92243d9a81a30841d0420f8492247a0c4ca730762178444883890c3a1ae4357820f0d22062439482890e8a27ec55487a109a61c12176c0d105d90eee30386c905ee06dc0c183490dee2b3a065c0cb07e90e461c8812906ae192403f82af08b6186c1dd8b5302520abc1ec801720f90f6609483570c9201fc157839108b6186c31183bb86ae0f6486943b98c4642d21c8c12906ae192403f82af0776006c5a9407f82520a740f180330c1210ec6a681d500fe0e4414085ff0a950e46569894704d90d5e1ab83910772111a227c0330c1209bc135876f17e21caa1dcc60b0c12181c6c983570772423c1ab82b7089e42721dcc45706af006c2328617077211ec15b845c8197188c06540af86ae02ba23dc3b908ca188c30b801b217110de23f843688ef00cc304847384da09bc5c282cf06ce0a2a235c56f0ad21b5411d44658772111e3138447214d117e3ce8c3c88b7116c85a445d8c4e427a22dc6232171115e313839082ff0da40bf443b806610ea03fcd4d03aa01fa227c6230721111e15b862321ad105e0c381b080ff00ec01a807f048a13a2206c0d106ce0dcc17a8643033110160b6853705ea21421ddc3bb107e42d21fdc63907f5100630380f5181e08840dd8b0f18190fee2e885e087eb429431590d487d30ac4058439980660e621ecc6490d9a18841ddc61f10b642621dcc39121a2185c00d90b48733143413043918c16182430390d11b2642620f1c2ad0251044e305860902260ac40f142cb859609aa16bc02d02050b4616882d709810d660ec81ba86af00cc30482d305b209aa191c06300ca07cc5f0431fa52a186499e42b7855e04a609480330c120d5c61d826a841f111c0df41e38f6e0ba440382b70e5506c65ed8a7b053a03d20ccc6c904de1dec136831d059e03d207bc0330002108c9c28b55033203dc4168b27078e116c22b84fb06190666019835907ea083a03ac03300024e145aa8de1097a150c22f830c80c3132c28084a4806701840d880330c3e066403a80cd23b906c600083f7036201d40cc80330c3e1f34213890111aa0f2c066800b1fe106c603a81990066187c5054075833201d4019861f063e00041fb916b229e45bc9ad81b10c46189c425917522ca0abc0528aed22ed01d618f81990066186c30f807501a248a4912922309720c8c910800b1ffa0f2c1d784410c46189c4f6922b243602949164079879213fc1d84075833201d406880330c3e01e487f831f0c3e4aa4490862724e901e6019861f033201d4068832303c60c7c0ab807908820ebc1e583538016404a03cc0330c3e066406892a900f2188c9578353014a0c1493a82e30e350d4e95887b90f020bc49d4432385de0c7a0f1c19907f6034443a4075863e00041fb831f033200cc30f8075254223541e5800b202901d603a831f033200cc30f881511aa189c1e5810d8016402a03ac31f0066187c20a831f033200cc30f807521fa23541e5800b1f9101d60cc80330c36187c03a810d0022426a03ac31f033200cc30d861f00ea12e4951800b05c2406203ac157063e03841978033092604ec0cc861b0c3e000408692a30aba01d427083b10bc22f741cb83c9073210140f18c5080eb157418f8075092d043624981990066187c086855d173602949dd410d863e0664019861f119a22ac4569407103a002c1dc807502190c7e03c81990066186c30b861f00c2182494c929522d2034490f92930972189c938831f252215741918a75115622b420686230d564e2c40e9093253643ec53c8c13055e055c48b82e30c610c7e019861f00c206648b4831f0066187c03081990002181c30d9299252a45a490f80d12526189c93883ff07fa153c22088cd1156188c355938b253643ec15781eb1b5d0c7e0cc80330c3e01842118011212504362708bdd2021026e4f7927480f300cc0cc861f00f20fec43940798066185c1fd81990c3e018494b80792206128c20a889880f300cc30b81990c3e018494b83fb1102033406891e510d219e40ab800b063e0f2c5ee83af09c2110458388ab2716501c03c80ed0136043404241998066185c03083530332005c8d0419986a600cc30d80610332005c8d1419987220f640fc83bb00da0d4c019861700c218243038017161245548bd8157001a3f84388892b033209c41f482af0c4646921f4c1bd0a6a09a40ec82f506fa0c5c8d383e38f022fe20ccc3bb00da00cc30b83d900c20d4c00b917b0c0e0e440fc871112560f8c0df81bd0432070448c938303310f8e030835322aa0eec58481570066186c14e82af04ae1d348d2873518210f661a98061077f189c32a43bb8722188c313835300c2005c870917b0d1646921c8c35300c219521aec45d0619))))) (q (q (q (ReplayFast.packedGroup 6 0xb0461780c514c502f61e880bd006d023e30d86bd011e169c19443b989fe143c28383cb01b20c340618c2301090ede215819a81b3133406c439d8d6e294441a42cf88a200cc1dd8355036e060c5c28c0f059e03d441b8ab90c410d5622886430ede1a6424683ae85df0f1c1ce847f15e102fe05f809685ab0f4418642c1883e30e2106c2f10fba077e46b8a7882571494605811c81df010460b40a985e20d52028c18102b101263228459041a01441d78bfd0bc21454054848d00922b845438a5a8093116402885e10a0a14541d78bfd0152123418684e1009208343228425183a077c160820d009201445fe84590bc2141428a83af015212341868645084a30740ef84e1081e005400c8831038a41a2028c40f00a1032e8c8862722f1027686f800b1f9901ce24e896701dd0146024820d08b21914065805107f20ebc488853d09c201cc04e812b0a260b06160932d0c464c9a160c1c5088d0276024864508b208340658051122201cc1fc83af090e124c177838b087e17a45b6809d05aa2db204ec64509c20e2c54286b914b61eac31c809d05820d5485d8013251d0d562af881685834224009921c813b0b8c137407388b224441d7864507f2108404e40518092124c10684590c8a0b0403983ef0c36219c48885c30bf20d5402840738582153c06580490926083422c864507160ebc488853d09c2170c28f8a8500e62092160c9110a9e032c024820d08b2191427082c1151e0edc039c07310610ede844801122a50b060248493041a170c2bd85990bea191422c865307e20bbc1c583c316ee283c30482c086ff189c88c4311802a003c7db430b8c3a222a065c0cb002a006483440cb88b2083432280491222138406581c58abe01ca065c38f106101ce1788bcd102e22b43d593690fce1a82024c4590196342401f804900e6071400a8a7c838b11640658d09075e244429e864507f2121c01f804900e60e3c10683df038a075444581bd0c3218e43c340cb809201cc1c7820d08b219142a783f7007e0fc41d789110b8614f42bd85f50b3a0c2c188861907be1a0c44581f306fe125406593530c464d52065c2f108da212c4108b3901964e048dc437f86160c4430c823086230c2c22c83f7007e19141c58311150a18740548b3f076d0c46185820d07ee01cc48885c30af617d422c803f0c8a0c441bf8b3f076e1e1c5438ae0876f069c437845c86ff083403989110b8615ec2fa845905de19141c58bfd05ab0b543048787058318e41604311841a01cc48885c308b20bbc322838b0d3202a431c872317fa0b0610882c086170fdc0248073007e071216aca5b0e46184a160c3af0a7a2db475981c70c720b0434c41c78d8a09bc13581c70c5e1caa160c29f0aaa0c2a108c26f062209aa0e2c01b140103a60748627157d03a651f92e88153083422c86450d3a1a642328a8a80930124039c0a908b201cc1d785ed041a11643228487091a0ff434e86990db21434545407380e62d1a062c56f05a901ce22c856f0ad20c3427f85e08093083422c864500e60ff41fc803f0a9e24442e180510b3201240ef931f2166490c178918f038a4e02024c4590c8a01cc1fc820d07fa24442e180510b3217d42a7803f00922ff40629319263e42cc92181fb05e207bc42588212702463a062c4590c8a0fe448885c3075e08345078a8b0f8a1a741b58aca80931164322807307f2083448885c300a2166402491fb151e27947fb800d23c101ce48880c50092116403991fb013a0eba039c0c50806083422c8645075e2ff428a840f090e027498c931f2166490c0fd82f100e5031602484590c9210941dc85e10a0a11ea024c4590bc201240628211084211646a490b308361914160812b01d2144c33483af09420f7c445801325090b0629e8b1e84230124062820d08b2191416083f90a9e24442e180510b32077c9219117263e055c1788131038b207c4108849121a1622062c20d08b219141d789110a7a1434283812b07f215a4062830c8257109420d830c8153116432283af1222141c24f81c507f1012602480a90b6e11641d783f712220fb404e83a48153083422c864501520ff41fc803f0ade15a41d789110a7a143418c80c5891a2d3a054c91108b20ebc283837f038a2d1a039c1ef10863a3452d8a8b0d45012610684590582116c02480731a1200fc1d78911013a490c88b931f2166055c17881fb03de212c410812b026a463a04ec3550b9a02a2039c459076e012622d820d08b2191416083fd07f200fc2a780492486445c98f90b302ae0bc40fd87de8093116432283f9041a0ff448885c300a216742cc859f0bea03845b682c10a5a00fc5478b77141e2794062861b0e3a084402490511fa240147e0904d02ae07ec1f14049809200248314049842201240ab92672116498c2c5809d0f0228ca024c4ad00e6285c6208b57188e311402486cf219912b65f98bf717f22844367809d219901ce3278651189a286c631807314a2301a22dc4590c8a4c646f090cb151e002482543b996c248321cbc62723210836322838b081e08343f688f3072e0ee400d885520d50ee6322838b11e61fb40a5439788b20ebc1c5820d1676191435d8613117e103c47987ed10aa116a183c307232d0c66186843f0b860fe2106c459075e244429e8645147a08341f783970c2e296c1fc87bb0c6d) (q (ReplayFast.packedGroup 6 0x654050448fa036002c8ba4475a06a002c8c840e78c8623e435088e901cd0fb636483ec80cb1694032445388a62bc2227cb5120f9028631686270142005c0198c69233d0e060198a4c82df02f418640a182de189c050862d002e0e045a8919e8703003400990bf07023f0a0b7c6270c5a028400d816f16a24c12057c627015d0efe2ae80808773188c998437f8036005c8c64305802e00347f142978b42135a111c22301e9028601f80a1010109868c8919f05663f9a050c0a104c218b414b800d003602840198627223e0dfc88c42e1a66e4c5c1599048852f005c0508033052e31a48ce42978c4e00fc05082e1002e20cc0ab830509ea0a5c4b3890486ff0acc7e94305814200cc002880718d24d02170c62d0036005c00682e10c5646c2170c0332336463422d8fe284c300cc40c418d8066293a0b1cfd50c463f4a095c6c705e6143c2b884a9083606346c383690b5d02860508304824b190c3db812515f5028631683bf007e02841c68007008606b4170816702c61604130812b077208e2170c01700360e5a0b0c161260902be31592108143028448d80a1015e003462d40af814200fc00d837f035a11d41708364814318b4057800d0e4a124400b803f0c56467405091b8815f18b405742e9856a0ba2208c48308d10d763db86c10c8605b419dc7750b3a1ea2057c03f09b202bc1df80a1060b0034169c0170c6902be26c803f015e15743db800d003606b419d838918d20b4c3108b1712121bdc220870d05c61292169c55d035a08742478b3b18d21edc36483cf060a0b4c20882e3089e4e3c22089088677006c1ae40af801a006c01f84e90e1e29bc050c387100e044c321833b079e2f7418282f705ea02bc0e380a1161e2bea274c03f06d9136626c800d09d218ac25e82e10a0f189c82b450588062bfa274c01b09bb18ac24444d9807e134e3158b3285fb20b417e8af887db2b3c13642fd895e0bf2151c6bb05450db6313931085ab0db45aa403f8c5a00fa089c113100d00fe01f80490ff500fe3168049007d05be00d8013216903be9fa812e80eb108c0778074807f00345a4801b09a600fc323835d084605bc423857305aa0fb448e44d58f6e2422269c0130c4e42fa25ec62b164912ee00d870086bb189c98242d1873613341ae416381a2059c57c83cb09920a6c0b1823905a22a9a1ecc2af037a09ec1ec43f588760aca173c617056502061fa84bb09b2135404082e709a613a41578087111213742798a67104e110c25e44d387ea0204173822d09a513ee21888e487eb02041fa82ef05cd13c616986910c250bbe11682ee89d31e4c8e944dd802e455225dc4bb0101136626a808107ea0b9c04391cf055e0294916822d24460bbc90f84f3104e222422190ee89ab020426782e689a7204c92844cf819a121a040c4cf010113460059008899f2a8431188c688a313d46a9415f8d960ca2040d22b002e458201dc0d108a2103c03c838707964e4c29283af006e00ec12780810772057a265c07901a2103c41b8c2f06ed131e8b0862322b5130e11b848687eb0fd441244bd8c4a43ca1fac4bd02b60fd424382e6897f28bc59f8ab6897b12f4921801b244512f61fa822d05cd12ee05282e6896700cc4034425819a1b24156842514e10fd61fa924b003648aa1fac3f500362a821e6c0c3079912b63148800876707bc6d185e485cf0b9c90d801722a10b9e31382e686770e1c30d86ae85cf231c91240af815e08e2030c6c30be617ac2be80608563171c16942a58d8a10ac11d4119819a04620b8c17107a5062e19d8c68823314641588c19031502c628c811901620b9c15283b28957189c3169252894b08749c7449587322062194c3870c2e363a159cbdd07961dc41d7408f811e07820a7c2d5029d09fe2708d52831304a43f84107820627cc08340878e0e021c15781890e0e0ca4043827f03a6497431283ad249d09fe0de870683131c1c24a8329010e2d8c30f86b91532129415984ab08ae4974144862504fe493c37f8721031112ae38383290c061252252c7070652125454c828505ca06fc19f824a894318f439e43ad837e1b140da8b208653497404384950e0e0eb4249832905df0abc3628387056e06f460982bd1d66079c1b88c3b05be0bbc134449595e6490220bd3f9082d12360ad84878d8a0abc165447b8712363a232c1730121116e1e5813b876204ec28985f887d314641f4818a875b116c44e924e84071b2c30e8285184e060c166833d04061dac3cf82f886531894927404d871a01349c942ef8e561db461441e1875a0ca403c81e10bc1023e286850709fe186c267808f05de0c3222dd25b01a21b2c92e8b991439116606886cb0a1e2e3417944518d96310a226c50d081d112e2a88d28887f13045b3818287a71b0c5cc42d587a60b52215c7b705ce151416944258d6209aa0b1c163006d075e06081d70069107e241869a8837217c08243fda7560512169c7290dc61cc208dc12102360b4c1fe43f98d86192c2b784aa86bb19141fc844d06b9051e18b81468643185c320832082eb033c28581750319103e36580d1171d0ff6067938887ef150c29e823a87e317a42f584d887db00cc1d040c58c8a0ff41ff844d01890f8e1e48b27073d0f4609a8108875b133c35e84a485830f4428384ff0582112c1d68c2f073d0f46578850709fe) (ReplayFast.packedGroup 6 0x425a013cb110606089c4448081055a0a9c01380950c52005c009907c80e7005c8e6402791120ab411381d70aba0a34314807307a613cc00b802687a70bc42ae88d3147624140548441115a1eac36b83a307bd01ce82f91cd00e648620ebc62903ad0f368b591df00e64044008809521290eee314934c876f18a49aa43af8c5218949a743538b3615da18ac35322d901ce279807286071aac31492b6859f287c16741f783ee0f42167d1a1218249549a381350abe04220a9c6d71159033e067815285270a4c80e42c58e823fc2086c10d22c90b065a388df06050a6618a82f882a714440a94293801645da065c0cb04dd078631492be831f00040c78a02821f0bc40934105853e30b2080d0490c46413a05ac3cb000e2f7405a83ae81cf0e2408740b58b962c342fd80b4818f2c8c30e861925f102d62a085f3018d023e23380e680f3059c551405385324c72003c459000d003e00d8015211d001e0038913001e034436580530c3e1814003845309222e3a029c0b5001e0344365800700f2023c229810118620dd4082400f80a60344003838926da003c00380d1071207849b6805301e60a4c2448019002a113a149d2cd002a42aa101c6272381078628a80538c56014a08dd17d0016408a029c11b03fa014a08dc053000e03441c4811b26da03cc1dd41c18ac20bc49c0411b8c56046a029c05316dd046e05a8b6f00362f6205ac415000d01860ed81a680a713f4003403b953e4f241a38730800f012401d80610c3e046c02986cb01a210fc30280b5000e07040f081d7a08e002c8d841c18076018430f80d10d9610fc14081c1059d0186030844d058105c600c801520e5018601d80530712075c03092c325ca1b0c629817080c3080c0eb803b00a6018498980192361080e0eb803b00a60e2436384951032190c5ff92e500661c44101417182e24b8a0ebc05314fe00ec029829303fa222c0eb807e840734f45f2403b809200ec10181e10583014c269403b8406014c160803b058a49ca01dc2030582014c1db81e125ca312c01d800d208d0b061f782c108d60c0a1dbc3b700a629fa1dbc203189600ec02983048407012410142bb8c4e4c9a101c0530576080c22692a48407080c162c22d1e390aee02982c5057603441e98b34859f014c311862b25c10b16029822d0576006c98942bb80a6006c14942b9a6260a4e3119310840718ac93941c18596180c153845680a7014c1f08043272903ce03f888a80a70344365805301e6187c30281c10922103a0e0c3c7076d03ce06886cb00a6013408d84cb089a03cc082810081e7014c1f0844d01a21b2c20782cb07f620dc03c8c31092203cc1cf82c5141d041615c80ca820303443658472819709ac108828b06d20be2029c05301a207f43a1809d003e070427881010952189c43f80ca82031d0c06886cb081e0b2c69e84e1051a0a9c5f2850d0a1603662b082f1057502be10e82030101014e06c845900a603441e9810103ae0414057848a820b0a4c16784d900320412149c293088d0b3e1678019079a461c23b91cc879b18ac1ddc0190c464602167cb6f259a11dc996423b8606112c11d42938032131a0ebc0d10d96103c1658d3d03aa353415380fb076a068c01a82810bfd040606883d30a2a0f34068851907a614541f0808100a61b2c20782cb09c20a34311810105e22fec26d911882034c9c00d92b880a703441e98389051e1b2c0eb840d003e2ae40808c6918a60b3c1dd829b00a609f40cf891501e9014e135829300a6068a206c0d107a614541e6c62b0165075e06886cb081e0b2c21293f909fe0a7429281d701ea10341e683748a4f41b40048fdc8a4742d400891908a33146400d80192271145628a801b003245d228cd1db002e44f228ad28d002e465a289d26f0026427a287d0390016465a283c62b0a0d14360fe90010016454a285c1fd2076002c8cc44f183fa3fd4005913c895307f480f800b22f10786361850d0712078425483d289d307f480f8009213d052e42a814b07d241ba11acaeb04690c46188906100123f3226fc6232201136688e86232231122e3ca91e888ef158410e820c801f003c81c80151f89003e004800f2171118e3118ff8846b08d493742f381020864101c561041903661e58079075e0364231412b8c46416208dc50f0f66046a082c5dd21d5040608080d10d8e143c09582f3020a08ec2b582031806137a20dc1a9185606aa003c389079620b404280070916015469f41c181a21b2c287823b09de150c32b41b3838206ca15cc33d05720dc417c417f8c4e18ac9ab41678c562aca08dc0cf0a1e059c03c841b023605fc09043dfa0b6002c8e243b181460afc1bbc28108ad0d6607a822106b10d563119196859f11641c4939f01a21b2c5a3837706aa0b3c5ff84768733089422b40618a1a358c1d8839911161364047806107bd136636183890732184c28683b11a1a1a4434a872904f606ea25ec61f056512ee31192cc8257033c0b3812a895300cc2f0833909e110ae220882e8407034410143ad855e0eb2168c4c905a104ee019813a86431b04215418987120622139c42106410666139819885871b14161418f8c2e063a252c195097502760fe809c80ff186403f4491899230ba0d8d3f903610a6e068829a890318b425e43e98036213208cc11907d10b1624082c48143))) (q (ReplayFast.packedGroup 6 0x1cc0148047045a4a12023c02900e62564033402980e600a4023848d21f1011e0528077008e13cc246928f02c61b949414067855e1b14108826f014a0be41b4836b044a019c2fe4077814a0abc023848d25024a3c02481bf05e64a0a023c4cf091a476a014c0730052441403984de8053145431480730926041c01480470102188c03b82ad23c501de0df8219252a4ae419a92a0808f01cc0838081005204dc5cd805501c213d40ab849d115622b49c59407103a03c40768a79025a0a34148830102620cbc0df8c57043236bc03b8441008e0084556846f0bd219cc6284029831a4fe421286430d92041c02a807301024f2408082cb053a0d641b982f517b6105c0cc831d063611246c580290af217cc28f812309ea1462080c4251586020432184f502ae1a940c4828d03fa03c40809282820f01cc0248c4880ab01cc27b810700e601541d7929a8263487c095929c820f01540398c4880ab01cc55d8073020e0154247410780aa01cc08382c50092020427a815702560a4c364818d05960a34078880d0bb630ca080c80d0bb501ce039822d00e6040400384ea820301cc116813100e608b403981011896001c18a410180e608b40398101000e005c8d24101803601cc08086cb000e1c24311830506524c12080c07302020f8409f808103f2005c0a0856108da0bc40ef4141800e469a080c073000e0ee4365814101a2004c080800d002e001c7f0413f803604fc3658007002e050c8c58329234104fe384813f000e0ee209fc6431032312c06880070aea091c5b5884105a20b0460a853b0bd217b43dd8533063102d63478adc80e7006c03980b5027e0b3c2528486827f02d433a8165016a01cc09f801706fe1054271848682570bc40954165827e01cc0b1c6450d8a130a09fc0b5081a01ca05ac0730cee005c1c380b50c2e285458e40b5816a005c09886c5055e121c60981290a6a06fc0de8237043208940ec8693171621ac27081870bee0c5c38284af0932189445691bd26d22462098c017163902d600687e1001a2c6c0068131099e029405a86f508861e3c27988270c4a4162098c00d114102661eb83a102f61f4c139407380e60262095c4f510a5026600b812b055e4674052812922aa469c118919b11720262095c0170ac64692039c0730256012400b80a5231e0dfc8cc855b01320202095c01700e60c1a080c91d072101ce00682ef00aa058c1778055001a087c039810080fb188c8244055857a078c02a407380920bbc006807300fa2a7406682ad044206f40f3827918760a840b2813f04cd01f62318ffa80e70034039812b20be156c04082f100f904ae27a812b1aa6156c456881d0102055c178813080e70034039421f80920bbc006821f076e1b240e1862320a605e482240b5855e04a41184055816a0f2c15e8bdd08762c341f1854100aa021210fc8370d92070c1ce821f031a0b2c14e93f90c86109402483cb06b22c341b982f50be615e40cc4107819a0ab408341c58882071220ac7590101103e2798bcc881b18a431293248817158417883b287ff0bc42af83b2820f06fc0838279024217ac2a08b5a835f06bc56243fb983e2c521efc61710c50b4640c857505a2091a16ac0330002378421182d507fd0c5618a9206879b15840fb43b7802e00347f643af8c52189495b4305a67a188c9a242998ac20f7a13fc00704bf0ebc59740fd81fa2c42013c415004d02e605c85a8804f009c0c6827f04be009c14c86c90652121c2b1801b26150a66013827f090e097c182801b00260a62182cb110c464cf40bc933084ff009c0c6827e8607190c34d845f161d09fe013825f084a089c9fc8629090e006c0098017001a09fc81c8095217109fe24389b320f9097e013825f031a121c0eb425f804e029418141eb806613942ae850480e7411c3119044804f105401380fd1112089c12f82a7055e009c066852100e602040f582f104fe004c00b800d20ea02547f2427f826e4a4c2138b9b255e13e46b641eb80e64ac400b91ba83c315845218403078101ce20a807281330abc0f5827e80e70fec01380cd00e622e404081e1044e222415382af060a075c1db800d013213d482191a5012a07dc86143b7802e2c22182d29d002e469a13fc7dd0f0a212c3d5937f04fe2e2a0f0c02707f601cc04088b9019a4a4499a919b03ee089c44482a7076d01ce1fd8027026e033403981e10ab62224040825f055e148418284f305e235b2182c0270c4a033444482af16b1078603983fb004e033400080870abe07841138889054e21840098017060a02dc83941e1804e0fec066822711120a3415383cc80e7078444482af0c5201ca0f0c889055e07821f3c8c107cd0f0600082f108da0f0409743fb81fa009a1f7cb2904ea11b207ec227111211843228de30fae03f21efc42b0b110f4e312840a859f18a498e4027882a121c01382cf0777302499c42cf804e2c440eb82271112020445c82ad002e46948d3919b227e13d404cc2f11aa628ec46980a91a8e22b436b84410f5605541d18099007a0b3a1dbd0bd0016025481e43158c46481214cd0c313664c2a0ebcc352535009e2438b11004e020409b81d707760f4c1db82f10ac20a64314831487a718a4006904e862b46e40fb90ce85334db401e80b7136e0c8c2c1829883af45b41138889062a0ab415380950022) (q (ReplayFast.packedGroup 6 0x6244f8862d00662ae43648195035a04f40b8818b04d6135422088e702b9044e316862700562ae436481b3035a137498b930502260d740b8818b23fa0b8c13584d522324914220821d05fd037e07a80df03b6068c126813a82e309f40b84189805606246348480831300ac316862718d2201c06e838703cd04c617b8643026105c61ae82551b59057600c915a828317ec08e409b831e007a015c02b0092037400c802b0136220c0a0414584b6095c1a8409b8056012406e86270c5a0ac202cc61902f500c6362847a805700c40d98059028a0db4015809b2351051602c80310056051404d81b312150516142861d0366463c8cc855b0356454c0f982f108da0fbc42484af110a051204dc15b003d00ae00c8059050a187401881b3013606ac5cf81f305760194015414588661d7a04dc1b3006211f202cc09b00b2294a080c0192355026e0e680598136016400c81010c4e46fa080c0190c4e470c00c8627096a156c06d8145115a46f4139915a80b30574080809b00620e5c0c48627264e189c2ad81d7115a4da4449805910fe1374922811905e221ec1398b4b0dae446a0aec15d02e205740e6c03106d90576080809b0062057400c81e5096a0e2443e907f0ab6036c315835720f2285483e415d806205720c4c627264505763138522820300c40a0801901bb18b43ed409b806206cc4f881b308f9021e13e88e0806318b430f81b3035a0a44080801f0d7e33a414293f303e60924018808701362bf40ae81f5094220b40c44087810e466c99a88b900cb0fbc06e810880630a149f986bf0c3e098414b8ce904c2077414293f303e6007c00086bf0c3e06cc5e982790942081406f815d04c60aac17282e3039a100c1d083a50062019213cc7db03662f4c13c8011218909e614293f303e6189c25583d1217d09861428ce90d7e06b413084a1031109869f9861f02ba0b7c20d4189850a187c0c4841a844322b444a8ade840718ac10141018c3e088415981010c3e0acc502862700164112080c29104c2040413c8627238509e614882610202189c15e41018ab612843138279237a46fc080915a84f3002c313855b20aa414c25c8781088a0bc48034261844218b430f82b30c3e0e3c31382790542098215ec00b20b109e600582788543002483b427980223f0a110c62d0542088413c84808443189c110919e82030bc408042218c4e0882150c62d0c3e0e3c150801d0c4e0984158c011217d0a8631682998532002c004907085333efc0088fe081370b7c612809b04c50a5e033882d15f207d4541418986d20ccc0c482e4852306cc31686270522187c1c7801d05c10a4631381b30522189c149c00b23690a460d9904884f31b1430f827927e6238410281f101bd09e6140827d03e2087a139c2f126d2224c1d4829884cf219c2bb40618c320182123c6cb071a314a0d9c62d000e06cc31390bf0022467a11dc1650a11018607a838500c1043608684a0846f0cfc10f418985f20dc417c82810311088e1118007032e08ea111cb470aa2029205cc03d01ea0ed405c421f81ea0ed403041f185561f0443541b7807a4dba0d9ca3701a21b2c003838d035a189c316821f087e09c40f88605095e2064250936d267e4d0c99e83630f02087436e88ef11e220e49b48ae7272207cc17181a7036606da110c00b207d07c63168627000e07c210fc62d0c4e001c30f81f1a33e079e00c930483cb079485b801920f5079600a80112329077e0ef9071003242ba0efc0151755076625b8a7482f710840bd83f307f60e920ebc55b119902662108098833308a41114191896e0ff402c408d811a0a5a0c4c3730626202a0c3c64509d9059e06786a91a5205962f585c30561009630e83850c7a1ae43e083a30d36120c1c180250dfd058e2ae8d1882631ef409841418c4e0f12073c0e7031504fe1da81a6827b284c18f888d24a504ee57d81250b6904c619d877c825b08a423241238a020dd422a86650d6a0e7a086c61f08620824051890f27ee06440f241078672224441b830c82031794572890c81e3189c316929481db34f41d640c5800e2c32052c0070581003e0078512811f001c047409b800e04ea03bc007182901d603a82d480cf001c22d4055a4ea009e0138028807f00fc0148470807f019c01f8029013500fe02a8029007e02cc938804924e604341e588d5243500fe02a87fb0092292401f80a50d760e243218613070200a410e81670f6e2c5c37b84d50e1a11041718077271d02be30d82b2807f01543fd803f0c4e2ec201fc0af018a00fc52440c5815e059c63480330d920ca4321803f0f6e04641f682e301021574313916f256a478c25c88bc815f01543139295014b02bc052403b8e7200ea057c0c507c2189c95c80af23c5031608c8166814b189c95080490c4e015494a407787c20efa039c38d0c8a1b0c309807307f217ec20c80c480e713241cd80c480cf001c01487cf00ab00a43b1404782ae4ea2014c067005201cc023805505de04f2033c0730052011c02a86c5014a0abc1c380670066304c0de81bf1d6608c410c82250d262e6c040872b171614fc16f84e107b203d40c385f705c60c5c0f88705109612bc410937f14f2125c213404780e6011c11680ec808f01cc11683ae805301dc039804700522aea03bc077008e01cc076c00703ad01de03983af008f) (ReplayFast.packedGroup 6 0x6dc305860f000a18441c5822b043e0dac1a6834b056a1cc406f81a511761a644e8897700e224ec06182d701461ada06fc38d071604da044c6110c1e1edc06f81bb01121df206fc7b702660e24305860f0716037c09286a102da14dc234831711d20ba410f41bb8c1604cc1c68115045608da044c08901bf0e24307838b0f6e049435085c508d102262a7838d022a182c30781330046001430883890006086411587b7043e1dd406f82b50e62138443586ef018202240f9849d094622b20dac349036a042c08b83da836b0d3c1a48102833f0e24001838b033d06961c480030716145c0cfc4690bea121423f85b0815b0e341c48521009624e44d88233015a0cc442b87f882b322ec1c6838715b211244ea4093871a00141c480030126042c2e5851a812b26a44b580e5128502461c686110712000c05b8095012204a451c815882670214099402b863600aa094c003025104ce1c68115070e02ca094c345068e024208ac60b1116009a035c2c9120e04541ad81ca804b00a4012806b023f34f436282af185a06f413480330afe06aa012c0250d0a00a401284eb018b0a1414a81b5037d027e69e85ff037502760ea8d3d035206f4569807f054e0ed2046c1d5174d01ae27580258052027c09482a7013a009469e80f3076a2b4a012c09f0066182404e826d02520a9c0148d3d023e023430f81e3004a03142f985fb14e6100402480c906de0c4c21a806b0621027604f8129054e00a430f81e31a7a0a040cf80f503760914397809c813f00a4445809f013a00a4140860308ae03b615385d6813f00a407681f3023e0234099809f0c4644ac0249127064a43d204fc0291116027c7e940ed835600a2062caa918b20312046c2b7011a03b2099c65f023f00a469e80250c861c440c68be4816b0a9c172408d850a04cc0d54025811a00a40a480251f9e002c8704025804a07940ff8029029218640fa805d1636047c31290e7225243b41d5814d090d009601481a5011a009414480b508ad00960ff8029034a023427581d30c3200940d541ff805218640d281d3044a0e140d58029034a08941bb41a5834a00a40fa8619034e08040ff41a5805218641038281034907d604684ea816b1764275409f8016439a046c0290292027c0fe9119005205247e9808d0012419204fc0290c46027c04683890052052431e86191d663f540049066813f188c31e80290c321ddc1c481f5013e083410282bf016a09640df420d805203b488e4205805203b400a9066816b028c10482bf0c7a18643bb8149044a115c1878c050e7610b405a41f581fe00a20dbc1f5036e441a0fad0dd03ea0d7c88484b100ce005c30f803e83eb002c7e541b7803243720a3c007028e06dc11684ea828f001c1b2411181a21af4014861d184e0a1412982a7175a2bf408882f90f3e051a0f3c2ad184d079689681e503ce008c88786250c464484076913283cf009c313910e83cb001c3129120828334f40ea814102a1073617b82f508ad06de0038360835307540d441b381fa00a20d7c619035206ac1038456835b201c8c341899896009a090c12102eb0b6416e81a882e30074005852682831cbc10a81410a6102660248619013103fe0c68be6811f13f447c8889044e023c11f80ff1365052630c888a82670abc17281bf06264f3207dc085205d032e8f5848b01f627b42208a8f01963fca07dc4b9227503760b282668197002c89d40c1a5a61894974408581ba05d4060800d0036032c05080fb0c4e18ac2838085264903ee31380cb0232012405080fb05a608740508007010a47f49938b9f041a05c207dd119010a3f4a060c175001a0302065c62711b903060ba80dd003603040bf82d28183189c0608013156a0f2c85a40c18c4e004c7e140af816e00f42b082f10265021601181ad015e2f7415986090066032c07d8085047203040a4417f871206dc5a5417581ba06243138023007e0e240bf815b02e905fe011817e8313008c31381af031240520d7c03f156a0f2c94341898046002c8b7417f800e4aa20bad36d07d10376078801701b905c6011808082a70bc42078153039104ce1918133025e042440f81f3112a0f9a039c187006601ca067c6a9019e05d4694416f807a4e52078c02301e1057614d84cd099205ba089c09b0c3a0ed4515821e81bf0d142df409b83ba0a1a030c061011b187c0518209094210c411e863f035d018610484fb021900ae01e86f2804706cc01580df00c20a14011809b17be2aba011c6c9050a1e5c57e802314ca0a8c17b82f5022602341ca820f19d1044e56882df0495018608980df0c3200ac364847b0902186450a800500c1044e08980df01460afc01586c90c3211ec0d68cb30d66090c57d84808227037c01586c90c3211ec24086190d9228543db8005022604041c28dad034e2d04181410184fa0ccc13540618c32021c55c811300c1037e01581010c8e0e2c47980de82631b2409840df82020124240815d0056040432386c904621edc01983ed1572044c0b8826b053e037c0808033123a0f0a0aec1010056187c51e413b84ae0aac1da81aa82270bdc15593b8820300ac0808381003d040631381890c3e044c08093108227189c0c4861f0066182c0d981ad022604ec074817f09021f94476413b8c4e06cc4f8813b027b46fc8de888d22b504ee31381b30056)))) (q (q (ReplayFast.packedGroup 6 0xcc002875316421cb43d584e10152032a062c0330275030e04284a9010a03dc0168057018603142ae8033000a031c005902d01be176c41187e307824e7c07d40c7810a030c0629187018e037e2178106818f021407b802d00ae157401980050bb6208c3f183c103090316042915100163ffa061c0850c46409c04dc00b2301015e02b809b01a203a204dc08501a2015c8bf80330032002c962902500ce030202bc0d10066009c01c805723721c0c01381d50016413a04ac0d1004e33a40e88033050a06ac35f80391a7a104c0d780f506fa2cdc16685f680fb009c03e82570502025203ec0d1004e00cc381405781a2009c019888b00fa034431182928073047c15780c4805702c496440038006007c059400381a64b1406f922f01a64b140048003259e1e04178855f15b21112001c0d3258a000c38682e30056427c0638163005900ae00192c7097629ec3868b6705ee2ae414f802b01ea068c58780388007002406992c504e22b6404d84a9213e000c02b83eb0185015e96288a9119e1b6c399939f00ae2dbc27392cc80af4b1c45688930c4a2dbc06392c1259a00b4073805709a9037e93780b1245d034e0038050816302c402840c3923a00b2058c049005a07e40ca8325259e030c05840cba73e4b3a063c7eb00924b02061c38909660f840ca80c3077e1fba061c1f9032a1b04324884b03de0b8c63487b70e1a09bc37b862081634b340a192ce80c702c403192c0816f09cc45640b1816e02c496940b78c2e017459540b1a4620f7c2578493039e00b42ae849b115a185c1c3939f04e64b7202ac055000e49c2056c0cb23e9029e05982091161026e008801522f102561cc81be8123149c0b880908127127c091409180223eea044d2770c4a49c2038c00700df1be496e406b802e00347ee40698c4a18a497a405f8d8a07c202dd025001645fa028c7eb2581012e45292d6808b005c8c1400980a227a41c4805b25d6017c02292ff00124b2c034927b0d8a314c97c840703224612022c05f00124b2c02d92eb02b601a493d86c91572201496c838918d2314c06392f3080e25e4058818b06ba47c40db923905c6055c2ae88b4801348e4004806924f6187c1c3806b005a0124441805b25b242a402592eb00de011497f406f8abe042409a918480d7002497c806924f6187c1c3805b25d61574572884b121a4e7c97f82f108da1d843af81f30f5619445b28a75039212bc270871302d64bf413d86fa801300240284045900e0112004c2e7205601a493d810d001242a2034c0172309017e016804900a1016e003805190124b62025d0a903f64be2022c62925f900ee0fc87d4805b00b4961803b24e6187c970862525a20acc08d403b802e45f2016c01922f900ae0d08105076900769b68003808a00743058387071a045409981950046000c0ee817511c6026c470803500b6017c2248ad905b6257c4a489c5130e275c2ca853901a601aa001c3890c1e0e2c001802b007600b40c0834b00e2174c028402d871a045409980230006020c01d81b7071200b4290804b12ea055c45b403b805608a405b802b025201b41c48003071a04540998023005a012c2908045003a02b44cf402d800600b4048802d045200aa016c02b000a184401681bb068a09ba016c13300460e3408a802b0006020c016803b0f820e24307838b00e2014620f846880770e3430883890c1e0e2c2f587c3023a250401d8051068e25a4072899f1b1226e44d04051871a18441c4805106a100ee1a0833d12d2038c4cc402d87120e34307800300561844016833d06861cac398853f11d21472016c1330046000c1c68115000a0e1c0228083005606dc10d803b005a007c56c403b864e0e341c386110c1e0e2c688844900d201bc3a28a6909ae166455285a100760b1c45d809512c6253405389c880df18443e3872c80d30e341c3838915dd00b61c3838d022a04cc0118003010600ac01692c5006f00648bf402d87160e241c3838d0c1e00dc01692c0806f0e2401b8063803245ea01bc38d0712183c1c5802d89e6274c61f87c10d4223a4234402b8c1604cc011838d022a0e1c08983b5043e0494015822b08922b644ce89b503d2264a001c60b0266008c1c68115070e000c00e80e100d200dc089813f076a087c092802b03560bec115831b0e9a112456c8063133a26d44c989d7005a0cac1178217129100de034860f011200dc0bb834b069e067c350403780d20e340028389036a01bc01b80690112183c04980c303761a82061c0050c2209ba049c3670c1e17fc350406f80d202240028b450552042a01bc13300460e3408a8069011206dc00286110712183c1c5803702160d141a4833d00e21a6c24184690b8a26e44d0897700de24ea038c60f0d4100de0348071022e14f401b4071968a04cc011838d022a06dc30883890c1e0e2c1ed851b0b8601c44dc81bb11d101c64e8897700e224ea044c005016e05cc094810b012615040814069800601a405b812d005704cc30583b5043e00ac0d54069811204cc1c686110c16000c1c580c302b2044c1da821f03560c6c06f816506a601a20acc6110712183c1c582b50f821cc4350869b11d21042092c1330c160ed421e821e81bf030c044813300460e3408a838b01be044c0ac40df8c22183c15a87c10e62069435040c3811204cc011838d022a) (q (ReplayFast.packedGroup 6 0x185c116803d00361faa02ac05502be103401e407780ee0312032c0650051015601e8625007a18a4365838d18a6006c95b403d810a015406686cb065202d41f086cb027208b4059803c819b015405a83e1045a1b2c0698283019a0ab4194803c81a7015405986cb071a314c2f3403d807a088a05ac0b5045a09fa05ac0f701fa091c01f4055800e45ec24980b5002e015205ac61900ba040a050c541024100f636381c30c7e1b1c1c68d93020a028401e80b501a5041605a8007083a4a0205ac01b016a006c01e8007011100f6014803d003a052a01ec095156e089c444830310320ef43dd87b7020606240d98029014a4e5455b82270ad61d9c01e873f0a56092412884370d01000e00380030201040e0038101890201c207dc457027d03de0ca81b281e3003c00d803e81df00b4176806e81cf006496040e38c3a206408840b3946e038c014804d016501de003819700ed03963c4817c81c701349ca803d029502ce04280b2816b001c07840ab816a02aa007c235003a003a001c5110d520c840b340018002000a070c00103cd037e000810081af000411d40d18002121a066c0010421032e00081c6819300040d840c780020b0a062c0010cb9007e000801e8187000430240b98002306a05ac001180502c60008b50815f000458840ab800213ba00ec001003902a60008ab8812b00049fc4087a47618a4024923080e33254055406f80e20146037802d25de021c37c92dd00a248f2043c087259d023e000891c810f00648c44083811a050203ec3670261017e1b4805e80f7080c4f540698c5a01a203ac023005901be024806e80cb00044d9405780020a3a028d18900a2187c00b927e80a30bf4005902e809f009c9384047903a207c110403389721312012c37906e2084c4874005844e22240a4808f094208fa000c0d1006600040138005009e06a4012837b22b5009631180050002034401380390066458444584d0800b000406880270072015c0668033000a0094023804f035607cc0288095035e485c90a83ff273e4862027c0d100fa0002023c0d10002009c69e8051008e095c140804e808f019410c818d008e015c01280d10002009c0668033035607cc0f6884b26fe188c8a2920f00f6484a032c18d008e015c01280d10002009c0668033037e095c0d581f30c464514907921309720fba028c0ed0001013e019845701ea069c12081b8804b014431180d10002009c02780650016015c0288033031a1c5c095863b00490196028804f01a2000402b8623031a18ec8e1812b004901460008051009e0344013860303a220dc019888b007203340328fed031a18ec0248137004a0cbc06480d702ae0f72032c0d10002009c027800b0072011c019888b00ca015c25c818d0c76417c012855f05e222f2032d1c900164172027c18d00ae013c27a80510002034401380390c5209740088ad7169a157c5e688ad103a4da444983c103c2108c12f404f808e014400080d1004e00e469e805700660634032855f05e201d4279840f085202a46a388ad029a00943d58155103a4da4097846d0fba07cc027821902a206ac7e28281028a02e203ac55f2692469425c8445024e1e0486184a1268901969ac86252695014600080d1004e00cc028888b00020344013803900ae056c287405181a20004013805702b600cc311888b08e9011e0688001004e02542c180b48003000404288b70066001403287f100ca014402b808501a2011c2af88bb231201d400890ac808f0194028808501a2021c041818f00ea011c8c481352159011e0238057010a0bc40578309230641b4207827510f102be042813515c5020e0438085019a02c409a80af0106015c042802d008e019427981c5104d02be0238085019a47d406290ac810f011c0288057010a033406880af031e021a057c04700a2015c04280cd015e021e01680b1018647d40628011010d030e17880c3025d02c60688137010a00b4023800100ae033418480b1231213cc362826505e214846b640af808e01940288057010a033403a8087002246240639182810f420c85682f101de103a023c06500a2000402b8085019a03448f5917b010e4b742af8047005a063c03a80cb25ad021e0328033000a1fc2032c0510002015c04280cd0066001404391eb22f619140168047273e4b72023c04725ae018c85081c1079a207440f822124e1011e178855d002242840059021015e06dc0ab8047116a194403240cba14204d4063c1fb0211021e3068085010e02c4322802c81630214184805709e6014401980050aba0ca49cf918302a64622043c085019a021c0088083a10602c4041801723b1021e0638011010d031e32280c580ae13cc0428033000a00b42ae8b2d120a100c456881d26d20f049cf86f8810f02145714051810a000402b815b00a1000602b815b010a00cc00280870196015c0ad8085010e48bc8bc8001213e04d406880330abe0bc40fb812724de2b641428a570211024603380908187207440f88ad112a07aa043c001010a00cc15980908003000406183f50186021c02b815b010a03340198005245e47a4964939f142a05fc96792cd025606da058c00b1fe5021e00080c307ea030c02b815b010a00cc002922f016249bc0438b6f259a3acc1e780c5018e09dc0b48393259e20f442540c78d8a021402b815b245e) (ReplayFast.packedGroup 6 0x11440e488ad0dae0bc48a9402b9a7a075401740298006034402980e101a20094014932126464c948c88179264e00cc922402981a20234311850e802b000400a80258036012406882b8802b000400a8019800603440294015802e0004068801f002a129c99540158c3200540268003002a111c22483e1173e04dc00c932723220ec417884b90b0635aa00cc01909720d5200cc62307d602dc996401581e60f0a000c017004600540008619258e188c00e92cd0062004a000c015002e008c00092c8802b005c0158017002a00b40148023004a00648a8888d230500b6001802300a2186400e8c690025005600b8015005700d403a40158006008c0148015003241b400f800915b2156c17584030032036c8c1863d014d00a60018023006d005e0018027010a03c4937400d80360654006801701e245e2006c02b008a003401d823c801b185c01482b3001a3eea014c029002e00541c491790c2e285403d402b8c9200a60158029007200d4016801d0026065404088d500770f2c03540398006005c8bf40358092006a015c1950ff900a600192c5005648ba00dc01d002702140018013004e00d401c40138076008c00990a101a22c12009c013007a004c0688337003600a420481910026034402740298086004e001801b0026008c01692d3081245ec0ec92308037000c01180292582007c00492d300821b148bd84b90006008c00f800925a6004c016832900364b5a020c02300e100a60218041274203440018013117200a45a68a0d008e0bc49c083368087004c025402f813a1cbc140809f005d00ee01d803d0076004c021804b81a2097a021c03b0086012c01d80d100160c1401d80d1014607543ad404b8076012c30f80ed00ab34f4209828101f5013669e8095015203ea025c04b00760344026404f81fe2d32026c161080e0764506404b8076010e06883368077007c001802325a6004c016806325ae45ec00c92c1001212e400dc0030c3e0e1c011939f00a217bc0808271018d004e00980232462034492b84ad0027007c1f0801b03fa0f8400d80132082002c8d14013804600ec00992c1008303440b040138046187c020838b002645ec96b8033273e01ba020c00325a600f606880288077000c30c83e1003600ec0bd930280770f8400d803b0006016201dc03b0c3219041c593e102c100ee07583e1003602648c590af0972043c98640398006013a00dc0850006006c01680270072097a00dc0030036009c04780af00fe020a01ac01722f5006e8bd8011003500ce2af82f1006500a6001801d077500160018027000a12fa009c049003a004c04781de8027000c0248027003a004c4418298803b0074312862d01361894314802901a24702014c00b003b000c00e802901a20f4a014c01d0c4a18a401480d120ad00a6001801d004e189418581490052023c01a8019027a46aa01ac01d002603442064029800600740798026803b18b43129027230200a400e8034805318b43129181005200d600890a4805318b40db862523020e9c00380190fd60e1c034808f005a110c00b803f0c3e201c037855b065a009600f80088037023c850401380062d8c013400f8092010a003c0c1000702140018007002e00a440740078006005c014800722f5000e0098029001e00fc01180030c4a348c96340138052003c01f8023000e45ec0738003801e00fc00980290046187c1c6802d087e1b2c061806d100e01bc02680d709920a0400781b70006032c1468d2908f2138400d8625246e03648f7401b8052003c01181b7000e48c406c91ea800700a4365804d0005004e007803f0c3e19142ac400f810a00a400d80350052009400380890052003c026800902de006c01d8013005a03bc0c980410a9e01cc1d982f1010d004e00d802902de00ec007804d001200941f080810026102c0374013804a00a40b7800f0286015400990aa801f0094014800e806b001c0254025807a00a402e80af016605bc00d80350c3e0094365828100ca03d405d81db00061cba032c029000e019201ac02900ba02cc01e816f000e1b2c06f8281033200d407a806580be040201ac0b30176076c04580350e5e02ac10580f8807b00a402e80af01660024016816f0036001c03b843900ca00f436580df00fa02a432180f503b6022c0d183f708ba11541ea40658052006c032403d805201bc3c08aab0306130419e82f9062e0c4c67681fb000e00a4080803d214101de30f843e80bb0174036c029020501760b7801b00ba187c012804d071a1b0c0c388070186033c26684c9087e0a040cc806d061a115402f80f502fa02fa036c6c3009a035a032d0a7002a4b2202ec16f005213a202ac04d0036101404982a4807b189401e40298c660a9c625822d0d96006c072805d036600a455b822700ca01b404b824f00aa1adc34f86390f8a171c6ca406d8d9601da032c64300ba00a411381b3016618cc14e8c4b045a1b2c00d80b900da019441487bb014a15ac518818305160dcc39f80bd02ba053a036c38d273e0174059801b0c410176319829d054e312c116805d0306092c036814701fa2adc05981cd044501b603680e300ba02746258633054e0a740c1824b045a29cc0648223011e0f0a02ec633054e0a741408be280ab17d42f6857d014900f6042822d2149006e02a822d007a091c3b1805500ba))) (q (ReplayFast.packedGroup 4 0x184003803500ea1c241c3800b1fba460c36280c704fa0a0402f8119035a1e8c07a813f015a01bc127855b0f02008406e8a6c80170004002801100460054004800f0c3e0074009806700c2001c01a8075070e12e40059029100e031c03782710bdd005600f8010800f004400080050046001c001801100460004002800f0c3e019c02d4011810a00040029165007e02240588011211d003e0078001000a01e2007c01d0026012400f8001003a004c007801718f2005200bc003004600145644015800a008c03789e5095e004c0cd83c7079200540ce81f307de29aa00ac005004601bc00984bd0c3e000c01180750ab612bc00489ed088201ec47e85e107e22ed43c085ef0142140c2dd8b3d01aa2f52007c0030806008c00080050012007400980750c3e003c22083e5112a22bc03d80e918d2075c037400f8002007400980030bc213842018005004601d430f80e918d2072403740058006003c00281bf004e187c1128054801f00144448014800b003c00e80050025003e00180270c3e006c1538055001d005600d800f801e015a000c017000200540fe808d0055005600b8001002a0094068802900560064016903720723fd40bc84f52076156c22881c9115a1b5c1789000805b006401480d1004a002c8c99197227a05e427a91990ab6) (q (ReplayFast.packedGroup 1 0xe0028003004d00160ca80018022008c0038001000a003c30f801d0122004a003c003000200140088023002a002400e8013016206dc007861f00ce) (ReplayFast.packedGroup 0 0x214001800d0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41402 : (runProg 6 (evenMask 217) (s41402,get4 s41402 0) p41402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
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
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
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
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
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
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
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
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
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
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h21 h50 h51 h57 h67 h74 h77 h85 h89 h116 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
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
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s41402 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3397,(R Z6783 u77 77),(R u65 Z28 65)⟩,⟨Z1134,Z4759,Z7360,Z1134⟩,⟨Z1923,Z5228,Z1923,Z1923⟩,⟨(R u112 Z2484 112),(R Z5962 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z330,Z3644,Z6918,Z330⟩,⟨(R u89 Z1338 89),Z4911,Z7522,(R u89 Z1338 89)⟩,⟨(R u112 Z2061 112),Z5346,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2784,(R Z6170 u74 74),Z2784,Z2784⟩⟩,⟨⟨Z557,Z3863,(R Z7089 u116 116),Z557⟩,⟨(R u32 Z1522 32),Z4996,Z7733,(R u32 Z1522 32)⟩,⟨Z2218,Z5498,Z2218,Z2218⟩,⟨Z2995,(R (R Z6326 u77 77) u116 116),Z2995,Z2995⟩⟩,⟨⟨Z775,Z4268,(R (R Z7221 u74 74) u116 116),Z775⟩,⟨(R u96 Z1656 96),Z5100,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2347 u77 77),Z5758,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3163,(R Z6606 u116 116),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z3447,Z6809,(R u2 Z153 2)⟩,⟨(R u119 Z1181 119),Z4789,(R Z7403 u77 77),(R u119 Z1181 119)⟩,⟨Z1956,Z5259,Z1956,Z1956⟩,⟨(R Z2574 u116 116),Z6020,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z357,Z3679,Z6962,Z357⟩,⟨Z1394,Z4932,(R Z7540 u116 116),Z1394⟩,⟨Z2113,Z5387,Z2113,Z2113⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z6200 u74 74),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨(R Z617 u74 74),Z3881,Z7142,(R Z617 u74 74)⟩,⟨(R u96 Z1560 96),Z5021,(R Z7754 u116 116),(R u96 Z1560 96)⟩,⟨Z2239,Z5580,Z2239,Z2239⟩,⟨Z3035,Z6374,Z3035,Z3035⟩⟩,⟨⟨Z927,Z4404,(R Z7260 u74 74),Z927⟩,⟨(R Z1761 u66 66),Z5139,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2385 112),Z5803,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3203,(R Z6668 u116 116),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3515,Z6853,(R u65 Z233 65)⟩,⟨(R u96 Z1229 96),Z4833,(R Z7445 u77 77),(R u96 Z1229 96)⟩,⟨Z1977,Z5278,Z1977,Z1977⟩,⟨(R u113 Z2713 113),Z6062,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z391,Z3733,Z7004,Z391⟩,⟨(R u32 Z1420 32),Z4948,Z7588,(R u32 Z1420 32)⟩,⟨Z2158,Z5429,Z2158,Z2158⟩,⟨(R u113 Z2930 113),(R Z6230 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z690,Z4068,(R Z7180 u74 74),Z690⟩,⟨(R u96 Z1601 96),Z5051,(R Z7785 u116 116),(R u96 Z1601 96)⟩,⟨(R u112 Z2275 112),Z5658,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3077,Z6430,Z3077,Z3077⟩⟩,⟨⟨Z989,Z4584,(R (R Z7281 u74 74) u116 116),Z989⟩,⟨Z1840,Z5164,Z1840,Z1840⟩,⟨(R u48 Z2411 48),Z5846,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u119 Z3255 119),Z6724,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z293,Z3566,Z6891,Z293⟩,⟨(R u89 Z1293 89),Z4878,(R (R Z7468 u77 77) u116 116),(R u89 Z1293 89)⟩,⟨(R u119 Z2019 119),Z5306,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2768,(R Z6104 u74 74),Z2768,Z2768⟩⟩,⟨⟨Z512,Z3827,(R Z7044 u74 74),Z512⟩,⟨(R u96 Z1458 96),Z4973,(R Z7606 u116 116),(R u96 Z1458 96)⟩,⟨Z2189,Z5470,Z2189,Z2189⟩,⟨Z2975,Z6286,Z2975,Z2975⟩⟩,⟨⟨Z740,Z4168,(R (R Z7200 u74 74) u77 77),Z740⟩,⟨(R u32 Z1638 32),Z5069,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2315,Z5723,Z2315,Z2315⟩,⟨(R (R Z3131 u53 53) u57 57),Z6560,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z1037 u116 116),Z4704,Z7313,(R Z1037 u116 116)⟩,⟨Z1871,Z5195,Z1871,Z1871⟩,⟨(R u48 Z2463 48),Z5870,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3326,(R Z6755 u74 74),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3425,(R Z6791 u77 77),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1140,Z4764,Z7376,Z1140⟩,⟨Z1931,Z5234,Z1931,Z1931⟩,⟨(R u113 Z2508 113),(R Z5970 u77 77),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z340,Z3656,(R Z6936 u77 77),Z340⟩,⟨Z1351,Z4920,Z7526,Z1351⟩,⟨(R u112 Z2070 112),Z5364,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 Z2816 119),(R (R Z6176 u74 74) u77 77),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨(R Z563 u67 67),Z3869,Z7098,(R Z563 u67 67)⟩,⟨(R u32 Z1532 32),Z5001,Z7738,(R u32 Z1532 32)⟩,⟨Z2227,Z5504,Z2227,Z2227⟩,⟨Z2999,(R Z6338 u77 77),Z2999,Z2999⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4292,(R Z7226 u74 74),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5107,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2351 48),Z5771,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3175,Z6628,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z160,Z3454,Z6813,Z160⟩,⟨(R u119 Z1194 119),Z4802,(R Z7408 u77 77),(R u119 Z1194 119)⟩,⟨Z1960,Z5263,Z1960,Z1960⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6032,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z366,Z3697,Z6968,Z366⟩,⟨(R u89 Z1398 89),Z4936,(R Z7546 u116 116),(R u89 Z1398 89)⟩,⟨Z2133,Z5398,Z2133,Z2133⟩,⟨Z2856,(R Z6205 u74 74),Z2856,Z2856⟩⟩,⟨⟨Z634,Z3885,(R Z7152 u116 116),Z634⟩,⟨(R u32 Z1573 32),Z5030,Z7762,(R u32 Z1573 32)⟩,⟨(R u48 Z2243 48),Z5597,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3046 u115 115),Z6384,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4448,(R Z7265 u74 74),(R (R Z933 u66 66) u81 81)⟩,⟨(R u51 Z1782 51),Z5143,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2389 112),Z5811,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3210,Z6684,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z261,Z3522,(R Z6863 u116 116),Z261⟩,⟨(R u96 Z1238 96),Z4852,(R Z7450 u77 77),(R u96 Z1238 96)⟩,⟨(R Z2002 u55 55),Z5284,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2734,Z6076,Z2734,Z2734⟩⟩,⟨⟨Z404,Z3758,(R Z7016 u116 116),Z404⟩,⟨(R u32 Z1430 32),Z4952,Z7592,(R u32 Z1430 32)⟩,⟨Z2164,Z5435,Z2164,Z2164⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6238,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z695,Z4096,(R Z7185 u74 74),Z695⟩,⟨(R u96 Z1605 96),Z5056,Z7794,(R u96 Z1605 96)⟩,⟨(R u112 Z2285 112),Z5686,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3088,Z6448,Z3088,Z3088⟩⟩,⟨⟨Z1005,Z4604,(R Z7290 u74 74),Z1005⟩,⟨Z1846,Z5173,Z1846,Z1846⟩,⟨(R u112 Z2431 112),Z5852,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6734,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3596,(R (R Z6902 u74 74) u77 77),(R Z298 u66 66)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z4889,(R (R Z7476 u77 77) u116 116),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2025,Z5311,Z2025,Z2025⟩,⟨Z2772,Z6114,Z2772,Z2772⟩⟩,⟨⟨Z531,Z3831,(R Z7050 u74 74),Z531⟩,⟨Z1476,Z4978,(R Z7612 u116 116),Z1476⟩,⟨Z2198,Z5476,Z2198,Z2198⟩,⟨Z2982,(R Z6294 u77 77),Z2982,Z2982⟩⟩,⟨⟨Z745,Z4200,(R Z7206 u74 74),Z745⟩,⟨(R u96 Z1644 96),Z5073,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2326,Z5732,Z2326,Z2326⟩,⟨Z3135,Z6572,Z3135,Z3135⟩⟩,⟨⟨(R u21 Z1044 21),Z4736,Z7322,(R u21 Z1044 21)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5199,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2472 112),Z5883,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3335,(R Z6759 u74 74),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3433,Z6798,(R u2 (R u1 Z40 1) 2)⟩,⟨(R Z1144 u85 85),Z4769,(R Z7386 u116 116),(R Z1144 u85 85)⟩,⟨Z1943,Z5244,Z1943,Z1943⟩,⟨(R u113 Z2518 113),Z5992,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3663,Z6949,(R Z347 u67 67)⟩,⟨Z1370,Z4924,Z7531,Z1370⟩,⟨(R u112 Z2076 112),Z5372,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 Z2827 119),(R Z6182 u74 74),(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z588,Z3873,Z7105,Z588⟩,⟨(R u96 Z1546 96),Z5007,(R Z7742 u116 116),(R u96 Z1546 96)⟩,⟨Z2231,Z5508,Z2231,Z2231⟩,⟨Z3009,(R Z6346 u77 77),Z3009,Z3009⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4336,(R (R Z7251 u74 74) u116 116),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1723,Z5118,Z1723,Z1723⟩,⟨(R u48 Z2361 48),Z5783,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3181,Z6636,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z186,Z3462,Z6839,Z186⟩,⟨(R u32 Z1206 32),Z4808,(R Z7414 u77 77),(R u32 Z1206 32)⟩,⟨Z1969,Z5267,Z1969,Z1969⟩,⟨(R u51 Z2634 51),Z6040,(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z377,Z3704,Z6993,Z377⟩,⟨(R u89 Z1402 89),Z4940,Z7551,(R u89 Z1402 89)⟩,⟨Z2139,Z5413,Z2139,Z2139⟩,⟨(R u119 Z2869 119),(R (R Z6212 u74 74) u116 116),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3988,(R Z7162 u116 116),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1577 32),Z5035,(R Z7770 u116 116),(R u32 Z1577 32)⟩,⟨(R u48 Z2254 48),Z5607,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3051 u115 115),Z6400,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u51 Z954 51),Z4492,(R Z7270 u74 74),(R u51 Z954 51)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5147,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2403 48),Z5816,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3234,Z6704,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z267,Z3530,Z6868,Z267⟩,⟨(R u96 Z1245 96),Z4860,(R Z7454 u77 77),(R u96 Z1245 96)⟩,⟨(R u119 Z2009 119),Z5293,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2754,Z6081,Z2754,Z2754⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3762,(R Z7022 u116 116),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u96 Z1444 96),Z4965,Z7597,(R u96 Z1444 96)⟩,⟨Z2176,Z5446,Z2176,Z2176⟩,⟨Z2959,Z6258,Z2959,Z2959⟩⟩,⟨⟨(R Z721 u77 77),Z4124,(R (R Z7189 u74 74) u77 77),(R Z721 u77 77)⟩,⟨Z1624,Z5060,(R Z7821 u116 116),Z1624⟩,⟨Z2305,Z5704,Z2305,Z2305⟩,⟨(R Z3103 u116 116),Z6540,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z1016,Z4632,(R Z7297 u77 77),Z1016⟩,⟨Z1857,Z5183,Z1857,Z1857⟩,⟨(R u112 Z2435 112),Z5862,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6741,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z309,Z3616,(R Z6908 u74 74),Z309⟩,⟨Z1307,Z4900,Z7492,Z1307⟩,⟨(R u48 Z2039 48),Z5319,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2776,Z6134,Z2776,Z2776⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3845,(R Z7072 u77 77),(R (R Z538 u3 3) u9 9)⟩,⟨(R u21 Z1486 21),Z4983,(R Z7618 u116 116),(R u21 Z1486 21)⟩,⟨Z2203,Z5481,Z2203,Z2203⟩,⟨Z2987,(R Z6310 u77 77),Z2987,Z2987⟩⟩,⟨⟨Z749,Z4220,(R Z7210 u74 74),Z749⟩,⟨(R u96 Z1648 96),Z5079,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2333,Z5744,Z2333,Z2333⟩,⟨Z3151,(R Z6580 u116 116),Z3151,Z3151⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4749,Z7329,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1906,Z5211,Z1906,Z1906⟩,⟨(R u112 Z2476 112),Z5934,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3384,Z6765,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3439,Z6803,(R u2 (R u1 Z44 1) 2)⟩,⟨Z1148,Z4779,Z7397,Z1148⟩,⟨Z1951,Z5253,Z1951,Z1951⟩,⟨(R u113 Z2555 113),(R Z6006 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3670,(R Z6953 u116 116),(R Z352 u67 67)⟩,⟨(R Z1381 u25 25),Z4928,Z7536,(R Z1381 u25 25)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5380,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z6194 u74 74),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨(R Z612 u74 74),Z3877,(R Z7131 u116 116),(R Z612 u74 74)⟩,⟨(R u96 Z1556 96),Z5016,Z7749,(R u96 Z1556 96)⟩,⟨Z2235,Z5540,Z2235,Z2235⟩,⟨Z3026,Z6366,Z3026,Z3026⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4376,(R Z7256 u74 74),(R (R Z905 u17 17) u50 50)⟩,⟨Z1752,Z5132,Z1752,Z1752⟩,⟨(R u112 Z2375 112),Z5788,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3190,(R Z6654 u116 116),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3500,Z6846,(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1216 32),Z4816,(R Z7420 u77 77),(R u32 Z1216 32)⟩,⟨Z1973,Z5272,Z1973,Z1973⟩,⟨Z2647,Z6046,Z2647,Z2647⟩⟩,⟨⟨Z382,Z3715,Z6999,Z382⟩,⟨Z1411,Z4944,(R Z7556 u116 116),Z1411⟩,⟨Z2146,Z5420,Z2146,Z2146⟩,⟨(R u113 Z2921 113),(R Z6223 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z678,Z4028,(R Z7174 u74 74),Z678⟩,⟨(R u32 Z1581 32),Z5045,Z7780,(R u32 Z1581 32)⟩,⟨(R u48 Z2261 48),Z5627,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3068,Z6418,Z3068,Z3068⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4556,(R Z7276 u74 74),(R (R Z984 u81 81) u115 115)⟩,⟨Z1821,Z5157,Z1821,Z1821⟩,⟨(R u48 Z2407 48),Z5834,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3250,(R Z6714 u74 74),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z283,Z3540,(R Z6873 u116 116),Z283⟩,⟨(R u89 Z1284 89),Z4871,(R Z7460 u77 77),(R u89 Z1284 89)⟩,⟨(R u119 Z2015 119),Z5302,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6096,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u2 Z473 2),Z3813,Z7034,(R u2 Z473 2)⟩,⟨(R u96 Z1451 96),Z4969,Z7602,(R u96 Z1451 96)⟩,⟨(R Z2185 u74 74),Z5457,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6272 u116 116),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z736,Z4148,(R (R Z7195 u74 74) u77 77),Z736⟩,⟨(R u32 Z1632 32),Z5065,(R Z7842 u116 116),(R u32 Z1632 32)⟩,⟨Z2311,Z5717,Z2311,Z2311⟩,⟨Z3109,(R Z6548 u116 116),Z3109,Z3109⟩⟩,⟨⟨Z1023,Z4668,Z7307,Z1023⟩,⟨(R Z1867 u116 116),Z5189,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u48 Z2457 48),Z5866,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3318,(R (R Z6749 u74 74) u77 77),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3620,(R Z6912 u74 74),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1330 u25 25),Z4905,Z7496,(R Z1330 u25 25)⟩,⟨(R u48 Z2047 48),Z5327,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2780,(R Z6148 u116 116),Z2780,Z2780⟩⟩,⟨⟨Z545,Z3859,Z7085,Z545⟩,⟨(R (R Z1516 u77 77) u85 85),Z4992,Z7624,(R (R Z1516 u77 77) u85 85)⟩,⟨Z2209,Z5493,Z2209,Z2209⟩,⟨Z2991,(R Z6318 u77 77),Z2991,Z2991⟩⟩,⟨⟨(R Z771 u77 77),Z4240,(R Z7217 u74 74),(R Z771 u77 77)⟩,⟨(R u96 Z1652 96),Z5089,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2343 u77 77),Z5749,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3155,Z6596,Z3155,Z3155⟩⟩,⟨⟨(R u21 Z1102 21),Z4753,Z7354,(R u21 Z1102 21)⟩,⟨Z1918,Z5220,Z1918,Z1918⟩,⟨(R u112 Z2480 112),Z5951,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3392,(R Z6773 u116 116),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3399,(R Z6784 u77 77),(R u65 Z30 65)⟩,⟨Z1137,Z4760,Z7361,Z1137⟩,⟨Z1924,Z5230,Z1924,Z1924⟩,⟨(R u112 Z2485 112),(R Z5964 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z334,Z3652,Z6919,Z334⟩,⟨(R u89 Z1340 89),Z4913,Z7523,(R u89 Z1340 89)⟩,⟨(R u112 Z2064 112),Z5353,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2785,(R Z6172 u74 74),Z2785,Z2785⟩⟩,⟨⟨(R Z559 u67 67),Z3864,Z7090,(R Z559 u67 67)⟩,⟨(R u32 Z1523 32),Z4997,Z7734,(R u32 Z1523 32)⟩,⟨Z2223,Z5499,Z2223,Z2223⟩,⟨Z2996,(R (R Z6328 u77 77) u116 116),Z2996,Z2996⟩⟩,⟨⟨Z777,Z4276,(R Z7222 u74 74),Z777⟩,⟨(R u96 Z1657 96),Z5101,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2348,Z5760,Z2348,Z2348⟩,⟨Z3165,(R Z6608 u116 116),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3449,Z6810,(R u2 Z154 2)⟩,⟨(R u119 Z1184 119),Z4793,(R Z7404 u77 77),(R u119 Z1184 119)⟩,⟨Z1957,Z5260,Z1957,Z1957⟩,⟨(R u51 (R u49 Z2577 49) 51),Z6022,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨Z359,Z3680,Z6964,Z359⟩,⟨Z1395,Z4933,Z7543,Z1395⟩,⟨Z2116,Z5389,Z2116,Z2116⟩,⟨Z2840,(R Z6202 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z621,Z3882,Z7143,Z621⟩,⟨(R u96 Z1561 96),Z5026,(R Z7756 u116 116),(R u96 Z1561 96)⟩,⟨Z2240,Z5582,Z2240,Z2240⟩,⟨Z3037,(R Z6378 u116 116),Z3037,Z3037⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4432,(R Z7262 u74 74),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1762 u66 66),Z5140,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2386 112),Z5807,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3206,(R Z6670 u116 116),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3517,Z6854,(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1232 96),Z4848,(R Z7446 u77 77),(R u96 Z1232 96)⟩,⟨Z1990,Z5280,Z1990,Z1990⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6063,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z392,Z3735,Z7007,Z392⟩,⟨(R u32 Z1424 32),Z4949,Z7589,(R u32 Z1424 32)⟩,⟨Z2159,Z5430,Z2159,Z2159⟩,⟨(R u113 Z2933 113),(R Z6232 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z692,Z4072,(R Z7181 u74 74),Z692⟩,⟨(R u96 Z1602 96),Z5053,(R Z7786 u116 116),(R u96 Z1602 96)⟩,⟨(R u112 Z2279 112),Z5666,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3078,Z6432,Z3078,Z3078⟩⟩,⟨⟨Z992,Z4588,(R (R Z7282 u74 74) u116 116),Z992⟩,⟨Z1843,Z5167,Z1843,Z1843⟩,⟨(R u112 Z2428 112),Z5848,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3256,(R Z6725 u116 116),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3572,Z6894,(R Z294 u66 66)⟩,⟨(R u89 Z1296 89),Z4881,(R Z7471 u77 77),(R u89 Z1296 89)⟩,⟨(R u119 Z2020 119),Z5308,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2769,Z6108,Z2769,Z2769⟩⟩,⟨⟨Z518,Z3828,(R Z7045 u74 74),Z518⟩,⟨Z1466,Z4974,Z7607,Z1466⟩,⟨Z2191,Z5472,Z2191,Z2191⟩,⟨Z2976,Z6288,Z2976,Z2976⟩⟩,⟨⟨Z741,Z4172,(R (R Z7201 u74 74) u77 77),Z741⟩,⟨(R u32 Z1640 32),Z5070,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2316,Z5724,Z2316,Z2316⟩,⟨Z3132,Z6562,Z3132,Z3132⟩⟩,⟨⟨(R Z1039 u116 116),Z4708,(R Z7314 u116 116),(R Z1039 u116 116)⟩,⟨Z1873,Z5196,Z1873,Z1873⟩,⟨(R u48 Z2466 48),Z5871,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3328,(R Z6756 u74 74),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3427,Z6793,(R u2 (R u1 Z37 1) 2)⟩,⟨Z1141,Z4765,(R Z7377 u116 116),Z1141⟩,⟨Z1932,Z5236,Z1932,Z1932⟩,⟨(R u113 Z2509 113),Z5974,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z341,Z3658,(R Z6939 u77 77),Z341⟩,⟨(R Z1359 u74 74),Z4921,Z7528,(R Z1359 u74 74)⟩,⟨(R u112 Z2071 112),Z5365,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 Z2821 119),(R Z6178 u74 74),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z564 u67 67),Z3870,Z7099,(R Z564 u67 67)⟩,⟨(R u32 Z1533 32),Z5002,Z7739,(R u32 Z1533 32)⟩,⟨Z2228,Z5505,Z2228,Z2228⟩,⟨(R u51 Z3004 51),(R Z6340 u77 77),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4312,(R Z7248 u74 74),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5110,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2352 48),Z5772,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3176,(R Z6630 u116 116),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z161,Z3455,Z6815,Z161⟩,⟨(R Z1195 u85 85),Z4804,(R Z7409 u77 77),(R Z1195 u85 85)⟩,⟨Z1963,Z5264,Z1963,Z1963⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6034 u74 74),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z372,Z3699,Z6969,Z372⟩,⟨(R u89 Z1399 89),Z4937,Z7547,(R u89 Z1399 89)⟩,⟨Z2134,Z5401,Z2134,Z2134⟩,⟨(R Z2864 u55 55),(R Z6206 u74 74),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3886,Z7156,(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1574 32),Z5031,Z7766,(R u32 Z1574 32)⟩,⟨(R u48 Z2248 48),Z5599,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3047 u115 115),Z6390,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4452,(R (R Z7266 u74 74) u116 116),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5144,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2390 112),Z5813,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3211,Z6686,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z262,Z3524,Z6864,Z262⟩,⟨(R u96 Z1241 96),Z4854,(R Z7451 u77 77),(R u96 Z1241 96)⟩,⟨Z2004,Z5287,Z2004,Z2004⟩,⟨Z2748,(R Z6078 u116 116),Z2748,Z2748⟩⟩,⟨⟨Z405,Z3759,Z7017,Z405⟩,⟨(R u32 Z1431 32),Z4956,Z7594,(R u32 Z1431 32)⟩,⟨Z2165,Z5438,Z2165,Z2165⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6244,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z697,Z4100,(R Z7186 u74 74),Z697⟩,⟨(R u96 Z1606 96),Z5057,Z7796,(R u96 Z1606 96)⟩,⟨(R u112 Z2286 112),Z5692,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3099 u116 116),Z6534,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z1010,Z4616,(R Z7291 u74 74),Z1010⟩,⟨Z1848,Z5176,Z1848,Z1848⟩,⟨(R u112 Z2432 112),Z5857,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6735,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3613,(R Z6903 u74 74),(R Z299 u66 66)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z4893,(R (R Z7478 u77 77) u116 116),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R u48 Z2032 48),Z5312,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2773,Z6118,Z2773,Z2773⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3832,(R Z7051 u74 74),(R (R Z533 u3 3) u9 9)⟩,⟨(R u21 Z1480 21),Z4979,Z7615,(R u21 Z1480 21)⟩,⟨Z2200,Z5478,Z2200,Z2200⟩,⟨Z2983,(R Z6296 u77 77),Z2983,Z2983⟩⟩,⟨⟨Z746,Z4204,(R Z7207 u74 74),Z746⟩,⟨(R u96 Z1645 96),Z5074,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2327,Z5733,Z2327,Z2327⟩,⟨Z3141,Z6574,Z3141,Z3141⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4740,Z7323,(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1899,Z5202,Z1899,Z1899⟩,⟨(R u112 Z2473 112),(R Z5887 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3337,(R Z6761 u74 74),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3434,Z6799,(R u2 (R u1 Z41 1) 2)⟩,⟨(R Z1145 u85 85),Z4773,(R Z7387 u116 116),(R Z1145 u85 85)⟩,⟨Z1946,Z5245,Z1946,Z1946⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z5994,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨(R Z348 u67 67),Z3665,Z6950,(R Z348 u67 67)⟩,⟨Z1377,Z4925,Z7532,Z1377⟩,⟨Z2083,Z5375,Z2083,Z2083⟩,⟨(R u119 Z2828 119),(R Z6183 u74 74),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z590,Z3874,Z7128,Z590⟩,⟨(R u96 Z1547 96),Z5011,Z7746,(R u96 Z1547 96)⟩,⟨Z2232,Z5516,Z2232,Z2232⟩,⟨(R u51 Z3016 51),(R Z6348 u77 77),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4344,(R Z7252 u74 74),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5119,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2362 48),Z5784,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3182,Z6641,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z187,Z3465,Z6841,Z187⟩,⟨(R u32 Z1209 32),Z4811,(R Z7415 u77 77),(R u32 Z1209 32)⟩,⟨Z1970,Z5268,Z1970,Z1970⟩,⟨(R u51 Z2636 51),(R Z6042 u77 77),(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨Z378,Z3706,Z6994,Z378⟩,⟨Z1404,Z4941,(R Z7552 u116 116),Z1404⟩,⟨Z2141,Z5414,Z2141,Z2141⟩,⟨(R u119 Z2870 119),(R Z6215 u74 74),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z671,Z4012,Z7170,Z671⟩,⟨(R u32 Z1578 32),Z5036,Z7774,(R u32 Z1578 32)⟩,⟨(R u48 Z2255 48),Z5617,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3052,Z6410,Z3052,Z3052⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4512,(R Z7271 u74 74),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5150,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2404 48),Z5818,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R Z3235 u55 55),Z6708,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z276,Z3531,(R Z6869 u116 116),Z276⟩,⟨(R u96 Z1247 96),Z4865,(R (R Z7455 u77 77) u116 116),(R u96 Z1247 96)⟩,⟨Z2010,Z5296,Z2010,Z2010⟩,⟨(R (R Z2755 u50 50) u53 53),Z6084,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u2 Z470 2),Z3763,(R Z7024 u116 116),(R u2 Z470 2)⟩,⟨(R u96 Z1445 96),Z4966,Z7598,(R u96 Z1445 96)⟩,⟨Z2179,Z5453,Z2179,Z2179⟩,⟨Z2962,Z6260,Z2962,Z2962⟩⟩,⟨⟨(R Z723 u74 74),Z4128,(R (R Z7192 u74 74) u77 77),(R Z723 u74 74)⟩,⟨(R u32 Z1628 32),Z5061,(R Z7822 u116 116),(R u32 Z1628 32)⟩,⟨Z2306,Z5706,Z2306,Z2306⟩,⟨(R Z3104 u116 116),Z6541,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z1017,Z4652,(R Z7298 u77 77),Z1017⟩,⟨Z1859,Z5184,Z1859,Z1859⟩,⟨(R u112 Z2436 112),Z5863,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6742 u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z310,Z3617,(R Z6909 u74 74),Z310⟩,⟨Z1327,Z4902,Z7493,Z1327⟩,⟨(R u48 Z2041 48),Z5321,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2777,Z6138,Z2777,Z2777⟩⟩,⟨⟨Z541,Z3848,(R (R Z7076 u77 77) u116 116),Z541⟩,⟨(R Z1489 u25 25),Z4985,(R Z7620 u116 116),(R Z1489 u25 25)⟩,⟨Z2204,Z5482,Z2204,Z2204⟩,⟨Z2988,(R Z6312 u77 77),Z2988,Z2988⟩⟩,⟨⟨Z767,Z4228,(R Z7212 u74 74),Z767⟩,⟨(R u96 Z1649 96),Z5080,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2335,Z5745,Z2335,Z2335⟩,⟨Z3152,Z6584,Z3152,Z3152⟩⟩,⟨⟨Z1095,Z4750,Z7330,Z1095⟩,⟨Z1907,Z5215,Z1907,Z1907⟩,⟨(R u112 Z2477 112),Z5942,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3385,Z6766,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3443,Z6804,(R u2 (R u1 Z45 1) 2)⟩,⟨(R u21 Z1151 21),Z4782,(R Z7398 u77 77),(R u21 Z1151 21)⟩,⟨Z1953,Z5256,Z1953,Z1953⟩,⟨(R u113 Z2556 113),(R Z6008 u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z353,Z3672,Z6956,Z353⟩,⟨(R Z1382 u25 25),Z4929,Z7537,(R Z1382 u25 25)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5381,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z6195 u74 74),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨(R Z613 u74 74),Z3878,Z7132,(R Z613 u74 74)⟩,⟨(R u96 Z1557 96),Z5018,Z7751,(R u96 Z1557 96)⟩,⟨Z2236,Z5541,Z2236,Z2236⟩,⟨Z3029,Z6370,Z3029,Z3029⟩⟩,⟨⟨Z920,Z4384,(R Z7257 u74 74),Z920⟩,⟨Z1755,Z5133,Z1755,Z1755⟩,⟨(R u112 Z2376 112),Z5797,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3192,(R Z6656 u116 116),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3503,Z6847,(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1218 32),Z4817,(R Z7421 u77 77),(R u32 Z1218 32)⟩,⟨Z1974,Z5274,Z1974,Z1974⟩,⟨Z2648,Z6048,Z2648,Z2648⟩⟩,⟨⟨Z385,Z3716,Z7000,Z385⟩,⟨Z1413,Z4945,Z7558,Z1413⟩,⟨Z2153,Z5422,Z2153,Z2153⟩,⟨(R u113 Z2924 113),(R Z6224 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z679,Z4032,(R Z7175 u74 74),Z679⟩,⟨(R u32 Z1582 32),Z5046,Z7781,(R u32 Z1582 32)⟩,⟨(R u112 Z2269 112),Z5646,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3073,Z6420,Z3073,Z3073⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4564,(R Z7277 u74 74),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1822,Z5158,Z1822,Z1822⟩,⟨(R u48 Z2408 48),Z5835,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u119 Z3251 119),Z6718,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨Z287,Z3542,Z6876,Z287⟩,⟨(R u89 Z1286 89),Z4873,(R Z7461 u77 77),(R u89 Z1286 89)⟩,⟨Z2016,Z5303,Z2016,Z2016⟩,⟨Z2762,Z6098,Z2762,Z2762⟩⟩,⟨⟨Z475,Z3816,(R Z7039 u74 74),Z475⟩,⟨(R u96 Z1452 96),Z4970,Z7603,(R u96 Z1452 96)⟩,⟨(R Z2186 u74 74),Z5458,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6274,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z737,Z4152,(R (R (R Z7196 u74 74) u77 77) u116 116),Z737⟩,⟨(R u32 Z1633 32),Z5066,Z7852,(R u32 Z1633 32)⟩,⟨Z2312,Z5718,Z2312,Z2312⟩,⟨Z3115,Z6550,Z3115,Z3115⟩⟩,⟨⟨Z1027,Z4672,Z7310,Z1027⟩,⟨(R Z1868 u116 116),Z5191,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u48 Z2458 48),Z5867,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3320,(R Z6750 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3632,(R Z6914 u74 74),(R (R Z323 u3 3) u5 5)⟩,⟨Z1333,Z4907,Z7498,Z1333⟩,⟨(R u48 Z2048 48),Z5330,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2781,Z6160,Z2781,Z2781⟩⟩,⟨⟨Z548,Z3860,Z7086,Z548⟩,⟨Z1519,Z4993,Z7625,Z1519⟩,⟨Z2210,Z5494,Z2210,Z2210⟩,⟨Z2992,(R Z6320 u77 77),Z2992,Z2992⟩⟩,⟨⟨(R Z772 u77 77),Z4248,(R Z7218 u74 74),(R Z772 u77 77)⟩,⟨(R u96 Z1653 96),Z5091,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2344 u77 77),Z5750,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3156,Z6600,Z3156,Z3156⟩⟩,⟨⟨(R u21 Z1105 21),Z4754,Z7355,(R u21 Z1105 21)⟩,⟨Z1919,Z5221,Z1919,Z1919⟩,⟨(R u112 Z2481 112),Z5954,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3393,Z6777,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3422,(R Z6786 u77 77),(R u65 Z32 65)⟩,⟨Z1138,Z4761,(R Z7364 u116 116),Z1138⟩,⟨Z1927,Z5231,Z1927,Z1927⟩,⟨(R u112 Z2487 112),Z5966,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z335,Z3653,Z6922,Z335⟩,⟨(R u89 Z1342 89),Z4915,Z7524,(R u89 Z1342 89)⟩,⟨(R u112 Z2065 112),Z5357,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2786,(R (R Z6174 u74 74) u77 77),Z2786,Z2786⟩⟩,⟨⟨(R Z560 u67 67),Z3866,Z7093,(R Z560 u67 67)⟩,⟨(R u32 Z1530 32),Z4999,(R Z7735 u116 116),(R u32 Z1530 32)⟩,⟨Z2224,Z5501,Z2224,Z2224⟩,⟨Z2997,(R Z6330 u77 77),Z2997,Z2997⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4280,(R Z7224 u74 74),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1658 96),Z5104,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2349 48),Z5768,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3166,Z6612,Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z158,Z3451,Z6811,Z158⟩,⟨(R u119 Z1192 119),Z4794,(R (R Z7405 u77 77) u116 116),(R u119 Z1192 119)⟩,⟨Z1958,Z5261,Z1958,Z1958⟩,⟨(R u51 (R u49 Z2578 49) 51),Z6028,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨Z360,Z3684,(R Z6965 u116 116),Z360⟩,⟨Z1396,Z4934,Z7544,Z1396⟩,⟨Z2130,Z5392,Z2130,Z2130⟩,⟨Z2852,(R Z6203 u74 74),Z2852,Z2852⟩⟩,⟨⟨Z622,Z3883,(R Z7146 u116 116),Z622⟩,⟨Z1570,Z5028,(R Z7757 u116 116),Z1570⟩,⟨Z2241,Z5583,Z2241,Z2241⟩,⟨Z3041,(R Z6380 u116 116),Z3041,Z3041⟩⟩,⟨⟨(R Z931 u81 81),Z4436,(R Z7263 u74 74),(R Z931 u81 81)⟩,⟨(R Z1763 u66 66),Z5141,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2387 112),Z5809,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3207,(R Z6672 u116 116),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z247,Z3519,(R Z6857 u116 116),Z247⟩,⟨(R u96 Z1235 96),Z4850,(R (R Z7447 u77 77) u116 116),(R u96 Z1235 96)⟩,⟨(R Z1998 u55 55),Z5282,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6066,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z401,Z3741,Z7008,Z401⟩,⟨(R u32 Z1425 32),Z4950,Z7590,(R u32 Z1425 32)⟩,⟨Z2161,Z5432,Z2161,Z2161⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z6234 u77 77),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z693,Z4084,(R (R Z7182 u74 74) u116 116),Z693⟩,⟨(R u96 Z1603 96),Z5054,Z7789,(R u96 Z1603 96)⟩,⟨(R u112 Z2280 112),Z5671,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3081,Z6440,Z3081,Z3081⟩⟩,⟨⟨Z993,Z4596,(R Z7285 u74 74),Z993⟩,⟨Z1844,Z5171,Z1844,Z1844⟩,⟨(R u112 Z2429 112),Z5849,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3260,Z6729,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3575,(R Z6895 u116 116),(R Z295 u66 66)⟩,⟨(R u89 Z1299 89),Z4884,(R Z7472 u77 77),(R u89 Z1299 89)⟩,⟨Z2021,Z5309,Z2021,Z2021⟩,⟨Z2770,(R Z6110 u77 77),Z2770,Z2770⟩⟩,⟨⟨Z519,Z3829,(R Z7046 u74 74),Z519⟩,⟨(R u21 Z1474 21),Z4976,Z7610,(R u21 Z1474 21)⟩,⟨Z2192,Z5473,Z2192,Z2192⟩,⟨Z2978,Z6290,Z2978,Z2978⟩⟩,⟨⟨Z742,Z4188,(R Z7202 u74 74),Z742⟩,⟨(R u32 Z1642 32),Z5071,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2318,Z5725,Z2318,Z2318⟩,⟨Z3133,Z6564,Z3133,Z3133⟩⟩,⟨⟨(R Z1040 u116 116),Z4720,Z7315,(R Z1040 u116 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5197,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u48 Z2468 48),Z5872,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3331,(R Z6757 u74 74),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3430,Z6796,(R u2 (R u1 Z38 1) 2)⟩,⟨(R Z1142 u85 85),Z4766,Z7378,(R Z1142 u85 85)⟩,⟨Z1934,Z5242,Z1934,Z1934⟩,⟨(R u113 Z2515 113),Z5978,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z342,Z3660,(R Z6941 u77 77),Z342⟩,⟨Z1360,Z4922,Z7529,Z1360⟩,⟨(R u112 Z2073 112),Z5368,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 Z2822 119),(R Z6179 u74 74),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z565,Z3871,(R Z7101 u116 116),Z565⟩,⟨(R u32 Z1534 32),Z5004,Z7740,(R u32 Z1534 32)⟩,⟨Z2229,Z5506,Z2229,Z2229⟩,⟨Z3005,(R Z6342 u77 77),Z3005,Z3005⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4320,(R Z7249 u74 74),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5114,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2359 48),Z5781,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3179,(R Z6632 u116 116),Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z184,Z3456,Z6816,Z184⟩,⟨Z1201,Z4805,(R Z7410 u77 77),Z1201⟩,⟨Z1966,Z5265,Z1966,Z1966⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6035 u74 74),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z374,Z3701,Z6970,Z374⟩,⟨(R u89 Z1400 89),Z4938,Z7549,(R u89 Z1400 89)⟩,⟨Z2135,Z5410,Z2135,Z2135⟩,⟨(R Z2865 u55 55),(R Z6208 u74 74),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3976,(R Z7160 u116 116),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),Z5033,Z7768,(R u32 Z1575 32)⟩,⟨(R u48 Z2249 48),Z5600,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3049 u115 115),Z6396,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z936,Z4468,(R Z7267 u74 74),Z936⟩,⟨Z1796,Z5145,Z1796,Z1796⟩,⟨Z2401,Z5814,Z2401,Z2401⟩,⟨(R Z3232 u55 55),Z6688,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩⟩,⟨⟨⟨Z263,Z3525,Z6866,Z263⟩,⟨(R u96 Z1242 96),Z4857,(R Z7452 u77 77),(R u96 Z1242 96)⟩,⟨(R u119 Z2006 119),Z5290,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2749,(R Z6079 u116 116),Z2749,Z2749⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3760,Z7019,(R u89 (R u65 Z446 65) 89)⟩,⟨(R u32 Z1432 32),Z4958,Z7595,(R u32 Z1432 32)⟩,⟨Z2167,Z5442,Z2167,Z2167⟩,⟨Z2946,Z6254,Z2946,Z2946⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4104,(R Z7187 u74 74),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1607 96),Z5058,Z7801,(R u96 Z1607 96)⟩,⟨(R u112 Z2287 112),Z5697,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3100 u116 116),Z6536,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z1014,Z4620,(R Z7292 u74 74),Z1014⟩,⟨Z1851,Z5177,Z1851,Z1851⟩,⟨(R u112 Z2433 112),Z5859,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6738,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z300,Z3614,(R Z6904 u74 74),Z300⟩,⟨(R u89 (R Z1305 u81 81) 89),Z4896,(R Z7486 u77 77),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R u48 Z2035 48),Z5316,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2774,Z6120,Z2774,Z2774⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3842,(R Z7062 u116 116),(R (R Z534 u3 3) u9 9)⟩,⟨(R u21 Z1481 21),Z4981,Z7616,(R u21 Z1481 21)⟩,⟨Z2201,Z5479,Z2201,Z2201⟩,⟨Z2984,(R Z6298 u77 77),Z2984,Z2984⟩⟩,⟨⟨Z747,Z4212,(R Z7208 u74 74),Z747⟩,⟨(R u96 Z1646 96),Z5077,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2329,Z5738,Z2329,Z2329⟩,⟨Z3146,Z6576,Z3146,Z3146⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4745,Z7325,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1901,Z5203,Z1901,Z1901⟩,⟨(R u112 Z2474 112),(R Z5895 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3339,(R Z6762 u74 74),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3436,(R Z6800 u116 116),(R u2 (R u1 Z42 1) 2)⟩,⟨(R Z1146 u85 85),Z4774,Z7390,(R Z1146 u85 85)⟩,⟨Z1948,Z5247,Z1948,Z1948⟩,⟨(R u113 Z2553 113),Z5996,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3666,Z6951,(R Z349 u67 67)⟩,⟨Z1379,Z4926,(R Z7533 u116 116),Z1379⟩,⟨Z2084,Z5376,Z2084,Z2084⟩,⟨(R u119 Z2829 119),(R Z6184 u74 74),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z591,Z3875,Z7129,Z591⟩,⟨(R u96 Z1548 96),Z5013,Z7747,(R u96 Z1548 96)⟩,⟨Z2233,Z5520,Z2233,Z2233⟩,⟨Z3018,Z6350,Z3018,Z3018⟩⟩,⟨⟨Z883,Z4352,(R Z7254 u74 74),Z883⟩,⟨Z1749,Z5122,Z1749,Z1749⟩,⟨(R u48 Z2363 48),Z5785,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3184,Z6648,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3467,(R Z6842 u116 116),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1210 32),Z4812,(R Z7416 u77 77),(R u32 Z1210 32)⟩,⟨Z1971,Z5269,Z1971,Z1971⟩,⟨Z2645,(R Z6044 u77 77),Z2645,Z2645⟩⟩,⟨⟨Z379,Z3708,(R Z6995 u116 116),Z379⟩,⟨Z1405,Z4942,(R Z7554 u116 116),Z1405⟩,⟨Z2144,Z5415,Z2144,Z2144⟩,⟨(R u119 Z2876 119),(R Z6216 u74 74),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z676,Z4016,Z7172,Z676⟩,⟨(R u32 Z1579 32),Z5042,Z7775,(R u32 Z1579 32)⟩,⟨(R u48 Z2259 48),Z5620,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3054,Z6414,Z3054,Z3054⟩⟩,⟨⟨Z967,Z4528,(R (R Z7272 u74 74) u116 116),Z967⟩,⟨Z1818,Z5152,Z1818,Z1818⟩,⟨(R u48 Z2405 48),Z5822,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R Z3236 u55 55),Z6712,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z277,Z3533,(R Z6871 u116 116),Z277⟩,⟨(R u89 Z1281 89),Z4867,(R Z7456 u77 77),(R u89 Z1281 89)⟩,⟨(R u119 Z2013 119),Z5297,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6090,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z471,Z3764,(R Z7025 u116 116),Z471⟩,⟨(R u96 Z1446 96),Z4967,(R Z7599 u116 116),(R u96 Z1446 96)⟩,⟨Z2183,Z5455,Z2183,Z2183⟩,⟨Z2965,Z6264,Z2965,Z2965⟩⟩,⟨⟨Z724,Z4132,(R (R Z7193 u74 74) u77 77),Z724⟩,⟨(R u32 Z1629 32),Z5062,Z7832,(R u32 Z1629 32)⟩,⟨Z2308,Z5707,Z2308,Z2308⟩,⟨Z3105,Z6544,Z3105,Z3105⟩⟩,⟨⟨Z1018,Z4656,(R Z7299 u77 77),Z1018⟩,⟨(R Z1865 u116 116),Z5185,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2437 112),Z5864,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6746,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z320,Z3618,(R Z6910 u74 74),Z320⟩,⟨(R Z1328 u25 25),Z4903,Z7494,(R Z1328 u25 25)⟩,⟨(R u48 Z2044 48),Z5322,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2778,Z6140,Z2778,Z2778⟩⟩,⟨⟨Z542,Z3852,(R Z7080 u77 77),Z542⟩,⟨(R u89 Z1499 89),Z4986,(R Z7621 u116 116),(R u89 Z1499 89)⟩,⟨Z2205,Z5483,Z2205,Z2205⟩,⟨Z2989,(R Z6314 u77 77),Z2989,Z2989⟩⟩,⟨⟨Z768,Z4232,(R Z7213 u74 74),Z768⟩,⟨(R u96 Z1650 96),Z5083,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2338,Z5746,Z2338,Z2338⟩,⟨Z3153,Z6592,Z3153,Z3153⟩⟩,⟨⟨(R u21 Z1099 21),Z4751,Z7331,(R u21 Z1099 21)⟩,⟨Z1911,Z5217,Z1911,Z1911⟩,⟨(R u112 Z2478 112),Z5946,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3388,Z6769,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3445,Z6805,Z141⟩,⟨(R u21 Z1160 21),Z4783,(R Z7401 u77 77),(R u21 Z1160 21)⟩,⟨Z1954,Z5257,Z1954,Z1954⟩,⟨(R u113 Z2557 113),Z6012,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z354,Z3675,Z6957,Z354⟩,⟨(R u89 Z1388 89),Z4930,Z7538,(R u89 Z1388 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5382,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z6196 u74 74),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨(R Z614 u74 74),Z3879,Z7135,(R Z614 u74 74)⟩,⟨(R u96 Z1558 96),Z5019,Z7752,(R u96 Z1558 96)⟩,⟨Z2237,Z5543,Z2237,Z2237⟩,⟨Z3031,Z6371,Z3031,Z3031⟩⟩,⟨⟨Z922,Z4396,(R Z7258 u74 74),Z922⟩,⟨Z1759,Z5137,Z1759,Z1759⟩,⟨(R u112 Z2377 112),Z5800,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3193,(R Z6664 u116 116),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3510,Z6848,(R u65 Z221 65)⟩,⟨(R u32 Z1219 32),Z4824,(R Z7422 u77 77),(R u32 Z1219 32)⟩,⟨Z1975,Z5276,Z1975,Z1975⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6050,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z386,Z3719,Z7001,Z386⟩,⟨(R u32 Z1414 32),Z4946,Z7560,(R u32 Z1414 32)⟩,⟨Z2154,Z5423,Z2154,Z2154⟩,⟨(R u113 Z2927 113),(R Z6226 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z680,Z4056,(R Z7178 u74 74),Z680⟩,⟨(R u96 Z1599 96),Z5049,(R Z7782 u116 116),(R u96 Z1599 96)⟩,⟨(R u112 Z2273 112),Z5649,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3074,(R Z6426 u116 116),Z3074,Z3074⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4568,(R (R Z7278 u74 74) u116 116),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1828,Z5160,Z1828,Z1828⟩,⟨(R u48 Z2409 48),Z5837,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u119 Z3252 119),Z6721,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨Z288,Z3543,Z6881,Z288⟩,⟨(R u89 Z1290 89),Z4874,(R (R Z7462 u77 77) u116 116),(R u89 Z1290 89)⟩,⟨(R u119 Z2017 119),Z5304,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2763,Z6100,Z2763,Z2763⟩⟩,⟨⟨(R u2 Z477 2),Z3823,(R Z7040 u74 74),(R u2 Z477 2)⟩,⟨(R u96 Z1456 96),Z4971,Z7604,(R u96 Z1456 96)⟩,⟨(R Z2187 u74 74),Z5459,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6276,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z738,Z4156,(R (R Z7197 u74 74) u77 77),Z738⟩,⟨(R u32 Z1635 32),Z5067,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2313,Z5720,Z2313,Z2313⟩,⟨Z3121,Z6552,Z3121,Z3121⟩⟩,⟨⟨Z1029,Z4688,Z7311,Z1029⟩,⟨(R Z1869 u116 116),Z5192,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u48 Z2461 48),Z5868,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3322,(R Z6751 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3635,(R Z6915 u74 74),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1335 89),Z4909,Z7499,(R u89 Z1335 89)⟩,⟨(R u48 Z2050 48),Z5335,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2782,Z6164,Z2782,Z2782⟩⟩,⟨⟨Z550,Z3861,Z7087,Z550⟩,⟨(R u32 Z1520 32),Z4994,Z7630,(R u32 Z1520 32)⟩,⟨Z2212,Z5495,Z2212,Z2212⟩,⟨Z2993,(R Z6322 u77 77),Z2993,Z2993⟩⟩,⟨⟨(R Z773 u77 77),Z4256,(R Z7219 u74 74),(R Z773 u77 77)⟩,⟨(R u96 Z1654 96),Z5093,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2345 u77 77),Z5751,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3157,Z6603,Z3157,Z3157⟩⟩,⟨⟨Z1121,Z4755,(R Z7356 u116 116),Z1121⟩,⟨Z1920,Z5224,Z1920,Z1920⟩,⟨(R u112 Z2482 112),Z5956,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3394,(R Z6779 u77 77),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3424,(R (R Z6787 u77 77) u116 116),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z1139,Z4763,Z7368,Z1139⟩,⟨Z1930,Z5233,Z1930,Z1930⟩,⟨(R u113 Z2507 113),Z5968,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z336,Z3654,(R Z6932 u77 77),Z336⟩,⟨Z1348,Z4916,(R Z7525 u116 116),Z1348⟩,⟨(R u112 Z2067 112),Z5362,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2815 119),(R (R Z6175 u74 74) u77 77),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨(R Z562 u67 67),Z3868,Z7097,(R Z562 u67 67)⟩,⟨(R u32 Z1531 32),Z5000,Z7736,(R u32 Z1531 32)⟩,⟨Z2226,Z5502,Z2226,Z2226⟩,⟨Z2998,(R Z6332 u77 77),Z2998,Z2998⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4288,(R Z7225 u74 74),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5106,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2350 48),Z5770,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3167,Z6624,Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z159,Z3452,(R Z6812 u116 116),Z159⟩,⟨(R u119 Z1193 119),Z4799,(R Z7406 u77 77),(R u119 Z1193 119)⟩,⟨Z1959,Z5262,Z1959,Z1959⟩,⟨(R u51 (R u49 Z2579 49) 51),Z6030,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨Z365,Z3688,Z6966,Z365⟩,⟨(R u89 Z1397 89),Z4935,Z7545,(R u89 Z1397 89)⟩,⟨Z2131,Z5396,Z2131,Z2131⟩,⟨Z2853,(R Z6204 u74 74),Z2853,Z2853⟩⟩,⟨⟨Z628,Z3884,Z7150,Z628⟩,⟨Z1572,Z5029,(R Z7758 u116 116),Z1572⟩,⟨Z2242,Z5586,Z2242,Z2242⟩,⟨Z3044,Z6381,Z3044,Z3044⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4444,(R Z7264 u74 74),(R (R Z932 u66 66) u81 81)⟩,⟨Z1765,Z5142,Z1765,Z1765⟩,⟨(R u112 Z2388 112),Z5810,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3208,Z6680,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3521,Z6861,(R u2 Z258 2)⟩,⟨(R u96 Z1236 96),Z4851,(R Z7448 u77 77),(R u96 Z1236 96)⟩,⟨Z1999,Z5283,Z1999,Z1999⟩,⟨(R u113 Z2724 113),Z6072,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z403,Z3756,Z7011,Z403⟩,⟨(R u32 Z1426 32),Z4951,(R Z7591 u116 116),(R u32 Z1426 32)⟩,⟨Z2162,Z5434,Z2162,Z2162⟩,⟨(R u113 Z2936 113),(R Z6236 u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z694,Z4092,(R Z7183 u74 74),Z694⟩,⟨(R u96 Z1604 96),Z5055,Z7790,(R u96 Z1604 96)⟩,⟨(R u112 Z2281 112),Z5679,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3082,Z6442,Z3082,Z3082⟩⟩,⟨⟨Z999,Z4600,(R Z7286 u74 74),Z999⟩,⟨Z1845,Z5172,Z1845,Z1845⟩,⟨(R u112 Z2430 112),Z5850,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3264,(R Z6731 u74 74),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3589,Z6899,(R Z296 u66 66)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z4887,(R Z7473 u77 77),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u119 Z2022 119),Z5310,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2771,(R Z6112 u77 77),Z2771,Z2771⟩⟩,⟨⟨Z522,Z3830,(R (R Z7047 u74 74) u116 116),Z522⟩,⟨(R u21 Z1475 21),Z4977,Z7611,(R u21 Z1475 21)⟩,⟨Z2193,Z5475,Z2193,Z2193⟩,⟨Z2979,Z6292,Z2979,Z2979⟩⟩,⟨⟨Z743,Z4192,(R Z7205 u74 74),Z743⟩,⟨(R u96 Z1643 96),Z5072,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2319,Z5727,Z2319,Z2319⟩,⟨Z3134,Z6568,Z3134,Z3134⟩⟩,⟨⟨(R Z1041 u116 116),Z4732,Z7317,(R Z1041 u116 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5198,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u48 Z2471 48),Z5879,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3333,(R (R Z6758 u74 74) u116 116),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3432,Z6797,(R u2 (R u1 Z39 1) 2)⟩,⟨(R Z1143 u85 85),Z4767,(R Z7385 u116 116),(R Z1143 u85 85)⟩,⟨Z1937,Z5243,Z1937,Z1937⟩,⟨(R u113 Z2516 113),Z5990,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z346,Z3661,Z6946,Z346⟩,⟨Z1368,Z4923,Z7530,Z1368⟩,⟨(R u112 Z2074 112),Z5371,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 Z2823 119),(R Z6180 u74 74),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z567,Z3872,Z7104,Z567⟩,⟨(R u32 Z1535 32),Z5006,Z7741,(R u32 Z1535 32)⟩,⟨Z2230,Z5507,Z2230,Z2230⟩,⟨Z3006,(R Z6344 u77 77),Z3006,Z3006⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4332,(R Z7250 u74 74),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1712,Z5116,Z1712,Z1712⟩,⟨(R u48 Z2360 48),Z5782,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3180,Z6634,Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z185,Z3460,Z6817,Z185⟩,⟨(R u32 Z1203 32),Z4807,(R Z7413 u77 77),(R u32 Z1203 32)⟩,⟨Z1968,Z5266,Z1968,Z1968⟩,⟨(R u51 Z2633 51),(R Z6036 u74 74),(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z375,Z3703,Z6992,Z375⟩,⟨(R u89 Z1401 89),Z4939,Z7550,(R u89 Z1401 89)⟩,⟨Z2136,Z5411,Z2136,Z2136⟩,⟨Z2866,(R (R Z6210 u74 74) u116 116),Z2866,Z2866⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3984,(R Z7161 u116 116),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1576 32),Z5034,Z7769,(R u32 Z1576 32)⟩,⟨(R u48 Z2253 48),Z5603,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3050 u115 115),Z6398,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z941,Z4488,(R Z7269 u74 74),Z941⟩,⟨(R (R Z1814 u67 67) u115 115),Z5146,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2402 48),Z5815,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R Z3233 u55 55),Z6703,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨(R u2 Z264 2),Z3528,Z6867,(R u2 Z264 2)⟩,⟨(R u96 Z1244 96),Z4858,(R Z7453 u77 77),(R u96 Z1244 96)⟩,⟨Z2007,Z5292,Z2007,Z2007⟩,⟨Z2750,(R Z6080 u116 116),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z447 65),Z3761,Z7020,(R u65 Z447 65)⟩,⟨(R u96 Z1440 96),Z4960,Z7596,(R u96 Z1440 96)⟩,⟨Z2170,Z5443,Z2170,Z2170⟩,⟨Z2958,Z6256,Z2958,Z2958⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4120,(R (R Z7188 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1608 96),Z5059,(R Z7806 u116 116),(R u96 Z1608 96)⟩,⟨Z2295,Z5701,Z2295,Z2295⟩,⟨Z3101,Z6538,Z3101,Z3101⟩⟩,⟨⟨Z1015,Z4624,(R Z7293 u77 77),Z1015⟩,⟨Z1853,Z5178,Z1853,Z1853⟩,⟨(R u112 Z2434 112),Z5860,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6739,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z308,Z3615,(R Z6907 u74 74),Z308⟩,⟨(R u89 (R Z1306 u81 81) 89),Z4897,Z7491,(R u89 (R Z1306 u81 81) 89)⟩,⟨(R u48 Z2038 48),Z5318,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2775,Z6130,Z2775,Z2775⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3843,(R Z7068 u77 77),(R (R Z536 u3 3) u9 9)⟩,⟨Z1482,Z4982,Z7617,Z1482⟩,⟨Z2202,Z5480,Z2202,Z2202⟩,⟨Z2985,(R Z6300 u77 77),Z2985,Z2985⟩⟩,⟨⟨Z748,Z4216,(R (R Z7209 u74 74) u116 116),Z748⟩,⟨(R u96 Z1647 96),Z5078,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2332,Z5743,Z2332,Z2332⟩,⟨Z3147,(R Z6578 u116 116),Z3147,Z3147⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4746,(R Z7326 u116 116),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1905,Z5205,Z1905,Z1905⟩,⟨(R u112 Z2475 112),(R Z5930 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3341,(R Z6763 u74 74),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3437,Z6801,(R u2 (R u1 Z43 1) 2)⟩,⟨Z1147,Z4775,Z7395,Z1147⟩,⟨Z1950,Z5248,Z1950,Z1950⟩,⟨(R u113 Z2554 113),Z6004,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3668,Z6952,(R Z351 u67 67)⟩,⟨Z1380,Z4927,Z7534,Z1380⟩,⟨(R (R Z2105 u9 9) u33 33),Z5379,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u119 Z2833 119),(R Z6193 u74 74),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z600,Z3876,Z7130,Z600⟩,⟨(R u96 Z1549 96),Z5014,(R Z7748 u116 116),(R u96 Z1549 96)⟩,⟨Z2234,Z5537,Z2234,Z2234⟩,⟨(R Z3022 u57 57),Z6362,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z894,Z4368,(R Z7255 u74 74),Z894⟩,⟨Z1750,Z5127,Z1750,Z1750⟩,⟨(R u48 Z2364 48),Z5786,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3189,Z6652,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3488,Z6843,(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1215 32),Z4815,(R (R Z7417 u77 77) u116 116),(R u32 Z1215 32)⟩,⟨Z1972,Z5271,Z1972,Z1972⟩,⟨Z2646,Z6045,Z2646,Z2646⟩⟩,⟨⟨Z380,Z3710,Z6998,Z380⟩,⟨Z1406,Z4943,(R Z7555 u116 116),Z1406⟩,⟨Z2145,Z5417,Z2145,Z2145⟩,⟨(R Z2892 u116 116),(R Z6221 u74 74),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z677,Z4024,(R (R Z7173 u74 74) u77 77),Z677⟩,⟨(R u32 Z1580 32),Z5044,(R Z7776 u116 116),(R u32 Z1580 32)⟩,⟨(R u48 Z2260 48),Z5624,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3067,Z6416,Z3067,Z3067⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4536,(R Z7273 u74 74),(R (R Z983 u67 67) u81 81)⟩,⟨Z1819,Z5156,Z1819,Z1819⟩,⟨(R u48 Z2406 48),Z5830,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u119 Z3248 119),Z6713,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨Z282,Z3536,(R Z6872 u116 116),Z282⟩,⟨(R u89 Z1283 89),Z4868,(R Z7459 u77 77),(R u89 Z1283 89)⟩,⟨Z2014,Z5298,Z2014,Z2014⟩,⟨(R (R Z2757 u50 50) u53 53),Z6092,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z472,Z3810,Z7029,Z472⟩,⟨(R u96 Z1450 96),Z4968,Z7600,(R u96 Z1450 96)⟩,⟨(R Z2184 u74 74),Z5456,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6270 u116 116),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z735,Z4140,(R (R Z7194 u74 74) u77 77),Z735⟩,⟨(R u32 Z1631 32),Z5064,(R Z7835 u116 116),(R u32 Z1631 32)⟩,⟨Z2310,Z5712,Z2310,Z2310⟩,⟨Z3108,(R Z6546 u116 116),Z3108,Z3108⟩⟩,⟨⟨Z1021,Z4664,(R (R Z7301 u77 77) u116 116),Z1021⟩,⟨Z1866,Z5186,Z1866,Z1866⟩,⟨(R u48 Z2456 48),Z5865,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6748 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3619,(R (R Z6911 u74 74) u116 116),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1329 u25 25),Z4904,(R Z7495 u116 116),(R Z1329 u25 25)⟩,⟨(R u48 Z2045 48),Z5324,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2779,(R Z6146 u116 116),Z2779,Z2779⟩⟩,⟨⟨Z544,Z3854,Z7082,Z544⟩,⟨(R u89 Z1505 89),Z4991,(R Z7622 u116 116),(R u89 Z1505 89)⟩,⟨Z2208,Z5487,Z2208,Z2208⟩,⟨Z2990,(R Z6316 u77 77),Z2990,Z2990⟩⟩,⟨⟨Z769,Z4236,(R Z7214 u74 74),Z769⟩,⟨(R u96 Z1651 96),Z5087,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2342,Z5748,Z2342,Z2342⟩,⟨Z3154,Z6594,Z3154,Z3154⟩⟩,⟨⟨(R u21 Z1101 21),Z4752,Z7353,(R u21 Z1101 21)⟩,⟨Z1912,Z5219,Z1912,Z1912⟩,⟨(R u112 Z2479 112),Z5950,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3390,Z6772,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z3446,Z6808,(R u2 Z152 2)⟩,⟨(R Z1173 u55 55),Z4784,(R Z7402 u77 77),(R Z1173 u55 55)⟩,⟨Z1955,Z5258,Z1955,Z1955⟩,⟨(R u113 Z2558 113),Z6018,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z356,Z3677,Z6961,Z356⟩,⟨(R u89 Z1390 89),Z4931,Z7539,(R u89 Z1390 89)⟩,⟨Z2110,Z5385,Z2110,Z2110⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z6198 u74 74),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z616,Z3880,(R Z7139 u116 116),Z616⟩,⟨(R u96 Z1559 96),Z5020,Z7753,(R u96 Z1559 96)⟩,⟨Z2238,Z5548,Z2238,Z2238⟩,⟨Z3032,Z6372,Z3032,Z3032⟩⟩,⟨⟨Z924,Z4400,(R (R Z7259 u74 74) u116 116),Z924⟩,⟨(R Z1760 u66 66),Z5138,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2378 112),Z5801,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3202,(R Z6666 u116 116),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3512,(R Z6850 u116 116),(R u65 Z227 65)⟩,⟨(R u32 Z1221 32),Z4827,(R Z7444 u77 77),(R u32 Z1221 32)⟩,⟨Z1976,Z5277,Z1976,Z1976⟩,⟨(R u113 Z2712 113),Z6052,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z389,Z3724,(R Z7003 u116 116),Z389⟩,⟨(R u32 Z1419 32),Z4947,Z7566,(R u32 Z1419 32)⟩,⟨Z2156,Z5427,Z2156,Z2156⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z6228 u74 74),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z681,Z4060,(R Z7179 u74 74),Z681⟩,⟨(R u96 Z1600 96),Z5050,(R Z7784 u116 116),(R u96 Z1600 96)⟩,⟨(R u112 Z2274 112),Z5652,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3075,(R Z6428 u116 116),Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4572,(R (R Z7280 u74 74) u116 116),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1834,Z5163,Z1834,Z1834⟩,⟨(R u48 Z2410 48),Z5844,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u119 Z3254 119),Z6722,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨Z289,Z3564,Z6883,Z289⟩,⟨(R u89 Z1292 89),Z4875,(R Z7466 u77 77),(R u89 Z1292 89)⟩,⟨Z2018,Z5305,Z2018,Z2018⟩,⟨Z2764,(R Z6102 u74 74),Z2764,Z2764⟩⟩,⟨⟨Z478,Z3826,(R Z7043 u74 74),Z478⟩,⟨(R u96 Z1457 96),Z4972,Z7605,(R u96 Z1457 96)⟩,⟨(R Z2188 u74 74),Z5463,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z2973,Z6284,Z2973,Z2973⟩⟩,⟨⟨Z739,Z4164,(R (R Z7199 u74 74) u77 77),Z739⟩,⟨(R u32 Z1636 32),Z5068,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2314,Z5722,Z2314,Z2314⟩,⟨(R (R Z3130 u53 53) u57 57),Z6557,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z1036,Z4692,Z7312,Z1036⟩,⟨(R Z1870 u116 116),Z5194,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u48 Z2462 48),Z5869,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3324,(R Z6754 u74 74),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z329,Z3639,(R Z6916 u74 74),Z329⟩,⟨(R u89 Z1337 89),Z4910,Z7500,(R u89 Z1337 89)⟩,⟨(R u112 Z2058 112),Z5337,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2783,Z6168,Z2783,Z2783⟩⟩,⟨⟨Z554,Z3862,Z7088,Z554⟩,⟨(R u32 Z1521 32),Z4995,Z7631,(R u32 Z1521 32)⟩,⟨Z2217,Z5497,Z2217,Z2217⟩,⟨Z2994,(R Z6324 u77 77),Z2994,Z2994⟩⟩,⟨⟨(R Z774 u77 77),Z4264,(R Z7220 u74 74),(R Z774 u77 77)⟩,⟨(R u96 Z1655 96),Z5097,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2346 u77 77),Z5752,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3158,Z6604,Z3158,Z3158⟩⟩,⟨⟨Z1133,Z4757,Z7359,Z1133⟩,⟨Z1922,Z5225,Z1922,Z1922⟩,⟨(R u112 Z2483 112),Z5958,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3395,(R Z6780 u77 77),Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41402 ok41402)
