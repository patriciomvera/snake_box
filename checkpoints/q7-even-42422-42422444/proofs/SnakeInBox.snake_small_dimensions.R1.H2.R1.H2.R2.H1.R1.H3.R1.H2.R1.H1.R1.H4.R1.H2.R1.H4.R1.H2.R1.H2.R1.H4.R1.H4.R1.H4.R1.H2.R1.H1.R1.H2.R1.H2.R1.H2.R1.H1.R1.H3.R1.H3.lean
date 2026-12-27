import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s13212 : Store4 := (node (node (node (node (node (lf 90119) (lf 118211661586583) (lf 7379508364282998194206) (lf 6567806580245934718990)) (node (lf 13745439023113) (lf 17047617710) (lf 725162012908371982) (lf 1098960780235423766)) (node (lf 16174686353) (lf 3482023) (lf 8657895462) (lf 137447141310502)) (node (lf 5839052807) (lf 3309933) (lf 6979485704) (lf 945864780378947654))) (node (node (lf 22541666230281) (lf 16846119115) (lf 9371864818334892130348) (lf 945838390622994452)) (node (lf 270367) (lf 68727597867061) (lf 93469293232148) (lf 115454224154660)) (node (lf 30239992635415) (lf 3490077) (lf 141299190104114) (lf 129749620686886)) (node (lf 1486230763086635018) (lf 3342715) (lf 97859890626568) (lf 1486230763086635018))) (node (node (lf 43431850270731) (lf 2105567) (lf 9150539935839179931724) (lf 801734195516096532)) (node (lf 10846928735012546469894) (lf 69827377979451) (lf 88520752922646) (lf 108858631045156)) (node (lf 12550824107) (lf 3277107) (lf 108862456528966) (lf 945849385739649066)) (node (lf 13893198023) (lf 9371864802941729341456) (lf 1125997771565187080) (lf 13893198023))) (node (node (lf 46732801187861) (lf 7584161865) (lf 10805583892) (lf 115455700910100)) (node (lf 102266259734699) (lf 1056893) (lf 129753177489444) (lf 97861098684454)) (node (lf 2105533) (lf 3244363) (lf 141304022384744) (lf 891810589734125618)) (node (lf 185823505596499) (lf 7600959361861928157208) (lf 1107963581577723918) (lf 185823505596499)))) (node (node (node (lf 2617319431) (lf 9076770979996205891734) (lf 7600878300367170224158) (lf 78072305451022)) (node (lf 12483543196) (lf 1153054011597390000) (lf 801729253887852558) (lf 945838390623371286)) (node (lf 168229171789875) (lf 3326217) (lf 135250735710246) (lf 1062958370958917670)) (node (lf 14362935495) (lf 3482023) (lf 801723200399654920) (lf 1107994367903989830))) (node (node (lf 9740205152083657170950) (lf 6241755165) (lf 8855392017465150701620) (lf 115454224138260)) (node (lf 1319069) (lf 1135043461982617780) (lf 17247535124) (lf 135247849373732)) (node (lf 855785096552530070) (lf 3260709) (lf 97867340251186) (lf 1099008059235991590)) (node (lf 13826097355) (lf 3383707) (lf 115454224154632) (lf 13826097355))) (node (node (lf 43432789794827) (lf 2105561) (lf 9298140910026889052236) (lf 1107978974740693012)) (node (lf 57727112241189) (lf 139105067032763) (lf 141297311350806) (lf 134148204068900)) (node (lf 9224227824150620029098) (lf 3350935) (lf 111061479784522) (lf 7748524317148222898218)) (node (lf 7583965263) (lf 7526983234382605828120) (lf 909835981346619400) (lf 7583965263))) (node (node (lf 17044108140551) (lf 62129453998121) (lf 10804822024) (lf 137447141605396)) (node (lf 1417261) (lf 2105597) (lf 141298653020198) (lf 97863514603558)) (node (lf 2105521) (lf 3457357) (lf 675618010907656200) (lf 1107983372787712050)) (node (lf 48933972369477) (lf 9371864807339775852568) (lf 78072305188878) (lf 48933972369477)))) (node (node (node (lf 4764852231) (lf 8120901657) (lf 9298059825442386935848) (lf 7748524301755060109326)) (node (lf 1279055281669775380) (lf 2007219) (lf 909815644944941070) (lf 945838392099880982)) (node (lf 29140480991253) (lf 3277077) (lf 93469293445162) (lf 945866977925742630)) (node (lf 40136939708425) (lf 3211639) (lf 97859890610184) (lf 1107996566927245386))) (node (node (lf 1417361) (lf 8523603999) (lf 9371864833728054919240) (lf 4563714068)) (node (lf 160531650773029) (lf 8523800631) (lf 141301337702420) (lf 891806189405683748)) (node (lf 8120639541) (lf 3162411) (lf 108862456250436) (lf 1126035154961088550)) (node (lf 59928820162635) (lf 7822122127965194256400) (lf 135247849373704) (lf 59928820162635))) (node (node (lf 113261375897743) (lf 9445732885817342951584) (lf 9298276018015710412876) (lf 111055641018388)) (node (lf 12349472937) (lf 68727732084845) (lf 93469293232164) (lf 93463052107814)) (node (lf 8389107757) (lf 3178821) (lf 115459526295634) (lf 909820590197129258)) (node (lf 14027432137) (lf 7379481339386699038744) (lf 1126010965704917000) (lf 14027432137))) (node (node (lf 47832447000599) (lf 68727060930605) (lf 10805084168) (lf 765694402843951126)) (node (lf 1062952877965025450) (lf 3195139) (lf 17247535142) (lf 1125997771565187110)) (node (lf 1459212463857270853) (lf 3293523) (lf 78072305008648) (lf 945866977925742660)) (node (lf 64327135043605) (lf 7379454319987958022172) (lf 891790796242862094) (lf 64327135043605)))) (node (node (node (lf 13745036271623) (lf 67626072694859) (lf 9150566937645734903848) (lf 1098956382189453326)) (node (lf 10551960982613844549646) (lf 2056403) (lf 10804822036) (lf 97859890626596)) (node (lf 103366442524850) (lf 3375389) (lf 909820591874850858) (lf 1062964968028782630)) (node (lf 1663051) (lf 3449251) (lf 6979616776) (lf 1663051))) (node (node (lf 13758734493) (lf 761937) (lf 9372026963314640552008) (lf 6979633172)) (node (lf 2751782919) (lf 113643749955258445145505848) (lf 137449758998548) (lf 97863514603556)) (node (lf 33539064487979) (lf 3326251) (lf 17247830084) (lf 801734199140040746)) (node (lf 15906480331) (lf 7822230214356251344912) (lf 909824986230177800) (lf 15906480331))) (node (node (lf 10035389090458612408334) (lf 974919) (lf 9150666044325327929434) (lf 945864778902454292)) (node (lf 1342097980676988938) (lf 9445872513900345000124) (lf 111061479538724) (lf 1062942977795899430)) (node (lf 96718788214909369626001440) (lf 3293509) (lf 1108000967859552338) (lf 9224480015829785559082)) (node (lf 50033618231379) (lf 7896017195049270280216) (lf 675618010907705358) (lf 50033618231379))) (node (node (lf 10256777044238889312262) (lf 138554573168812) (lf 10805379080) (lf 909809593067290646)) (node (lf 11745452175) (lf 3318163) (lf 141300800765990) (lf 6979878950)) (node (lf 1630279) (lf 3318163) (lf 2550300680) (lf 137447141605444)) (node (lf 1761367) (lf 9150485866255372320796) (lf 1062927584633077774) (lf 1761367))))) (node (node (node (node (lf 17314168838) (lf 135804116164759) (lf 7822230222052832739358) (lf 765690008958222350)) (node (lf 48929945346069) (lf 16107815086) (lf 88520215789582) (lf 1107967979624382486)) (node (lf 1466419) (lf 3547567) (lf 17247830054) (lf 909835981346619430)) (node (lf 12027664488512367419398) (lf 3342701) (lf 134148203380744) (lf 8707809067571555745862))) (node (node (lf 40134926016521) (lf 9224371956933029675210) (lf 7896026217641687826484) (lf 1098960780235292692)) (node (lf 270365) (lf 68727329169461) (lf 141298653020180) (lf 6979633188)) (node (lf 65424633258023) (lf 3359007) (lf 891810593559330866) (lf 134148204068902)) (node (lf 1486237360156401674) (lf 3391869) (lf 4563714056) (lf 1486237360156401674))) (node (node (lf 17043571204103) (lf 1826977) (lf 9298113888429124780108) (lf 891806189405683732)) (node (lf 26940786663461) (lf 68727731871803) (lf 891801246972297238) (lf 111057654333476)) (node (lf 138001260109995) (lf 3309875) (lf 141300532576326) (lf 93465468239914)) (node (lf 113813078204559) (lf 7379400274593406222360) (lf 6979878920) (lf 113813078204559))) (node (node (lf 1243022086335823893) (lf 8121032777) (lf 88520215609352) (lf 1098993765584617492)) (node (lf 11678351531) (lf 1056889) (lf 134151224066084) (lf 891810587452260390)) (node (lf 1515681) (lf 3260747) (lf 1157560360003092588) (lf 909824988243640370)) (node (lf 120410953392339) (lf 7822320290746845429784) (lf 1125977980355641358) (lf 120410953392339)))) (node (node (node (lf 4764803079) (lf 9076798001593970114710) (lf 7379508369780556333096) (lf 1107963581578117134)) (node (lf 14631026844) (lf 2023669) (lf 88520216051726) (lf 1098960780235669526)) (node (lf 168229171806259) (lf 3440913) (lf 141303753916454) (lf 1098987168514752550)) (node (lf 14362984647) (lf 3178869) (lf 1125982378402168840) (lf 1126008766681907270))) (node (node (lf 2885804043) (lf 8389369885) (lf 9298113875234985246772) (lf 6979616788)) (node (lf 1319065) (lf 2023543) (lf 108862456250388) (lf 137447141064740)) (node (lf 1107989974287311026) (lf 3309861) (lf 1062947379399721010) (lf 1126029657402867750)) (node (lf 14631403723) (lf 7379382255796850196496) (lf 6979633160) (lf 14631403723))) (node (node (lf 95668115996815) (lf 1777825) (lf 9150666036628746534988) (lf 909824986230177812)) (node (lf 57727112241161) (lf 16846119099) (lf 1062938032812687382) (lf 135247849914404)) (node (lf 4094124077) (lf 3375425) (lf 111059332300874) (lf 891806191687614506)) (node (lf 5436448841) (lf 7822131139562495524888) (lf 1062958370958917640) (lf 5436448841))) (node (node (lf 30238650343447) (lf 66527500509225) (lf 10804838408) (lf 1126034055449444372)) (node (lf 59926403964965) (lf 2105593) (lf 97867339808806) (lf 1062947375842476070)) (node (lf 2105505) (lf 3162451) (lf 78067875823624) (lf 1125997771565629490)) (node (lf 64327135158341) (lf 9372026936926361485336) (lf 765690004797440014) (lf 64327135158341)))) (node (node (node (lf 2617434119) (lf 14564384969) (lf 9371846801737359360040) (lf 891790798524825614)) (node (lf 1279072873855819796) (lf 2056439) (lf 88520216346638) (lf 9002956946363166375958)) (node (lf 64324987412517) (lf 3293461) (lf 891806195512819754) (lf 111057654333478)) (node (lf 57729259970569) (lf 3252619) (lf 4563697672) (lf 1108000964973756498))) (node (node (lf 1417373) (lf 14967070935) (lf 8855419050058031251528) (lf 108856349081620)) (node (lf 160532187643941) (lf 7986667575) (lf 129753177489428) (lf 945849385739436068)) (node (lf 3825541145) (lf 3244331) (lf 111061479538756) (lf 7305712387385840779306)) (node (lf 59928551710789) (lf 6715326490739862650896) (lf 137447141064712) (lf 59928551710789))) (node (node (lf 1187857) (lf 974953) (lf 9372062994310682837068) (lf 6979878932)) (node (lf 12349472937) (lf 114852675792889672658288700) (lf 97867339808804) (lf 891806189405683750)) (node (lf 8389107741) (lf 3195205) (lf 141301337882706) (lf 945849387216158762)) (node (lf 16174948553) (lf 6715425574329711493144) (lf 115455700910088) (lf 16174948553))) (node (node (lf 30238650327047) (lf 68726792233005) (lf 108862456250376) (lf 801723200399786006)) (node (lf 1433647) (lf 3227907) (lf 108862456250406) (lf 108856349327398)) (node (lf 178125984563269) (lf 3342675) (lf 1107963581577674760) (lf 111057654333508)) (node (lf 102762974726248130400632852) (lf 7379508363183486566428) (lf 909805195020779534) (lf 102762974726248130400632852)))) (node (node (node (lf 22541129293831) (lf 12765696389844770185290) (lf 9372026945722454507560) (lf 1107963581578412046)) (node (lf 10671546511) (lf 2056371) (lf 17247272980) (lf 4563714084)) (node (lf 134153036562613) (lf 3391773) (lf 945849391041364010) (lf 1098993765584617510)) (node (lf 50033081294923) (lf 3187075) (lf 134148203511816) (lf 50033081294923))) (node (node (lf 112161730035856) (lf 729169) (lf 9298276015816687157320) (lf 134148203528212)) (node (lf 3691372583) (lf 113643749955257345633878072) (lf 88520752660502) (lf 111055641018404)) (node (lf 34638576115755) (lf 3457325) (lf 141303619682372) (lf 9224173771055123808298)) (node (lf 1062970472298815690) (lf 7600878292670588829712) (lf 945853783786012680) (lf 1062970472298815690))) (node (node (lf 29139004497941) (lf 974887) (lf 9298276037806919712880) (lf 108858631045140)) (node (lf 1342104577746755594) (lf 2089087) (lf 115459526115364) (lf 1098971775351734310)) (node (lf 1564833) (lf 3342661) (lf 141303082745960) (lf 909824986230325298)) (node (lf 1522266157846528083) (lf 7379517368183718068248) (lf 78067875872782) (lf 1522266157846528083))) (node (node (lf 100066162573463) (lf 138554371571884) (lf 17247830024) (lf 945838390623125526)) (node (lf 855780697969082510) (lf 3326211) (lf 115459526115366) (lf 129749620391974)) (node (lf 5839069255) (lf 3408225) (lf 97859890479112) (lf 1108019656671526980)) (node (lf 47834326425623) (lf 9371864809538799108124) (lf 1098956382188912654) (lf 47834326425623))))) (node (node (node (node (lf 1006706695) (lf 135804116066455) (lf 7896017198347805163550) (lf 9076563774274997141518)) (node (lf 118759605141657) (lf 1974385) (lf 88520215805966) (lf 1125982378402299926)) (node (lf 32439284441139) (lf 3178761) (lf 129753177489446) (lf 945864778902454310)) (node (lf 117661570236615) (lf 3285391) (lf 135247849226248) (lf 9224317901636362715206))) (node (node (lf 40134926082057) (lf 6241869901) (lf 7822338320538517733428) (lf 2550431764)) (node (lf 270353) (lf 1675405039931916340) (lf 97867339808788) (lf 129749620146212)) (node (lf 65424633258007) (lf 3178789) (lf 909824992068845618) (lf 135247849914406)) (node (lf 1486237360290619402) (lf 3416479) (lf 108856349081608) (lf 1486237360290619402))) (node (node (lf 25840603766799) (lf 2105565) (lf 8855419052257054507084) (lf 909820588183601172)) (node (lf 31338833174565) (lf 69827243499579) (lf 909815645481811990) (lf 1107996566926999588)) (node (lf 16845856947) (lf 3326259) (lf 1107994370789785670) (lf 1107978974740906026)) (node (lf 13893197967) (lf 6641539518842936737816) (lf 135247849619464) (lf 13893197967))) (node (node (lf 1243039680132481045) (lf 66528037642313) (lf 10804690952) (lf 1108000964973576212)) (node (lf 12483657899) (lf 1056881) (lf 141303619682340) (lf 909824986230177830)) (node (lf 2105529) (lf 3293515) (lf 1157562559026380908) (lf 945853785262669874)) (node (lf 14698586323) (lf 7896107267041817853976) (lf 675618011981463566) (lf 14698586323)))) (node (node (node (lf 1543626759) (lf 5973401673) (lf 7822320299542938452008) (lf 1125977980356034574)) (node (lf 14631256220) (lf 2056437) (lf 141296774184974) (lf 1125982378402545686)) (node (lf 102816619602099) (lf 3457297) (lf 137449758998566) (lf 1107994367903711270)) (node (lf 1646665) (lf 3277173) (lf 2550431752) (lf 945866979402203210))) (node (node (lf 5033287691) (lf 14832853197) (lf 8043699252721969889338) (lf 93461307244564)) (node (lf 1319057) (lf 8523817079) (lf 111061479538708) (lf 801734195516096548)) (node (lf 9076653869361651925142) (lf 3326245) (lf 1098976176418750514) (lf 1108019656671526950)) (node (lf 14631420107) (lf 7822104113566684741648) (lf 129749620146184) (lf 14631420107))) (node (node (lf 113260302041231) (lf 2105553) (lf 9298239989218691383372) (lf 945853783786012692)) (node (lf 57727112224777) (lf 1144052860663316666) (lf 1098966829831716886) (lf 137447141605412)) (node (lf 4094074909) (lf 3473729) (lf 141300801011786) (lf 9224263843047671382058)) (node (lf 5436448785) (lf 7379454317788934766616) (lf 111057654333448) (lf 5436448785))) (node (node (lf 47830836387863) (lf 1941613) (lf 93469293232136) (lf 82465922514966)) (node (lf 11068532865974057410602) (lf 2105585) (lf 4563714081) (lf 1098976173398310950)) (node (lf 9445588753034933305504) (lf 3227987) (lf 891790796242665480) (lf 108858631045188)) (node (lf 46734814781461) (lf 9372080980121890029592) (lf 801718802353274894) (lf 46734814781461)))) (node (node (node (lf 4764917767) (lf 1794139) (lf 9298077839840896450600) (lf 909805197034340366)) (node (lf 1279072875734892573) (lf 2023635) (lf 141296774479886) (lf 1107967979624923158)) (node (lf 64324987412501) (lf 3326229) (lf 909820588183601185) (lf 1107996566926999590)) (node (lf 118761216090310) (lf 3408249) (lf 111055640756232) (lf 1108019656671527016))) (node (node (lf 1679517) (lf 778329) (lf 9150566955237920948296) (lf 111055640772628)) (node (lf 160532187676709) (lf 13798732086666477617206) (lf 134151224066068) (lf 93465468026916)) (node (lf 8120639513) (lf 3260715) (lf 115459526115396) (lf 7453286339975785627690)) (node (lf 59929625469003) (lf 7379409277394614468624) (lf 891806189405683720) (lf 59929625469003))) (node (node (lf 44531361898505) (lf 860231) (lf 9372081008709192351820) (lf 135247849619476)) (node (lf 1400875) (lf 114852675792889672121417788) (lf 10805084196) (lf 945849385739436070)) (node (lf 4228309023) (lf 3227973) (lf 1157554860700041298) (lf 1107978974741200938)) (node (lf 14027399313) (lf 7379508360984463310872) (lf 135247849914376) (lf 14027399313))) (node (node (lf 47830836371463) (lf 1639378441600868396) (lf 111061479538696) (lf 82467935797270)) (node (lf 26941189349391) (lf 3260675) (lf 141300532297766) (lf 111055641018406)) (node (lf 178126521434181) (lf 3424597) (lf 1125977980355592200) (lf 1107996566926999620)) (node (lf 120960776315090) (lf 7379517370382741323804) (lf 945833992576614414) (lf 120960776315090)))) (node (node (node (lf 22541666164743) (lf 14698569931) (lf 9372062974519473537064) (lf 82465922400276)) (node (lf 14966579343) (lf 1728691) (lf 10804838420) (lf 108856349081636)) (node (lf 1499191) (lf 3440925) (lf 141298653528106) (lf 1108000964973576230)) (node (lf 50032947060747) (lf 3219847) (lf 137447141048328) (lf 50032947060747))) (node (node (lf 17043571204107) (lf 106390194915959185433296928) (lf 9372062992111659581512) (lf 135247849373716)) (node (lf 3154436103) (lf 2056315) (lf 88520752676886) (lf 6979878948)) (node (lf 67623924949035) (lf 3162419) (lf 909835987185123398) (lf 891806189405896746)) (node (lf 1695823) (lf 7822320286348798918672) (lf 97863514603528) (lf 1695823))) (node (node (lf 46731190542357) (lf 581671) (lf 9372063014101892137072) (lf 111057654333460)) (node (lf 1342104577880973322) (lf 17114816759) (lf 10805379108) (lf 1107978974740693030)) (node (lf 2105535) (lf 3342663) (lf 135250735710312) (lf 97863514751026)) (node (lf 185823237144659) (lf 7527091320773662916632) (lf 78072305057806) (lf 185823237144659))) (node (node (lf 117658348617879) (lf 1135039063399170220) (lf 135250735710216) (lf 82470351716374)) (node (lf 3288702993) (lf 3350935) (lf 6979633185) (lf 134148203773990)) (node (lf 4899528711) (lf 3514795) (lf 4563566600) (lf 1126035154961088580)) (node (lf 65426781003799) (lf 7379454321087469649950) (lf 1107963581577871374) (lf 65426781003799))))) (node (node (node (node (lf 1543577607) (lf 9076798002144061571222) (lf 7527091324072197799966) (lf 801718805977251854)) (node (lf 14698373279) (lf 13577380161131920359472) (lf 765700456868823054) (lf 801723204023762966)) (node (lf 168228903354419) (lf 3211529) (lf 141303082745894) (lf 108858631045158)) (node (lf 13826064583) (lf 3457393) (lf 82465922400264) (lf 1062958370959196230))) (node (node (lf 9740205143287027277830) (lf 6241820701) (lf 9371864822732938641460) (lf 111055640756244)) (node (lf 1319071) (lf 1675407238955171892) (lf 10805084180) (lf 134148203528228)) (node (lf 135801968418967) (lf 3195173) (lf 945853789087875122) (lf 137447141605414)) (node (lf 120410416455883) (lf 3506557) (lf 111055640772616) (lf 120410416455883))) (node (node (lf 43432789811215) (lf 1810593) (lf 9150566957436944203852) (lf 93465468026900)) (node (lf 22542605918217) (lf 1702429936633724986) (lf 88520753217558) (lf 115455700910116)) (node (lf 16845856939) (lf 3359035) (lf 111057654333473) (lf 7453376411968333201450)) (node (lf 13893165199) (lf 7379409281792660979736) (lf 137447141310472) (lf 13893165199))) (node (node (lf 1243039680132513813) (lf 66528037642281) (lf 88520752545800) (lf 134148204068884)) (node (lf 12483674283) (lf 2105599) (lf 93469293232166) (lf 945853783786012710)) (node (lf 1450145) (lf 3342667) (lf 78066667864072) (lf 1098976173398753330)) (node (lf 14698602707) (lf 9298059816646293913624) (lf 78067876003854) (lf 14698602707)))) (node (node (node (lf 2617368583) (lf 8120901717) (lf 8043681228427855724584) (lf 7453376396575170412558)) (node (lf 1286173) (lf 2007251) (lf 891801246435426318) (lf 909809595080851478)) (node (lf 31339638579237) (lf 3178773) (lf 141304022384678) (lf 1126008766681628710)) (node (lf 57729259987013) (lf 3309941) (lf 93461307228168) (lf 9076743951245441122378))) (node (node (lf 5033517067) (lf 6376087639) (lf 9298077849736501100602) (lf 97859890626580)) (node (lf 29140078370853) (lf 8523800663) (lf 115459526115348) (lf 93463052107812)) (node (lf 1107989974287310998) (lf 3309863) (lf 1157559256599134258) (lf 1126034055449444390)) (node (lf 1679437) (lf 7379400270195359711248) (lf 134148203528200) (lf 1679437))) (node (node (lf 113261375783055) (lf 1712289) (lf 9372026965513663807564) (lf 97863514603540)) (node (lf 12349472937) (lf 2072701) (lf 10804838436) (lf 801734195516096550)) (node (lf 4094009373) (lf 3522881) (lf 1098989370558283850) (lf 7748542331546732412970)) (node (lf 14027448521) (lf 7379472332187444281368) (lf 1107996566926999560) (lf 14027448521))) (node (node (lf 30238247673863) (lf 68727060930637) (lf 97867339808776) (lf 909809593067274262)) (node (lf 15906218155) (lf 3162371) (lf 10805084198) (lf 1107983372787269670)) (node (lf 46734412161093) (lf 3277139) (lf 945833992576417800) (lf 1107994367903711300)) (node (lf 64327135158293) (lf 7379409283991684235292) (lf 78069889286158) (lf 64327135158293)))) (node (node (node (lf 4765048839) (lf 52232909905995) (lf 9371864816135868874792) (lf 945833994053369870)) (node (lf 1810589) (lf 2023603) (lf 88520752545812) (lf 93461307244580)) (node (lf 64324987297813) (lf 3326231) (lf 909820594022334506) (lf 115455700910118)) (node (lf 14497218761) (lf 3424633) (lf 115454224138248) (lf 1126035154961088616))) (node (node (lf 1679533) (lf 778321) (lf 9298239987019668127816) (lf 115454224154644)) (node (lf 3691323431) (lf 136905775308983) (lf 141303619682324) (lf 1098971775351734308)) (node (lf 1531963) (lf 3309867) (lf 141301337702468) (lf 7748434245155675324458)) (node (lf 12249124504285802504266) (lf 7379454313390888255504) (lf 93465468026888) (lf 12249124504285802504266))) (node (node (lf 10035244966473436872712) (lf 860199) (lf 9150666041026793046100) (lf 137447141310484)) (node (lf 32438613270539) (lf 114852675792886373586534460) (lf 108862456250404) (lf 93465468026918)) (node (lf 516145) (lf 3260741) (lf 1157559258746617938) (lf 1125993373519118378)) (node (lf 1728595) (lf 7822230218754297856024) (lf 1126035154961088520) (lf 1728595))) (node (node (lf 47832447049751) (lf 1639371844329504812) (lf 115459526115336) (lf 891795194289373206)) (node (lf 25841409253391) (lf 3293443) (lf 111061479538726) (lf 115454224400422)) (node (lf 178126521466949) (lf 3391835) (lf 2416082952) (lf 135247849914436)) (node (lf 134155184308437) (lf 7896107269240841109532) (lf 78072305205262) (lf 134155184308437)))) (node (node (node (lf 40133852209159) (lf 16846119123) (lf 9372080988917983051816) (lf 82467935666196)) (node (lf 1318945) (lf 2007157) (lf 17247289364) (lf 111055640772644)) (node (lf 34638307680295) (lf 3473693) (lf 97867339956274) (lf 1126015363751493670)) (node (lf 12175256455500821782538) (lf 3244411) (lf 93461307244552) (lf 12175256455500821782538))) (node (node (lf 25839664226315) (lf 1827033) (lf 9372081006510169096264) (lf 137447141064724)) (node (lf 3691307015) (lf 69827377979483) (lf 765700457405693974) (lf 137447141310500)) (node (lf 11585104751533025091626) (lf 3227955) (lf 945864784204152902) (lf 909820588183814186)) (node (lf 43435743043599) (lf 7896107262643771342864) (lf 1098976173398310920) (lf 43435743043599))) (node (node (lf 46732801155093) (lf 8121098345) (lf 9372081032898448162936) (lf 1107996566926999572)) (node (lf 102816082665643) (lf 2105473) (lf 17247830052) (lf 1125993373518610470)) (node (lf 1548449) (lf 3162443) (lf 141303753916520) (lf 1125997771565334578)) (node (lf 185823505580115) (lf 7527172385566955733016) (lf 1098956382188765198) (lf 185823505580115))) (node (node (lf 117659959279767) (lf 17047617742) (lf 88520215658510) (lf 1062931982679588886)) (node (lf 3288670225) (lf 3449251) (lf 10805379110) (lf 135247849619494)) (node (lf 5839118407) (lf 3539297) (lf 115454224007176) (lf 909835983359918150)) (node (lf 135804116164807) (lf 6715425577628246376478) (lf 1125977980355788814) (lf 135804116164807))))))
set_option maxRecDepth 524288 in
private def p13212 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbb417480fb04f205aa1d2c39b04ae13e207dc0fb05ad05760a383a881f705ac17682e702d2057407d81c704fd0e7612982570a150d7e0b9835f03410e6e1cd82d681bb1eec06e439b85da0b9c0e0827e858b0b1406e41db83d6076a1ccc29504450e4e10c81e0834300bc0d04391828e039a1c6c38b0aae07b425b438b83d607c4258438984ba128a1c3c1b903510946245848d04a105b626484c702d90cce1998374870b1eec06d4383800a0b8a1c0c1eb054d0d1e0f5863a82e305c41aa87b7034206f41a3818a86f7002409c437983f2062a1a5c25b069505c60b8818d03120d1e0fc834686ef07740c681f903110dd600382f286e306cc0bb436f81e60372171c2f3068a1edc171436982160d863d382f4869f0cc40bb42e385c606821a5c25904a61c1a052c299014a096c12987168693094c37c434783ba0db41b587b706a206841718170868b0cc40b9433f800e0bd219dc1a5068e077a04bc08b0152025c1284335818e02c2198c35100050296136825b01490c5e07580b4862b03dc06c4313800a1ee2188c7b90686041a04dc09b00950c260758307819a02c2181c1a505f707e40de818a85ef001c3dc42f18f620caa177c1c7030d0b8608882e085c706340de818685c3041c16cc33d0169029605282b984a61a8a080c1dd01eb1ecc0bb40a5814a094c14d86e8814b02941298720814b00bc07580f501b20cc41928253014a02d207ac10101d600bc07a80d9066a1e9c0838253014b044431c40a385c60ae2048c0a30121024e051809280af029402b4059814a0162169c2e105a50b5617082d482730d2409c42b586920d12144c349062d0a1e1a4831485070d24184427786f20c4a13ac38906d108f61c4833a842f0e641ba420f874a0dda0e4c385071906d61c2831083630e74183415987360e2a09dc37b0479000e177800282730bec00140a185e2000a04cc0a10131043e17482d882030494079825904a61c1c33e8101010e17da080c0eb005e04041bc832b066e036c08280b482030bdc0ac40f581e6096412987070a060cfc07a85f7038e013c141818703aa040414440f58606085c10a802f01d60a1c09d8139026e03d40da810f03ba0dc41bc83430361043e28084fd01e6056417882fb05ee0e741a4837907220e0c107810e82b316ac0028002821f0d0c1c08107021e056413b81c90341083e13a820f05b60ad2181c1e106de0e141b183030f410cfe0fc833f03150a1e085828701b50cfe0de802f036a0684181c1b30df106d61b08393067e06c60838113051a1c8a0acc1b5036206cc2768159047a0c0c1a7434186960562166c10b01ba0a1e1c38340850b026c0264281838e062a13ac2cd059e09d41428280810f071c1434051835a021c02843a981de039217ac2f500050e7e10a81370f590b5e16b84f504aa140a16bc25d04ae150a161c2eb05d210ec15f84348577099c20842a185420b5a132c41904ca103a13cc0df04f109a617582e705520aec161826908790ce6163839f03c10b1619c82c706920e82161c2eb05ce0aec20e428781360142042c2c505860212116c2e9004610bc15f842c83a307441168250826b04d40ba408585d20b9c175845f055205a40b284e7010a10fc1f680d3050d0e8e07584de86fb080403e4321874e0c361be832083c7078c0fa409581460252154c08502d2059427380d305510b5e27284b7022214ba0b5c2ed05ce0a02042c24902d6059404242bb85da0b9c15d826505ad0aee17682e7057610e2180c30106190c8e1d48322872b127c2b142df84321f0a16bc26b08350a1e20f8265050d0aee133841285530bb417582e708ba0fac20d843904d60a1e012847a826305dc068c7c70165008e17582e708a60bb4227813101a2105c13384e7006210c423d8023078104c609882e705d6114c174845505da113c0b48165084209c42ad826701a6105a0e4c1c9050d09f617582e904920914154828f03e908460b981358f8e02c2098c2e905da09f413682eb05ce114c22a82df049205ac0b2816100660fec16b808502620fa42138211026a0aec14f811a85af0bac173845305da113c13284e7086104c617582e708a604c41748455054209b416f824902d6059401983fb010a0aec10883e88577054c11582bb05ae0e541d283a28f9305dc1ad832d01691f1e195835986f20d623e2c02d03411f0e09e87ac8f8307843dfc00306de0e1417a44e9828a0222273c24d0492065a182c39b0609127e129855a8937045c05a44998432077a1cbc2ed05110dfe24d849902d90c0e181837e85ff0bfc1cb449d893a127c0b644a389ce13a40b64387870a0cd21a6c4a1094605b21a3c7b706d90c6e1d4834685bb0b7413f42e5874a0c6a143c2e5050e05641c3838906990e7e1b68393073d0be60ef8371054e0be41c747bd8f460692179c2f300051e7e01781a50f3e037217ec2fd06711eee19b87b980060be417b47b787260d82196c2fd06591ed619283308f670d441b5479980061e6405a430f87360c3a3d5c1090f56077a3d8c37906e11ebe1c2836e8f5b078408587ab86e20de41a1433d867a0c961cd83248f53044c08447a7870a0d023d2c1a30f47000c1b0839305e51e8601781a28f3f0cdc1b2c37906c90d7e1af835187360d423cec0b30f37000c3ccc32507360bba199c393066503460b4816501a1) (ReplayFast.packedGroup 6 0x4056847f003707140264001841602ac0538057078e02a41e1801b007a058c056815f0002120c0458089009a012c10a812f026e06f4079803707c601840f683d509b6046410e814109b21e7c2684037897602b4053804b01e601340de80a9011204dc045821501560f1c1258163048e056c0fa81e3043a0f9426c80770f3e0f6c26882650251000605580a700ae0f1c054801b007a092c05682470002118c01f804d011602240de8215026e00dc1f1817503ea0d6c10e828708ea01943cf811108da09942374037826e085405580a90786058c0af806103da0f5423b8119043a050423a879f08d9000605580a700ae0f1c05483c3003600f4000816302be022401b822700c20f5408c810d07b60554069814f01fa025418c831f06460c0404c823700b1034e02b801b000202d419381b10052033406384fe806f05d41a9835b03620a1c014806501fe053405783cf006e0f7c11481cd012a05a402c401b814e02a404480a70152022c09980ab014e0f1c05483c3025e08ac03083e303c60f9406983cd02c201d400d846681a7058c0b380d28457058c0af816701560f5408c810d045612ec23380d301560f3406384bc845702ac1ed80a7078e01cc0018305064a08ac1318469099e032c26e426380060c9405680a9068a02d40d7823f81d200ea115c029016611a2099c47109aa020c051812f0982001c00183050052031c277412f815602a41e18163014e057c03e807b03c60f8c030823f07a9028e05380a90111020e053827680af082c05380ab0586008402b846700fa11ac12e825b08e6081423e405f801e11aa02bc2c3004211ac02b822b00b601740ba835b058600840b180a70152057c009805f010600f412f840108da098c08c4083815a029c231804d04ba071c239403f815a029c079803f0096118a02bc2c301fe0084099822b02c6029c054815b07de0b5416082d708ce01a4036808308d604bc02f83f701920aac15b803d07f2015c05182ff06150b5e16a812708d6096c23e42c182c602a40af82c108dd017e05680a90272000c1a2835b064a06bc0ba803b00be03a405a42d58152029c1f780ab00f60fd40358466858708ac0b180a902ce0a8415f42c1823204441f9422b82c602a40b38469004208ac15fc0cf07e108ae2348081097600840b1816700b608ac067840a845702ac053807b02c602a40af822b02310aee1a8832502ea017c05942ad814e02a4154c13701110a8602e805b0109078e125824703c509de054808a847f043408c420b8496058c05380a9048e059c05584ef08e2135406784a7018e0fc41e6808100ba1304206808b03c601f20c7c193031e11ca00fc27706b21ee4032801f02e90826105823f04110a0e0ee827d8f6605d213cc213032d09ce0fd81dc846707ac13041a1830e062c11981a084e3051c046426f85060d6a0d0c2130341099e1aa87b70f89099605380a904c705040444261849a05da12fc02b02710926074822d04921222126c7b303bd092626980a9005a149428f80a70116085410e852708de12940f681df06d60c9419a84ea848b0524044424184ba148a116c0f9015a029c025422b821a02220f2c53d04ba13da0e8c22b04e6025419082d4812f08140c540238046025a0d0c02303a10586198817480470e6c01140fb816a034617881de810b03440ba4023810a008c154408581f60a6404240fb81f6093412281ba810b092412281f5010a0e9417682e902c20a6c13e838b034206cc254853b0a420454214826f0855068617582e908861104150842482d7087c0454165828e03920b0c16502c20a3408d416986020c7a042c0fb072a008c07d82930ac9008e0118295073a008c14a827880470e9404285530432008c28e82ed05ce05ac28180f904fe12540de802d001e1ef2042c1e5048a0af41208223074a03ec126816902ca021411681bb01a6086415f81a10731008e0b4816501a6008a0d0c0fb0aaa06cc29b40238046068410a81e505da0ba4273822d05860afc15d84368343008c15e82450482068411182950739068601180fb05da0bac12682450376097c01183a5034209820f0c1a5037a07840c541a18366095c278408585da0bac0b4816509ce10d421980d304ce0992011c2d7004606f42738186804703ec2ad83a5004606840d9853880470e9401782bd048a09041b382fd0046088c13180fb0ab60e941268245037614e40d9808484c7098c06d402386ce0bf414a855f01f6156c1d2802f05da0bac174824d048a06ec29c81b300460ab4228844b058209c406d4269840a04aa116c16902ca139c0698268810b04dc04282e900461124160822c84bf111c12f844485530aa42b0426181f609821e0c1eb02e90e8e3d3810687330bb417582e9089a1054133845084c703ec1d1855a806b00d404641e583ca098c154c2570a1d098e149839c84c3095c28341e584c2079413180fb05da0bac12682450376112a0f2c39907820b4413082a9057e0af417682eb04c61164122824104460bb417581e5051e115c0b7853a8783098417682eb05d20f021ccc26105da0bac17483990783098c22d439984c20aa415e82bf073107860fc81e0873303ec17682eb048a090412982630ac60e6422c43a5874a15321c6c117016509e62af825b0a0503ee07d827907510e2e1c6853b071614dc0f784a884f3)) (q (ReplayFast.packedGroup 6 0x94c31e42c58e46094c39642c38dd2094c37742c18326001c1a242bf84ae1e3215bc2570c2d036607580d883ff07fc14042ab84ae1d2a153c2570f010a9611080fc8547095c360418986b21ec40c48176835708840d542a183da09ba13fc2570e7109de12b876084eb095c3b140998f720262139c1b302e109be0e380e684db0dcc1ad81e884d709ac360414f82ee053c0ef426b84ae1a7212fc00d04bd09a60f781de84c707c41a7418181d204dc02b40d781ae04220acc1f102b105f60f6817d027205ea0bec18102fa0a0a028c05901f207140284261867a0422128c1ed02f5092612a8638847f097412a8722847b08840d6423b822202ca11cc1110f3108de19b80da81330cdc04c40178022005c2f7423584ba095437c423182220c5a115c2550dd108460c980cd042104c60f68111026108a615a83a0803b007403241cd832207b40e68174844f07bc099421784ba0954351420b800e1e6c18441fd83da0334003808103260434137802883e70d643d881e986ee05d20f2c193019a021200ac0150f710536097814d0be1078e12e861080ef06441a2407186b605d2036c42307fe01b41e9406b80e2101403583d880e301dc03883c483b702cc0e8c3a306510566192835102b202cc0ba826b054907361ab87af04e505ee1b9835b03ba05ec0ba41c98392096c12985f6839317f412b861a837717ec12b86188373095c30a41b78bce095c2f441a186ce068a0c4c19d03bd05a605b810682af0724194412f84ba04ba0aac1c1070d054e0f581ed0bbd053e10a814e82a307040d481a10359053e0d781aa829b095c3094135825e17c2099c7bf03bd04be12a85f6821f05440e8410d832605d207fc205031103f60dc81aa81f703a407240e7830e062c0c681f905050266015831480b303e407340558f5e00da01fc111016a0424074813701c900de0f681de8003091c121805503ae00041118037007e010607c8390807f02b4053804d038e00fa01bc05503ae091c12180010446029c0548059028e0222000c0ff01fa05e402081a700aa092c05680a70152093c10a803b01d20654000803701321354253808904ca04dc03a851e806f03a40bc819108c611a4232802b03da00dc07d8265049103fe0e2804081fb01040e2804101fa070424740fd808202a402a80a7042a00ac0e0853109ae12ac28981ed0112099409b852302221eaa07dc11101f503b60b180a702b602ac03d826900f9010605680a7009a03b407e849304ca14a40b1815f02ce056c27f825b04ba15742a08097025205b4090804081fb015405380a9049e059c10a825504ae13cc1c38221072e143413f82db06f20aa419c40ed8132092c12781970002061c01b818f0056124a06fc1eb04fa076a069c1fd0f5901260fc807c808302b40538041077600f42044041815a029c02080490765033e067854504b613ca067c25d04b2142204fc1ed04c102661258243049e091c128802b0a21025616882f8812702b4053804c812302b405381c3009901d6088805680c30b440f88117054d015602a806100ea0704125824f032e061a030c06100a901d603a824b049e0654048804308ed024610e805480eb015410e853e80c3087429a405d834e013202cc059005e00b424340598a2e00ac248405785b2042202ac05500ae00b424282570925015e27b82570a91015612580ad014e093c026822d038e07940178513032a144423680438322000201fc03f0085011e0888108808b029c055837c8087058c0af816702b60e24289403f805e079201bc513032211b200cc4fb04ba14fa000c0ad014e02a40558001075e0eac00c805d077a00dc0f1808a806f02b405383b501560eac05483af02c6057c0b3815b00fa0efc03684bb08ce130415080cd02d900660b1815f02b6059c1bf8465000200fc056816302ce033c1db400182c6057c0b3815b00021194253837f006e00640108055008a08e41138085026a053407e8047008600f402c81690121011e232802102c6059c0538046808b000401b8055014e02a4022808a80ab119401081630152059c15f40458002119401b80210032058c0b380a7008a011e06783fc808b129c0af816302ce056c1bf80ad014e02a41278247008600f423f8093009a012c044831f047a09d4022821101d2053c07e803b034e06ec256826d005e03b2022c163015a02a40af816702b606bc0e6803b01be0d34078802f04da06da021c0ad0152000c1a28325035e08fc0584037815602a41e1815f02c6059c0ad800106fe1194053808b0086089c01b40438156029c1e384a702c6057c0b3815b07c605d40f1835300fa0f940d8849700ea00a401fc0c7093900de05380a9011600dc10f816302be091c055803f053e046c08783d505460f9a01fc001015602a41e18093063e0c0418e821706320c8c01b81d7014e0f1c0f98235047600fc04c815700b100fe05380a901160874256821501560f1c021803d008e1ef201bc0a9014e0004044808b01560f1c1e184a70496090c0568247095e07d41f1822703d6024c18683a700aa088c01b803f008a011c25083d107c2037c0d3803a80ab0af416483e702a60b4a01fc001015602a41e1824b048e07d41f1822701260b9425784a703d2029c0448137011608541e3846108ca027c11084b9006e011401e8055058a08c409d4037814e) (q (ReplayFast.packedGroup 6 0x8e1258243014e093c021802280931e8c0cf4043848e0054021853303ae06bc12180a70152088c274851f01120b2c09b85110f420d8c3d382450211010e05380a9011600540d380430126122a021c015034e0004010800d0f8207e40fd818b0a61005600a81ab002a083c05380a902d60b2a014c007001a118a00ac029002a010c00c80ad0152057c0b3804904ca00f428d803b039a0554078404983c2010a014c015008609942884015855a012406a8021015a02a401d808301d2083c00080150122118c19980da802b020c0008021002a11cc014823680930084006802b055a02b4054803b01d20e12021c0a701520aa4010805f01060004021803d0a4a0b5427b404380ca01240418001042a00840218069094a00dc1b98139002613aa034c2cb0496091c0fa80690042056c0af818502ce058c24e40698042029c055803703da0dcc15a8139021601bc03983ca8087020c0008021015a02a4293803b01d2136c23b8043095d017e05380a902560194024805f036601a405680a9007603bc07484e10a560b84259406980ca008405680a9007603bc29581210a09017e00c816302b604a402f802109d601a400987a280d3016c0d1405f8042029c055805f00b6068c1b3813900de01cc1e4405f8042029c055810b080e0f741a180690f710126010851f09de080c051813705a9010e0038238802b005411b40218032010c2628021035e02b405480cf0981010e1018021035e006405680a9007612ec23380e90086130c04882bb06560c1c26340218032008426284c108ce010c26180910902001410180490689008600c8021099a0a3404180190332090c123822300420a3c266405b842a020a010c29f0042058c0af811a807b029c054807c804300840d7801900be120403f84c1053e092c05680a70152091c01d849703ee03a402d84bb08ce045c24d8403065600f400f40cf8366132c01d80ef041d008603f801909820a7c12582470156125c0fb805b02ee0d6c19684bb08ce045c1c6802107ad01fe00c84c103e2125a02fc01900fe024402f404380321304021846680ff08b4107407d843a022a02dc0ad015202ac1dc83b100b60eb202fc3470979012600c816302be059c0ad846702da064c260404582860162014c01905ee130a00dc0290005006600c82650035006600c80448037093c121801b0496029c011404589d603b4120401b815a029c03f801b00fa011405380ab0092017c067800f0012118a067c05f00fa049c1a6825b0ab1017e000821509f6121402f87c080ff01f412180a70152091c03f84e9044501fe03e8045814e01fc02280ce80fb029c054815f02b602240a48221041d010e125824f02f20654021407b814e02a40f3808a803300640818163014e056c055807b00f9074608881d08407029c054812b8002022a03dc07b040604aa0d8c0c70f3904761b087a8803306c40bc8019014e02ac03d807d03f20474102434d842a00043e041b1869a04740d8434d814e02ac03d41b18362029c055804904090916253811109a9081605380a901120e7c04541b18a7e08140d84065814e02a40af815b048900960128064824f029c055812684c7153c25682630a65081605380ab040a01f20d8c55904a615420cdc19b0f8102860d880a0868f09742614127824e01ea182c2570ae10b3e002879b060d0b2e12180a70152091c0458089028e088a15dc7b905ee0014240421b80120b3a02fc00500bd036e06d8486839b058c0af816702b6144c23684bf039a0d320c7c18f08f206442a04077801601da107c1e1014e02a40af815b0106083c14c8244841f090c05380a9048e088c165808883c3092c12180a7049e091c14d829d0446008a09dc7b106ca0782036c13b041e086a035c06b00d901fe101812700fd082610486f70dfa07bc318420984120d1c31b420983e207b438d42078412081c109818680530c1406382bb00510dbe040806483870ad40338109011e04dc04641c18da6095436b41ad827a1eaa0c2c257030906a60e1823c830b09740d48013030a1b020d4c121002606a40c2865a835304440f68107056a053a0c2c1c1035a06a410a81af030a00040a841858f820d140fc818d03090da636e82530dad0d4e38a834f84ae1e4219ec70704a61c3219dc2570ea90cde12b87968653095c3c4431b84ae180a173c2590b61012e1b7804a81f704dc07d8798859f1e6c19a42b380260b9a0a7c37306b6053a13dc2cf01d209ea09fc31b027d093610c824d06e10abe12a872681eb071407a422985660abc114810a81a7049406942c783d6039a0eac1d5032d08a611482c6864f00b43dc432584a61c720b4c16904750c8e12b86ca85730ae435440f583da06a40d681af042a03d401b4079800e020403c431585b61b5216ac01305a9039e18a80e6864307ac136431f84320c0e09c87c106ce0c0a0f4c1eb03d10c76017813d06d10c6601781a4862f00142d9430183da0c0418ac219037a0cea04ac11701290c360f6814e83a3074411d409980560262164c2c90c710c2e017802d0bd50c26354828b0d4d0c060f680e685ff096c3c942f1840a0a02176c1ed021a0dec1ad42eb865a0ba204cc00f01310ba60f6826c85cf048418842e584ae1b0a16dc2570ea50b6612b865a85af095c32742d582420da2169c2570d710b4612b86c68593) (ReplayFast.packedGroup 6 0xbc147872302ce16aa01ac1c701f2013c01880e280530a6401a8257005201740208752806b00d412e82570052012c00482990ba5012e04f802f04ae021c014805d05321e04330811100960bc43c9409f805e0a6412b808700521a440d38660810f095c014829b0eca0a540c2402980ba010412b8035010e00a43a1802f00f6170c3298009019d00a60438035013e02bc081828d0051027e2db809f0c8d00d602e803504ae0974095877f00330bbc140801904f102a608881ed03c9021e02e804104ae02a414d808700261ce43ae802f0362000c1a882f50f5e07a4146876681530a6c04380350eb61d8c2dc81fd0c95021e12e805d0152011406180b900ba03e404340c380ba02a402282768173095c34340b584ae0692054c0b5017202a405ac0b500ba00d40d5829704fe09d4017827705e21a1c176858881730a5c0ca40b585360b5a02dc05b0afd006e017801a815f00bc0a2409f8012027a02dc1110286016a036c099013d0176036805d04b60a4c305405d80da02bc02e8009053215ba02ec05d006a06b403681b90252016e017805a815f00d40d6806d015e06e204cc0bf0172074202ec06d0132049c05a831b00ba0ada05ac1ad015f02bc0048304815f095c2ee809f83da044402d818906560d0c0b44099813e01b601a806d0132096c12b82930f2101b601a81ad00da02bc05a802d025a06d401f857c816b01b405340af8e7e0594074865105c2048c149877480db00d40d6806d005a003c09f81110122095c0da85808123095c323406d80da024412b805d0f190246048864480db0af412b85470a9601b432e4091857a145428c806d05321d3a036c11103da01b41958343047602d406280c3012101b61ac87b102ee05d40ee806d03bd02460838109023e0242036c22f044a08340e5806c813306b407b802b001e04b404c80dd065e04fc0578105018106d60b280e9043506c612e8760835b0a4c0d5c29b032d069e08882b2834b096c34a41a384ae16f20d0c25b0675065e12b818584b61da2098c2570ba902a612d80a88257096c1a7409f806a06e2046c0c70119020e12b818480b7044409f403584ba0004151809f006900e612e82a6806b0a6401a80390002078a01cc035054a00e4000825d02561e0a01cc039000209743a4403584ba065c12e809f006a0a940008257029a04c40418786806b00e401a81ab035e000402d41318ada04ac2e5405b8e7a16d439980c70262190a01cc1ab00b600e40b2419f83da04443e44073851a01ca0cbc0010545065612b875c81f71ee41a1811301f61ea20c7c25b0c09061612d87948307096c194403f86560d0c01f414b81f2038a048c14b012105ee10c802d0f7905be008816d84321ef20b5c005005a0c0a0b3c0050239058e128815f865a0ad401f415b801206c20aac1ed049905460888106829300b4007813e828b04fc0a1c0b9017e076a09fc79d016e0c42041c0eb01ee020c3da833481c304dc07480e0825b003c193412b81d60262078c33102190326063812103b50206017808105f61f0201dc03b0de9015602a82f4811b16a42e980c90b2d01ee046807b01e2033437c412984ae1772093c2570c11046e08d82570649046e17f87168233094c2d540f1818e01ea06bc2570ba502a612b8776811f031c0594053843204f4114813d04320b7c158833880771c0410c86f6806b05140d582210069009e19682b50272035c05a4021800e06bc3cc80a9004203a40b7808f004e014c01d40ed85d608ea06dc1ed029d036612b86cc81a30b44350400d801a004c068400d801a17940048568801b003c00680050b0d034600680070ad5033e3cd823a819704ec1a140ad8222098411d40ab84260752051c0a306260caa054c33f036a0dba053c2570e85028e06680b2804f001c013408b83de022a040c02f0f79009e040802681431b0412e86a2813f071411e40958e1a095439240938d06094c33e4091827e0d02046c07b0b8603242d1405f82720d741b3805f02f501ae035827b0117034424d4089836608ca041c02b01b101fe03f86230d1607b4349407f80fe18840f8868880ff07bc0f5861e80fb09743b6407b8b261af4065869a80e71acc35b81eb0d5d01be314866302261932035c1ef022e0be2034c1ef0129009e050802680cb04e41904063843206b202fc18303b2069202ec21f02ca051c019c0330119016e11082708097048c188404986921bfa01ec2570ed100a60148111022e1d9a014c6670226193a011c0230b22166c08a85768047008c2df81170af5008e08981110b0500660e781d305b900060008150802b08640d140018032005405380a9011600040d38015004606bc125824f012600a40cb8345030e063a010c081067e06d403140198406006414f8015035e020c10a803d027206841314019802a020c0118001035e008400c84750582152200cc0830002085400a81af0346020c00c80a70152022409b800106ce0bf43db8021015a029c1ba82f308da012c014401984ca0b2c0b1815f0232008400c80a702b602ac147829500f612d4271852d025a044403540438432027a01ec0210026001c235402980520082011c05b002a06bc0108023091600f42998093037a11c400380830002012201ec0830046122c00a80ad014e0172011c0230a6a00f4010800d002a06bc299802d0f49)))) (q (q (ReplayFast.packedGroup 6 0x7411882930c7d02be16286fd0b5e04d407b823f0e1600f438d80af0db600bc3918193025e04ac31d412f800a001c02782f10d0102be099815b0dda04d407b86a7015e04bc149872e815f1cb400e80ae825f04d407b812f009e08640b0870b02d616ba0b0c13501ee04bc03b804e825f00d4097415b82b61c2c14d872f007a1c6c0a0813501ee0ea437e872902aa18ea0adc259052e1cb2099c1330e3504d6000812e826700f4097c23f0e1503de07b86f50d3e1c4c097871304a60a5c38a412f8dca169c054863481ef03dc388412b83da0582013c02705d1043e01a804e81ef1c4c01e82550e05019e38881b30e31013e2f780f70be604bc2f881330bea028c2ed81ed009e07cc033404f8bfe013c0dd8291025617b2033c38f065604cc2fa85db03da028c15e8135051a06ec190811709360a1c1c0810f00cd04d609985f503da05c4185829b007e17b2027c1330bea086404485f9014604cc2fa85db043208cc0d7804e817702ec0384133807a04d2080c0290145037e37980350bdd031638282330e1501ce08981568037006c03980a180520282039c02902b1006e15e81330052040c0cc858f00120314051803d051a0bbc14086b7031a07e435780730642037c080819d0271004e004859d01ba00d400982570206006c3ab4013801200042e880130b820bc400e4159806a028a0abc0590302052a0a4c6c100521e2a099c6b100521d32098c6770cda04cc342866d026219d2099c677007a19ec0008679024e00741458680826300f433d8587051a1a040f5811303ca19f2095c28b0039049e33b8675058e00bc0168671006a179206cc7050187095438b40bf8e160a3438740af84b21c2a049c0050265020618b85fe80e3049c12b808100021d8c093807104ae020404980af001200a4017830304321daa057c03d0ec9024e0d18081803601c409380810126049a040c00104ae096c014829703921e44057800f01b1006e0938001017e049c03880c304ae006c1508009005219a4040865c8037096c177818d001200f414b878f00361992061c071017e049c12b8093001200a43b980810ef1024e14b8092817f0a5c061407185a6049c000813104ae028c1778281031a07e40958071005e02fc313407181460bbc0c685990c5607b41bd8070826304c412b812b0b32002414d86bb063e1afa098c02f0d7504ae01e86c6806f07b413e8036824f042c0704125805e00ac3074115822a07c40bb823306b6085414381c2824700b430040e58282039208fc25b04ba1dba08ec00f0012159a08cc25d05b1004e00480130b15042e14b805c81db086413440dd801e00242ba40bd81da1cca05dc02f027a02f409e802f063a02ec06e410784ae00043b9407d84ae01f2082c0010ee103ee12d80010ee903de000814c81e7097415540f184ae00043a840ed80021cd2071c12b00020172070c257036103460008762818b00f406240a3836e027e05180d1042e027c34e80010d3e030434d858d005a033435140d980560c7a04fc21705460364149809e81b3038401680d881c3000417240d9801e0c7c06c40a184ae0282051c03d014501de0df802d02dd017e005819100be01dc0bf819a819f00b407d40cd800a03c2041c1b30105031639b80210e9d020610c808080c303ac030849a818318940f6869a817f07b414140b982820ea2051c21704d5023601a81c8803b0074010825b011a01b42c28009014608640b58303005e192401a85e0814700a4057408d803a096c01480210b8a1df40048219060605ac017860b006a1d12026c1c70099020e0168382803b007401a81c9005a02e40028049004204e417482c8803b02e40108049003a00bc36b80a90c59007605c804900420b2408881ed01da0ba4143801d0271007e0f6801e804300f401082d1004202fa037c32f018203cc0624021807a028c01080350c2e00b40378083001202343ce81110cc1028e12b806e810700f406b406f804200f438b80350bea00b401e85a90146044431b405b810603fa010c03d01a2033c02d802f020600f4010815b04b60444037828b0cc9008601e802f0dee18dc08880210cf6033400285f5007a0bc408d40cd807a00bc3ce80cd0e2d016e01e805b0b51033e01e83148043001c01040838106025a04ec1ed03e5013601e82850316013404e8206817f00f435040bd817e02f416640b584ae00a43634093807a046a025c09f057100f601e82010502012a01ec04b03fe0a74025803501260b0c01e809304b60b0a049c093016a024c14c80e10002038a049c299051e03840008093019e1cb43988715027a00bc2d88007023a1aa2067c12504a6033a071c0af027a038a067c7270e26033c2d540e385aa00bc09540e183420da2067c0070639008601082e28097000402580cf01c101860ab806081c30a541a940cf8096094c12d8712818b0cac1a180b101c2042a061c25b026102e608c85b0815f096c19b4083837a06341af404b853a0a3c14a8083032e012a041c04b0392020c04fc25b0645020e04181130291012e14e804a810f06f40c6826702e5012e14c82950096027c377828f0bfa00b4354872d0226021a04fc2530095021e05185b080d7045c0ac405d84ba060a027c1ef00d5012e14e804b051e1ba436b86a30bee1c8c01680fb000a16aa025c29d0dd21a8c2fb8727027a) (q (ReplayFast.packedGroup 6 0x40c0178301003101460aa8082809f007c04180310c6e012c01380050c5a007c029802f0c7a0b1c035404b803e012c023c001003f00c4002802b0c661c1436986f303da011c0048709003e03dc0a7832d04621a72023c02b004e1a74018802b000a1b4c09e86330e0a1bcc0f6811100ae03ac3d580630e12085407e80f68083032c023402b84ba05e4020804f04aa097431c802b0469013e0188068805709740be802f005603dc07a804e809b00c437b874100e2008405a40458efa0a5c3af4043808a0402020c005038100fe053862c807b02443164031807a0a5400dc05d0101005e03886e0802301c434c400b817e1cca002c00b007e001402880f70022013c01681bf00360b9c0b6802700be002400b401b807e001402880f70022013c0df802d001605b414980268023010c01f801b053e014407b80310d32010402c8027002204dc10c866d01a60c22018c043007e001402880f70022010402c814b004e04dc074822b006201d430e403183f60e4c1b982b5008e0922008c0f9029600c404d400b800a0044027800b008616342bc85a10222055a021c291003500fe00280870185006e043801b0186001200dc03f0036014407b80a30d36052c02080950086009a01fc2490009006e00d803f0082013a01fc01b053602bc002805101ee096414980a10ddd005e02680168037014407b8027000a01dc02780af04aa01cc02c81410dd1001600d800502b100ce2d082110dd100160328067004e05940a38005042a00ca002c05101ee006c0028035009e00b401f406780a203dc00d8005006a013c0168219007f05ac09d85a1007e15e2032c0b900a203dc06a801b00ca0a6c01380670366001410c85ad02d6043a033c05101ee001410c82330265001600d805101ee006406a805100ca021c07b814100ce0164027802d05c600142d44067810e014405c8066803f06cc00f401b810e1c14028801b01ed02960048219004d025602880f7036603bc352405180a2021c00080d8810f00f414a808080a3014414b80010101014602880010dc608ac028c051010e040c00080a5012a18ca052c25502c618e204ac1ed029e00040af86e281030d2c04a40278e0204bc0548027014a0202054c03d0e3e02a4052804f000203dc016827300061caa052c03d014a1c7a054c03d0e3e07b431f408181520202062c0f101e502d601e8104815703ec08f40a982020372050c011019d009e38080a9009e16cc01e871f0c7e07b401380a10056033439340278152013c378803d0e3e044405580270dbd02ae00080f7064e00fa054c03d0e3e1c04052c2a10c7d02860ac86de81130004032c0f70da200f437b81790b46056403286e1053600ec0b580de80d30974061405180a2028a026c6fb0d3606640eb829b0e0200ec31880690265005e34d86fb0dc2005c02686f2802f1a6c370801700b2052c09b80e900ae04443184017809e096437f8017037e00b40b682930e01020e00080f680931bfc02480f704b2020a043c23501070004379404d825601340328083009e00d4150862c80cb00740cc803d02f21b4406f816b052600ea026c01d0b3e168c01a81b3009e00b4043800d05c5006601e80210dcd001e026802f0032001c37480030e41006601e829705e2025c37586e7009e06f4002816d00121bc2003c17900ca001c33f8673052202bc0048018800f00bc003813906b6022414b86e08127000c37d408983260f04035c28b015d019601e82970dcd013614b80eb005e1ba402682cf05e2013a026c6730b42082c37440498dfe0294380401b8092006c38540498de618cc0f680890e1e12641b5869d00d61c1a00dc28b067900660938684800700f4148820900360d4400080f7003200bc057829b0006012200dc00101ee006414b82910536006c027828105de02ac02640498dee18dc2d481090d41000e1b5800101ee000c24c863e80070dac00080f701da000c38082a10101006e01e801b0dee16a408687168037000407b801b0b661c040868726803708640ef8219015e05e41b683730f6e097c18c8127037a025c0c3818d02ea012200cc0b9053600f436f86d50b3e18b410c8291015e03b40f7836b06a20064027830b0125006605c803d0daa18b405781ef05de06340ba86d0801302840bc803d018a06a400c8029016a02a408a86c30d7a166400d8009005e0a3403286c8822b095c00c40a9803200a414d807102ba1ab200cc0a1053603140bc80a90dd2094c00c86ee818b028401e817905360404054804f0dce1b84374828d000202bc2d080f703d600b406640a1818a0284044c29b01121b8a062c0a10526045a054c089054a012e07b8293003a012a044c69d01120a6438240898de618cc2d280a90e0d007e0eb801f015e031410c870f022a0a6c371401f8112007c371408980860a6c387401f853e1a740cf804301d21c3c0b2801f0da5016e02d861d0af2001c0d9808305c6013c01780350c59016e31281b3011218bc00e805b010e043c3164089807a18dc098808902670a440574131807a18dc10c829b0c7d021e04b808701fd04be157870e822f095412c87248213045c0f28716817f01c4371401f805e044405f81090686169400f86f2817f04f405f412b81d600bc0958219027a04ec11b412b803a05e4017812b05260cac2d9831305ee013c17881308257) (ReplayFast.packedGroup 5 0x5c01d82190526012200bc0310072008431886f7002e03ac0458132802f00e40108019002d001e00385a08073001436880218062001401086d5003a03dc006862d0d9e0554019c29b004d008e00c86ce804300ac00580330056002c011802700a20082011c29b004500ce02d80828047006400d80eb000203dc0d98032804300c401080190dcd00860188291053602bc01380610c6d0076000801b8056002e005801d0da6003400d80be80170074006810b0015007e006807080370a5c00d401d800a01740068005052e0382009c0050dad0036015801904ae003432d80190056003412b8149002604440068019003e00740ab80f2803b00840118013003a00ac0068019027a02b406380410b91007e01080230026044400f801d0056003400c8039008204943a3404181b601f2010c01300320cb401040398026008c0af835b06e60074006801904ae00ac3bf830d00f9008e0188019001a00e200ec0310032004c014802b001a007432c87850222007c05d802d0e92055c3084021856a012c11d401f8026051400c401d803200ac00682570292006410c80bb00320034015801304ae03cc08c876d0132044402a8157005a0532009c02b001a0a8c00c400d8032095c009800d0c56028c02082a10041003600c80130082008403680190052095c33480310032004c020802102060134023801d0176024401a800d003e0a2c011807f02a6031c090832700dd013600c801300820084137804c803f04fc016801e809b006400980410052008412b8129005a039c334404780820074014802101fe063402382f1009a0474136817502720d5c01687af0932178a026c04d0226011c020801d012e06f4014802105e20474145866b02f6054a026c0470082007412b8143027e00b417885dc808f010400e80ff031a014c0104041809a0104000825b009e197c2e78111008d013e027800104ae03fc0c6865d009a0104029c11103da027404283430095013e026800104ae013c347811104ae03242e6404f84ae1972026c0410002096c2ca80a30c4e1b1414082f105d207e43378289024201e2025c0b702a1011e175808e8083000401882be802700640098106803f176406485668027006400f8257002602ec3a1865300f600d404c81110f3a00b43044013803a00a42e386570026031c088879d019200b434682f10c19009605180350d69007e12b86bc803300c4002801f0096009c00c804d011218c4000803b027a03dc01780410d350066018804b004e007c002804f00321b540f6859f008e03dc073849903120dac195830f06a205d434b8111004a02ca00cc01f0106012c013804f003e))) (q (ReplayFast.packedGroup 4 0x6006800f0002001c0ca8004801f000400380050206010c00d80350026096c14b8291008a02ac30586550ef60864007802d044d000600380170032000401880d7000900060028043004200ac12d800b0002008c14b85730bae00b41804023852e1612000c02b00160004002825b052e173a010c02b006a002a00cc017000e0034018802b001600d400080a30b7200842dd4017800e00ac0058159000a003412b8019002e00ac0108019005603440054021800a003412b800b0c9e0014014876b006a0c040168606803300ac0058297011a001404f80c7052e039407480b1065604b40714017806200140098257001a1d92009c2970062046a003c0070d2e00ac005800704ae0092003c013002e006400680070c81006601f80178006029c00981ed000600a4015800b001a005c39d80bd01ce0a840914017800e004e01882db0005001e00180c5007a0a5c00181ed04ba002c0148007005a096c1808758800f000c137818e8007001400180230032007407b80030036001c1614003803600040998013002e03dc017829b004e18c41638002802f03dc009802f0536009c00180170602024a009c003002e001436c86d1002618b401080370326167a010c0a501ed000e018802b0016005c0018718802f00c401080390dee00ac005800101ee) (q (ReplayFast.packedGroup 1 0x1a840178625018205f4073800a800f00040188005003a03dc34d86a50366003401780110d42028c015800b05de06340b983550f6e00540194005803e) (ReplayFast.packedGroup 0 0x6800300e20002001c003000200c4002869b003a03dc00380090d56)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13212 : (runProg 5 (evenMask 217) (s13212,get4 s13212 0) p13212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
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
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h57 h67 h70 h73 h77 h82 h83 h116 h119 h121
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u77 (R u70 (R u65 Z225 65) 70) 77)
  have u6 := (R u70 Z247 70)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u55 := (R u119 Z2787 119)
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have u2 := (R u66 Z35 66)
  have u68 := (R u70 (R u66 (R u65 Z62 65) 66) 70)
  have u74 := (R u70 (R u66 (R u65 Z66 65) 66) 70)
  have u98 := (R u70 (R u66 (R u65 Z68 65) 66) 70)
  have good : Claims4 f s13212 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z2230,Z5237,Z7107⟩,⟨Z567,(R u119 (R (R Z2835 u115 115) u117 117) 119),Z6106,(R Z7329 u83 83)⟩,⟨(R u96 Z1247 96),Z3335,(R (R Z6427 u83 83) u116 116),(R (R Z7596 u83 83) u98 98)⟩,⟨(R u51 Z1785 51),Z3816,(R (R (R Z6758 u68 68) u74 74) u116 116),(R Z7776 u116 116)⟩⟩,⟨⟨Z158,(R u77 Z2341 77),Z5480,(R Z7181 u74 74)⟩,⟨(R u48 (R u32 Z787 32) 48),Z2959,(R Z6186 u74 74),(R (R Z7494 u82 82) u83 83)⟩,⟨Z1374,Z3456,(R Z6496 u98 98),(R (R Z7618 u83 83) u116 116)⟩,⟨(R (R Z1894 u33 33) u53 53),Z3872,(R (R Z6807 u68 68) u83 83),(R (R Z1894 u33 33) u53 53)⟩⟩,⟨⟨Z304,(R u112 Z2475 112),Z5799,(R Z7227 u74 74)⟩,⟨(R Z957 u17 17),Z3109,(R Z6254 u98 98),(R (R Z7533 u82 82) u116 116)⟩,⟨(R u77 Z1509 77),Z3559,(R Z6578 u116 116),(R Z7645 u98 98)⟩,⟨(R u119 Z2015 119),Z4875,(R Z6838 u68 68),(R u119 Z2015 119)⟩⟩,⟨⟨Z478,(R u51 Z2634 51),(R Z5887 u74 74),(R (R Z7272 u74 74) u116 116)⟩,⟨(R (R Z1090 u81 81) u117 117),(R u48 (R u32 Z3280 32) 48),(R Z6382 u82 82),(R (R Z7578 u83 83) u98 98)⟩,⟨(R u96 Z1651 96),Z3665,(R Z6672 u116 116),(R Z7699 u116 116)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5013,(R Z7051 u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2239,Z5250,(R (R Z7131 u98 98) u116 116)⟩,⟨(R u77 (R (R Z665 u69 69) u73 73) 77),(R Z2892 u116 116),Z6126,(R Z7355 u98 98)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z3359,(R Z6442 u83 83),(R Z7600 u83 83)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z3830,(R Z6768 u68 68),(R Z7785 u116 116)⟩⟩,⟨⟨(R Z165 u2 2),(R u48 Z2363 48),Z5634,(R (R Z7208 u74 74) u82 82)⟩,⟨(R u112 (R u96 Z819 96) 112),(R Z2998 u114 114),(R (R Z6196 u74 74) u98 98),(R (R Z7499 u82 82) u83 83)⟩,⟨(R Z1407 u83 83),Z3493,(R Z6510 u116 116),(R Z7624 u83 83)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z3881,(R (R Z6811 u68 68) u83 83),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩⟩,⟨⟨Z315,(R u112 Z2482 112),Z5809,(R Z7236 u74 74)⟩,⟨Z993,Z3141,(R Z6272 u116 116),(R (R Z7554 u82 82) u116 116)⟩,⟨Z1514,Z3613,(R Z6606 u116 116),Z7653⟩,⟨(R u48 Z2038 48),Z4928,(R Z6848 u68 68),(R u48 Z2038 48)⟩⟩,⟨⟨Z517,Z2647,(R (R Z5974 u68 68) u82 82),(R (R Z7282 u74 74) u116 116)⟩,⟨Z1095,(R u112 (R u96 Z3306 96) 112),(R Z6404 u83 83),(R (R Z7582 u83 83) u116 116)⟩,⟨(R u96 Z1656 96),Z3675,(R Z6732 u68 68),(R Z7721 u116 116)⟩,⟨Z2138,Z5028,(R (R Z7089 u82 82) u116 116),Z2138⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u48 Z2261 48),Z5380,Z7138⟩,⟨(R (R Z692 u6 6) u13 13),(R u121 (R u113 Z2928 113) 121),Z6138,(R Z7377 u116 116)⟩,⟨Z1315,Z3417,(R Z6454 u98 98),(R Z7605 u83 83)⟩,⟨Z1822,Z3852,(R (R Z6795 u68 68) u82 82),(R Z7806 u116 116)⟩⟩,⟨⟨(R u70 (R u66 Z285 66) 70),(R u48 Z2411 48),Z5760,(R (R (R Z7217 u74 74) u83 83) u98 98)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u51 Z3017 51),(R Z6208 u74 74),(R Z7503 u82 82)⟩,⟨(R u32 Z1426 32),Z3517,(R Z6534 u98 98),(R Z7632 u83 83)⟩,⟨Z1927,Z4761,(R (R Z6816 u68 68) u83 83),Z1927⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u112 Z2487 112),Z5814,(R (R Z7249 u74 74) u98 98)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z3163,(R Z6354 u82 82),(R (R Z7568 u83 83) u98 98)⟩,⟨(R u32 Z1534 32),Z3632,(R Z6630 u116 116),(R Z7661 u116 116)⟩,⟨(R u112 Z2067 112),Z4969,(R Z6862 u68 68),(R u112 Z2067 112)⟩⟩,⟨⟨Z522,Z2749,(R (R Z5990 u68 68) u98 98),(R Z7320 u83 83)⟩,⟨(R Z1143 u82 82),Z3319,(R (R Z6412 u83 83) u98 98),(R Z7587 u83 83)⟩,⟨(R (R Z1733 u33 33) u50 50),Z3704,(R (R Z6742 u68 68) u116 116),(R Z7741 u98 98)⟩,⟨Z2156,Z5078,(R Z7098 u83 83),Z2156⟩⟩⟩,⟨⟨⟨Z146,Z2312,Z5409,(R Z7160 u116 116)⟩,⟨(R Z748 u13 13),(R u121 (R u113 Z2936 113) 121),(R (R Z6178 u74 74) u82 82),(R (R Z7490 u82 82) u83 83)⟩,⟨(R (R Z1354 u74 74) u82 82),Z3451,Z6463,(R Z7613 u83 83)⟩,⟨Z1871,Z3861,(R (R (R Z6800 u68 68) u82 82) u116 116),Z1871⟩⟩,⟨⟨(R u70 Z293 70),(R u48 Z2462 48),Z5785,(R (R (R Z7221 u74 74) u83 83) u116 116)⟩,⟨(R u51 Z946 51),Z3077,(R Z6230 u74 74),(R (R Z7516 u82 82) u116 116)⟩,⟨Z1471,Z3525,(R (R Z6548 u98 98) u116 116),(R Z7637 u116 116)⟩,⟨(R u70 Z1960 70),Z4831,(R Z6831 u68 68),(R u70 Z1960 70)⟩⟩,⟨⟨(R Z377 u6 6),(R u51 (R u49 Z2589 49) 51),Z5863,(R Z7258 u74 74)⟩,⟨(R (R Z1065 u17 17) u53 53),Z3207,(R Z6370 u82 82),(R Z7573 u83 83)⟩,⟨(R u32 Z1642 32),Z3639,Z6646,Z7687⟩,⟨Z2084,Z4985,(R Z7037 u74 74),Z2084⟩⟩,⟨⟨(R Z536 u9 9),(R (R Z2782 u114 114) u117 117),(R (R Z6006 u68 68) u116 116),(R Z7324 u83 83)⟩,⟨(R u119 Z1190 119),Z3326,(R Z6420 u83 83),(R (R (R Z7591 u83 83) u98 98) u116 116)⟩,⟨Z1765,Z3756,(R (R (R Z6751 u68 68) u74 74) u83 83),(R (R Z7758 u98 98) u116 116)⟩,⟨Z2189,Z5154,(R Z7102 u83 83),Z2189⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z2231,Z5240,(R Z7112 u116 116)⟩,⟨Z569,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z6114 u82 82),(R Z7330 u83 83)⟩,⟨Z1254,Z3339,(R (R Z6428 u83 83) u116 116),(R Z7597 u83 83)⟩,⟨(R Z1787 u33 33),Z3817,(R (R Z6761 u68 68) u74 74),Z7777⟩⟩,⟨⟨Z160,Z2342,Z5592,(R Z7185 u74 74)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2965,(R Z6188 u74 74),(R (R (R Z7495 u82 82) u83 83) u116 116)⟩,⟨Z1375,Z3460,Z6498,(R (R Z7620 u83 83) u116 116)⟩,⟨(R (R Z1896 u33 33) u53 53),Z3874,(R (R (R Z6808 u68 68) u83 83) u98 98),(R (R Z1896 u33 33) u53 53)⟩⟩,⟨⟨Z305,(R u112 Z2476 112),Z5800,(R Z7229 u74 74)⟩,⟨Z990,Z3115,Z6258,(R (R Z7540 u82 82) u116 116)⟩,⟨Z1510,Z3560,(R Z6580 u116 116),(R (R Z7646 u98 98) u116 116)⟩,⟨Z2016,Z4911,(R (R (R Z6842 u68 68) u98 98) u116 116),Z2016⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R u51 Z2636 51),(R Z5958 u68 68),(R Z7275 u74 74)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R u48 (R u32 Z3283 32) 48),(R Z6390 u82 82),(R Z7579 u83 83)⟩,⟨(R u96 Z1653 96),Z3666,Z6684,(R Z7706 u116 116)⟩,⟨Z2110,Z5014,(R Z7052 u74 74),Z2110⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2241,Z5342,(R Z7135 u98 98)⟩,⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R u121 (R u113 Z2921 113) 121),(R Z6130 u98 98),(R Z7359 u98 98)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z3394,(R Z6444 u83 83),(R Z7602 u83 83)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z3842,(R Z6778 u68 68),(R Z7786 u116 116)⟩⟩,⟨⟨(R u1 Z206 1),(R u48 Z2364 48),Z5636,(R (R (R Z7209 u74 74) u82 82) u116 116)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2999,(R Z6198 u74 74),(R (R Z7500 u82 82) u83 83)⟩,⟨(R Z1408 u83 83),Z3495,Z6514,(R Z7626 u83 83)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z4741,(R (R (R Z6812 u68 68) u83 83) u116 116),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u112 Z2483 112),Z5811,(R Z7240 u74 74)⟩,⟨Z999,(R u121 Z3150 121),Z6274,(R (R Z7555 u82 82) u116 116)⟩,⟨(R u32 Z1521 32),Z3614,(R Z6607 u116 116),(R Z7654 u116 116)⟩,⟨(R u48 Z2041 48),Z4930,(R Z6851 u68 68),(R u48 Z2041 48)⟩⟩,⟨⟨Z518,Z2648,(R (R Z5978 u68 68) u83 83),(R Z7291 u74 74)⟩,⟨Z1102,(R u112 (R u96 Z3309 96) 112),(R Z6406 u83 83),(R Z7583 u83 83)⟩,⟨(R u96 Z1657 96),Z3697,(R (R Z6735 u68 68) u83 83),(R Z7722 u116 116)⟩,⟨Z2144,Z5053,(R Z7095 u83 83),Z2144⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u112 Z2273 112),Z5381,(R Z7139 u116 116)⟩,⟨(R (R Z693 u6 6) u13 13),(R u121 (R u113 Z2930 113) 121),(R Z6146 u116 116),Z7380⟩,⟨Z1316,Z3418,Z6458,(R (R Z7606 u83 83) u116 116)⟩,⟨Z1834,Z3854,(R (R (R Z6796 u68 68) u82 82) u98 98),(R Z7821 u116 116)⟩⟩,⟨⟨(R u70 (R u66 Z290 66) 70),(R u112 Z2428 112),Z5779,(R (R Z7218 u74 74) u83 83)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u51 Z3019 51),(R Z6214 u74 74),(R Z7505 u82 82)⟩,⟨(R u32 Z1430 32),Z3521,(R Z6538 u98 98),Z7634⟩,⟨Z1930,Z4772,(R (R Z6817 u68 68) u83 83),Z1930⟩⟩,⟨⟨Z353,(R u51 (R u49 Z2577 49) 51),Z5815,(R (R (R Z7251 u74 74) u98 98) u116 116)⟩,⟨(R (R (R Z1041 u68 68) u82 82) u116 116),Z3181,(R Z6358 u82 82),(R Z7569 u83 83)⟩,⟨(R u32 Z1535 32),Z3633,(R Z6632 u116 116),(R Z7667 u116 116)⟩,⟨(R u112 Z2073 112),Z4979,(R (R Z6863 u68 68) u116 116),(R u112 Z2073 112)⟩⟩,⟨⟨Z529,Z2754,(R Z5994 u68 68),(R Z7321 u83 83)⟩,⟨Z1148,Z3321,(R Z6414 u83 83),(R (R Z7588 u83 83) u98 98)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3706,(R Z6746 u68 68),(R (R Z7742 u98 98) u116 116)⟩,⟨Z2159,Z5117,(R Z7099 u83 83),Z2159⟩⟩⟩,⟨⟨⟨Z147,(R Z2319 u13 13),Z5414,(R Z7161 u116 116)⟩,⟨(R u77 Z761 77),(R u121 (R u113 Z2937 113) 121),(R (R Z6180 u74 74) u82 82),(R (R (R Z7491 u82 82) u83 83) u98 98)⟩,⟨(R (R Z1359 u74 74) u82 82),Z3452,Z6466,(R Z7615 u83 83)⟩,⟨Z1873,Z3866,(R (R Z6803 u68 68) u82 82),Z1873⟩⟩,⟨⟨(R u70 (R Z297 u69 69) 70),(R u48 Z2465 48),Z5786,(R (R Z7224 u74 74) u83 83)⟩,⟨(R u51 Z954 51),Z3078,(R Z6238 u82 82),(R (R Z7523 u82 82) u98 98)⟩,⟨Z1477,Z3531,(R Z6560 u98 98),Z7642⟩,⟨(R Z1971 u98 98),Z4841,(R Z6832 u68 68),(R Z1971 u98 98)⟩⟩,⟨⟨Z471,(R u51 (R u49 Z2590 49) 51),Z5869,(R (R Z7259 u74 74) u116 116)⟩,⟨(R (R Z1067 u17 17) u53 53),Z3211,(R Z6374 u82 82),(R Z7575 u83 83)⟩,⟨(R u96 Z1646 96),Z3641,(R Z6656 u116 116),(R Z7689 u98 98)⟩,⟨(R (R Z2105 u9 9) u33 33),Z4992,(R (R Z7040 u74 74) u83 83),(R (R Z2105 u9 9) u33 33)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z2785 u114 114) u117 117),(R (R Z6008 u68 68) u116 116),(R Z7325 u83 83)⟩,⟨(R Z1195 u83 83),Z3327,(R Z6422 u83 83),(R (R Z7592 u83 83) u98 98)⟩,⟨(R u51 Z1773 51),Z3759,(R (R Z6753 u68 68) u74 74),(R Z7766 u98 98)⟩,⟨Z2204,Z5164,(R Z7104 u83 83),Z2204⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z2235,Z5241,Z7116⟩,⟨(R (R Z617 u68 68) u74 74),Z2840,(R Z6118 u83 83),(R Z7331 u83 83)⟩,⟨Z1255,Z3351,(R Z6430 u83 83),(R Z7598 u83 83)⟩,⟨(R (R Z1812 u97 97) u115 115),Z3823,(R (R Z6762 u68 68) u74 74),Z7781⟩⟩,⟨⟨Z161,(R u48 Z2350 48),Z5618,(R (R (R Z7202 u74 74) u82 82) u83 83)⟩,⟨(R u48 (R u32 Z797 32) 48),(R (R Z2970 u50 50) u57 57),(R Z6190 u74 74),(R (R Z7496 u82 82) u83 83)⟩,⟨Z1376,Z3488,Z6502,(R (R Z7621 u83 83) u116 116)⟩,⟨(R (R Z1897 u33 33) u53 53),Z3875,(R (R Z6809 u68 68) u83 83),(R (R Z1897 u33 33) u53 53)⟩⟩,⟨⟨Z308,(R u112 Z2479 112),Z5807,(R Z7230 u74 74)⟩,⟨Z991,Z3121,Z6262,(R Z7544 u82 82)⟩,⟨(R u77 Z1511 77),Z3561,Z6594,(R Z7650 u98 98)⟩,⟨(R u119 Z2019 119),Z4924,(R (R Z6846 u68 68) u98 98),(R u119 Z2019 119)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z2645,(R (R Z5962 u68 68) u74 74),(R Z7276 u74 74)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R u48 (R u32 Z3284 32) 48),(R Z6392 u82 82),(R Z7580 u83 83)⟩,⟨(R u96 Z1654 96),Z3668,Z6688,(R Z7712 u116 116)⟩,⟨(R u121 Z2115 121),Z5015,(R Z7055 u83 83),(R u121 Z2115 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u48 Z2247 48),Z5375,(R Z7136 u98 98)⟩,⟨(R u77 (R (R Z669 u69 69) u73 73) 77),(R u121 (R u113 Z2924 113) 121),(R Z6132 u98 98),(R Z7361 u98 98)⟩,⟨Z1281,Z3395,(R Z6446 u83 83),(R Z7603 u83 83)⟩,⟨Z1818,Z3847,(R (R (R Z6793 u68 68) u82 82) u83 83),(R Z7797 u116 116)⟩⟩,⟨⟨(R u1 Z207 1),(R u112 Z2376 112),Z5720,(R (R Z7215 u74 74) u83 83)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u51 Z3004 51),(R Z6202 u74 74),(R Z7501 u82 82)⟩,⟨Z1409,Z3496,Z6522,(R Z7630 u83 83)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z4744,(R (R Z6813 u68 68) u83 83),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u112 Z2484 112),Z5812,(R Z7241 u74 74)⟩,⟨Z1005,(R Z3155 u117 117),Z6282,(R (R Z7556 u82 82) u116 116)⟩,⟨(R u32 Z1531 32),Z3617,(R Z6608 u116 116),Z7659⟩,⟨(R u48 Z2045 48),Z4942,(R (R Z6857 u68 68) u116 116),(R u48 Z2045 48)⟩⟩,⟨⟨Z519,Z2734,(R Z5982 u68 68),(R (R Z7307 u82 82) u83 83)⟩,⟨(R Z1119 u6 6),(R u112 (R u96 Z3310 96) 112),(R (R Z6409 u83 83) u98 98),(R Z7585 u83 83)⟩,⟨(R u96 Z1658 96),Z3701,(R Z6739 u68 68),(R (R Z7735 u98 98) u116 116)⟩,⟨Z2145,Z5056,(R Z7096 u83 83),Z2145⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2295,Z5388,(R Z7146 u116 116)⟩,⟨(R (R Z695 u6 6) u13 13),(R u121 (R u113 Z2933 113) 121),(R Z6148 u116 116),(R Z7386 u116 116)⟩,⟨Z1317,Z3420,Z6461,(R Z7610 u83 83)⟩,⟨(R (R Z1866 u68 68) u98 98),Z3859,(R (R Z6798 u68 68) u82 82),(R Z7840 u116 116)⟩⟩,⟨⟨(R u70 (R u66 Z291 66) 70),(R u48 Z2457 48),Z5780,(R (R Z7219 u74 74) u83 83)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z3022 u57 57),(R Z6222 u74 74),(R (R Z7506 u82 82) u116 116)⟩,⟨(R u32 Z1432 32),Z3522,(R Z6542 u98 98),Z7635⟩,⟨Z1932,Z4774,(R Z6820 u68 68),Z1932⟩⟩,⟨⟨Z360,(R u51 (R u49 Z2578 49) 51),Z5816,(R (R Z7255 u74 74) u98 98)⟩,⟨Z1042,Z3182,(R (R Z6362 u82 82) u98 98),(R Z7571 u83 83)⟩,⟨(R u32 Z1578 32),Z3635,Z6636,(R Z7676 u116 116)⟩,⟨(R u112 Z2074 112),Z4981,(R (R Z6872 u68 68) u116 116),(R u112 Z2074 112)⟩⟩,⟨⟨Z530,(R (R Z2756 u50 50) u53 53),(R Z5998 u68 68),(R (R Z7322 u83 83) u98 98)⟩,⟨Z1151,Z3323,(R Z6416 u83 83),(R (R Z7589 u83 83) u98 98)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3710,(R Z6747 u68 68),(R Z7746 u98 98)⟩,⟨(R (R Z2184 u74 74) u98 98),Z5128,(R Z7100 u83 83),(R (R Z2184 u74 74) u98 98)⟩⟩⟩,⟨⟨⟨Z149,(R u77 Z2339 77),Z5416,(R (R Z7175 u74 74) u83 83)⟩,⟨(R u77 Z765 77),(R u121 (R u113 Z2939 113) 121),(R (R Z6182 u74 74) u83 83),(R (R Z7492 u82 82) u83 83)⟩,⟨Z1360,Z3454,(R Z6472 u116 116),(R Z7616 u83 83)⟩,⟨Z1880,Z3868,(R (R Z6805 u68 68) u82 82),Z1880⟩⟩,⟨⟨Z302,(R u48 Z2471 48),Z5787,(R (R Z7225 u74 74) u83 83)⟩,⟨(R u51 Z955 51),Z3105,(R Z6242 u83 83),(R (R (R Z7525 u82 82) u98 98) u116 116)⟩,⟨Z1484,Z3553,Z6570,(R Z7643 u98 98)⟩,⟨Z1977,Z4861,(R (R Z6833 u68 68) u116 116),Z1977⟩⟩,⟨⟨Z472,(R u51 (R u49 Z2591 49) 51),Z5870,(R (R Z7266 u74 74) u116 116)⟩,⟨(R (R Z1068 u17 17) u53 53),(R u119 Z3248 119),(R (R Z6378 u82 82) u116 116),(R Z7576 u83 83)⟩,⟨(R u96 Z1647 96),Z3651,(R Z6666 u116 116),(R (R Z7691 u98 98) u116 116)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z4993,(R (R Z7047 u74 74) u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z2786 u114 114),(R Z6022 u68 68),(R (R Z7326 u83 83) u116 116)⟩,⟨(R u32 Z1215 32),Z3328,(R (R Z6425 u83 83) u116 116),(R (R Z7594 u83 83) u98 98)⟩,⟨(R u51 Z1775 51),Z3763,(R (R (R Z6754 u68 68) u74 74) u98 98),(R Z7768 u98 98)⟩,⟨Z2205,Z5198,(R Z7105 u83 83),Z2205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z2238,Z5249,(R Z7122 u116 116)⟩,⟨(R u77 Z660 77),(R Z2865 u55 55),Z6122,(R Z7347 u116 116)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z3352,(R Z6432 u83 83),(R (R Z7599 u83 83) u116 116)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z3829,(R (R Z6766 u68 68) u83 83),(R Z7782 u116 116)⟩⟩,⟨⟨(R Z163 u2 2),(R u48 Z2361 48),Z5624,(R (R Z7207 u74 74) u82 82)⟩,⟨(R u112 (R u96 Z813 96) 112),(R (R Z2971 u50 50) u57 57),(R (R Z6194 u74 74) u98 98),(R (R Z7498 u82 82) u83 83)⟩,⟨Z1402,Z3489,Z6506,(R (R Z7622 u83 83) u116 116)⟩,⟨Z1899,Z3878,(R (R Z6810 u68 68) u83 83),Z1899⟩⟩,⟨⟨Z309,(R u112 Z2480 112),Z5808,(R (R Z7232 u74 74) u116 116)⟩,⟨Z992,(R (R Z3131 u53 53) u57 57),(R Z6270 u116 116),(R (R Z7546 u82 82) u116 116)⟩,⟨(R u77 Z1512 77),Z3589,(R Z6605 u116 116),Z7652⟩,⟨(R u119 Z2022 119),Z4927,(R (R Z6847 u68 68) u98 98),(R u119 Z2022 119)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z2646,(R Z5966 u68 68),(R (R Z7280 u74 74) u116 116)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R u112 (R u96 Z3300 96) 112),(R Z6402 u83 83),(R Z7581 u83 83)⟩,⟨(R u96 Z1655 96),Z3670,(R (R Z6731 u68 68) u74 74),(R Z7720 u116 116)⟩,⟨(R u121 Z2121 121),Z5019,(R (R Z7082 u82 82) u83 83),(R u121 Z2121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u48 Z2254 48),Z5377,Z7137⟩,⟨Z671,(R u121 (R u113 Z2927 113) 121),Z6134,(R Z7371 u116 116)⟩,⟨Z1309,Z3412,(R Z6448 u83 83),(R Z7604 u83 83)⟩,⟨Z1821,Z3848,(R (R Z6794 u68 68) u82 82),Z7801⟩⟩,⟨⟨(R u1 Z213 1),(R u48 Z2402 48),Z5723,(R (R Z7216 u74 74) u83 83)⟩,⟨Z894,(R u51 Z3016 51),(R Z6206 u74 74),(R (R Z7502 u82 82) u98 98)⟩,⟨(R Z1411 u83 83),Z3505,Z6524,(R Z7631 u83 83)⟩,⟨Z1924,Z4758,(R (R Z6815 u68 68) u83 83),Z1924⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u112 Z2485 112),Z5813,(R (R Z7242 u74 74) u116 116)⟩,⟨(R (R (R Z1036 u68 68) u82 82) u83 83),Z3158,(R (R Z6350 u82 82) u83 83),(R Z7567 u83 83)⟩,⟨(R u32 Z1533 32),Z3619,Z6618,Z7660⟩,⟨(R u112 Z2061 112),Z4956,(R Z6861 u68 68),(R u112 Z2061 112)⟩⟩,⟨⟨Z520,Z2748,(R Z5986 u68 68),(R Z7312 u82 82)⟩,⟨(R u70 Z1131 70),Z3317,(R (R Z6410 u83 83) u98 98),(R Z7586 u83 83)⟩,⟨Z1723,Z3703,(R Z6741 u68 68),(R Z7739 u98 98)⟩,⟨Z2146,Z5063,(R (R Z7097 u83 83) u98 98),Z2146⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2306,Z5389,(R Z7152 u116 116)⟩,⟨(R u77 (R u70 Z706 70) 77),(R u121 (R u113 Z2934 113) 121),(R Z6170 u74 74),(R (R Z7489 u82 82) u83 83)⟩,⟨Z1327,Z3430,Z6462,(R (R Z7612 u83 83) u116 116)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u116 116),Z3860,(R (R Z6799 u68 68) u82 82),(R Z7842 u116 116)⟩⟩,⟨⟨(R u70 (R u66 Z292 66) 70),(R u48 Z2458 48),Z5784,(R (R Z7220 u74 74) u83 83)⟩,⟨(R u51 Z945 51),Z3035,(R Z6224 u74 74),(R Z7509 u82 82)⟩,⟨Z1466,Z3524,(R Z6544 u98 98),Z7636⟩,⟨(R Z1948 u6 6),Z4789,(R (R Z6823 u68 68) u116 116),(R Z1948 u6 6)⟩⟩,⟨⟨(R Z374 u6 6),(R u51 (R u49 Z2579 49) 51),Z5847,(R (R Z7256 u74 74) u98 98)⟩,⟨Z1050,Z3184,(R Z6366 u82 82),(R (R Z7572 u83 83) u116 116)⟩,⟨(R u32 Z1629 32),Z3637,Z6644,(R Z7677 u116 116)⟩,⟨Z2083,Z4984,(R Z6883 u68 68),Z2083⟩⟩,⟨⟨Z531,(R (R Z2757 u50 50) u53 53),(R Z6002 u68 68),(R Z7323 u83 83)⟩,⟨Z1160,Z3325,(R Z6418 u83 83),(R (R Z7590 u83 83) u98 98)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3735,(R (R (R Z6750 u68 68) u74 74) u82 82),(R (R Z7757 u98 98) u116 116)⟩,⟨(R (R Z2188 u74 74) u98 98),Z5151,(R (R Z7101 u83 83) u116 116),(R (R Z2188 u74 74) u98 98)⟩⟩⟩,⟨⟨⟨Z150,(R u77 Z2340 77),Z5417,(R (R Z7178 u74 74) u98 98)⟩,⟨Z777,Z2946,(R (R Z6184 u74 74) u83 83),(R (R Z7493 u82 82) u83 83)⟩,⟨Z1371,Z3455,(R Z6494 u98 98),(R Z7617 u83 83)⟩,⟨(R Z1893 u33 33),Z3869,(R (R Z6806 u68 68) u83 83),(R Z1893 u33 33)⟩⟩,⟨⟨Z303,(R u112 Z2473 112),Z5788,(R (R Z7226 u74 74) u83 83)⟩,⟨(R u51 Z956 51),Z3108,Z6246,(R (R Z7530 u82 82) u98 98)⟩,⟨(R Z1490 u13 13),Z3557,Z6574,(R Z7644 u98 98)⟩,⟨Z1990,Z4862,(R Z6836 u68 68),Z1990⟩⟩,⟨⟨Z475,(R u51 Z2633 51),Z5872,(R Z7270 u74 74)⟩,⟨Z1070,Z3264,(R (R Z6380 u82 82) u116 116),(R Z7577 u83 83)⟩,⟨(R u96 Z1650 96),Z3661,(R Z6668 u116 116),(R Z7696 u98 98)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5012,(R Z7050 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z6102 u74 74),(R Z7327 u83 83)⟩,⟨(R u32 Z1218 32),Z3333,(R (R Z6426 u83 83) u116 116),(R (R Z7595 u83 83) u98 98)⟩,⟨(R u51 Z1782 51),Z3764,(R (R Z6757 u68 68) u74 74),(R Z7770 u116 116)⟩,⟨Z2229,Z5235,(R Z7106 u83 83),Z2229⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13212 ok13212)
