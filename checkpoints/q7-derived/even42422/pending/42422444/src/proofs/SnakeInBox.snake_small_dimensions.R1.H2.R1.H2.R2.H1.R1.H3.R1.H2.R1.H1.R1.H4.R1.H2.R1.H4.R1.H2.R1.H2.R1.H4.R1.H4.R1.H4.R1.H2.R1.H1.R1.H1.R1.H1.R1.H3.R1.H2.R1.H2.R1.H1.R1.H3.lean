import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s44234 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 3309941) (lf 9076897047244492931098) (lf 1204359)) (node (lf 1466419) (lf 7379517376979811090472) (lf 1466419) (lf 1466419)) (node (lf 7583965263) (lf 137449759055994) (lf 7583965263) (lf 7583965263)) (node (lf 136905641074869) (lf 115459727884370) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252850316) (lf 9371864802941729341456) (lf 8560181054193896308774) (lf 7674638256168252850316)) (node (lf 8120639541) (lf 9371783754641110941742) (lf 8120639541) (lf 8120639541)) (node (lf 135254427492562) (lf 1157533965415399438) (lf 135254427492562) (lf 135254427492562)) (node (lf 13946297033705294348346) (lf 137448349712406) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1302559) (lf 7379409283991684235292) (lf 1062960570116702282) (lf 1302559)) (node (lf 12819325087) (lf 9150503894947532996662) (lf 12819325087) (lf 12819325087)) (node (lf 8523604055) (lf 141304022728826) (lf 8523604055) (lf 8523604055)) (node (lf 3449251) (lf 129751768219756) (lf 3449251) (lf 3449251))) (node (node (lf 97318121808009) (lf 8043564129339985739806) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512009) (lf 9371927884122838220872) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930605) (lf 1108000967859552338) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375425) (lf 111061680865302) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110512261243017) (lf 3244411) (lf 1062947379601047602) (lf 110512261243017)) (node (lf 837769598330101906) (lf 7896134297435675148328) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 16174948497) (lf 141300801273930) (lf 16174948497) (lf 16174948497)) (node (lf 140204444672243) (lf 1125991175435534374) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 696373) (lf 7895909108658213191704) (lf 9076743931454231822374) (lf 696373)) (node (lf 11584834534455804051482) (lf 9371900848231422787630) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711885013) (lf 141298384551958) (lf 16711885013) (lf 16711885013)) (node (lf 68727732084829) (lf 134151425589364) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 104464343359642) (lf 6862972507520915324956) (lf 104464343359642) (lf 104464343359642)) (node (lf 1564857) (lf 8855419040162426601526) (lf 1564857) (lf 1564857)) (node (lf 2105561) (lf 1157560355305472038) (lf 2105561) (lf 2105561)) (node (lf 3211543) (lf 1107963581577740302) (lf 3211543) (lf 3211543))) (node (node (lf 164930771091501) (lf 9371765731446508404766) (lf 164930771091501) (lf 164930771091501)) (node (lf 1486246157188956235) (lf 9298122896727891165262) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 69826572574827) (lf 141303753916526) (lf 69826572574827) (lf 69826572574827)) (node (lf 3539273) (lf 1125991174495322134) (lf 3539273) (lf 3539273)))) (node (node (node (lf 25840603766799) (lf 5756068777307456864272) (lf 111061681160266) (lf 25840603766799)) (node (lf 9002857885867424759972) (lf 9372026945722454507560) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1089990970954121427) (lf 17248124950) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9372063017957968232630) (lf 111059802112074) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 972878685320454280) (lf 7896017195049270280216) (lf 8560199075189475590194) (lf 972878685320454280)) (node (lf 16845856923) (lf 7896026217641687826484) (lf 16845856923) (lf 16845856923)) (node (lf 121510733373595) (lf 135250735710230) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513900345000124) (lf 1044932979480920114) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12081004709) (lf 9150422815860589019164) (lf 12081004709) (lf 12081004709)) (node (lf 14228750536) (lf 8043708259921224646714) (lf 14228750536) (lf 14228750536)) (node (lf 66528037642313) (lf 1157560356110778418) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473693) (lf 1107975677817045006) (lf 3473693) (lf 3473693))) (node (node (lf 26941189316623) (lf 9371864810638310735902) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 9150666041026793046100) (lf 114912724082829) (lf 114912724082829)) (node (lf 111225898279995991998988336) (lf 127552745177192) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3375457) (lf 909817295017689114) (lf 3375457) (lf 3375457)))) (node (node (node (lf 927828394321764486) (lf 8855148803294062952464) (lf 1126029660221554796) (lf 927828394321764486)) (node (lf 101717107957927) (lf 9372080991117006307372) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587159) (lf 129753177751660) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775456441) (lf 747675612864626702) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120407194820755) (lf 8043744270026546003992) (lf 9224317901636362715206) (lf 120407194820755)) (node (lf 12685058205) (lf 8855419039062914973748) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 91270472278054) (lf 8389369933) (lf 8389369933)) (node (lf 2105473) (lf 1062960572129968202) (lf 2105473) (lf 2105473))) (node (node (lf 1035927981531660455) (lf 9150666010240467468316) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 127008023109831) (lf 9372026955618059157562) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789159081) (lf 1126008769299300422) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391789) (lf 8707773007988211138574) (lf 3391789) (lf 3391789))) (node (node (lf 7583703087) (lf 9371927861033094037534) (lf 7583703087) (lf 7583703087)) (node (lf 61028197556295) (lf 9372026973210245202010) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315699) (lf 97865662087190) (lf 16846315699) (lf 16846315699)) (node (lf 3244397) (lf 8560090975604278968346) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 13355786375) (lf 3309943) (lf 909818395200405542) (lf 13355786375)) (node (lf 168229171789875) (lf 9150404808059149271080) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965257) (lf 141296774742030) (lf 7583965257) (lf 7583965257)) (node (lf 1117027414004367540) (lf 134151425556596) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 14161240211) (lf 9150512881256066826256) (lf 9076689888258703278118) (lf 14161240211)) (node (lf 12416639157) (lf 9150485876150976970798) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 1062938032275816462) (lf 8120901719) (lf 8120901719)) (node (lf 139105067229371) (lf 909811796520026138) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 34636696870927) (lf 7895918118056491204636) (lf 1126010965705211978) (lf 34636696870927)) (node (lf 17114325175) (lf 8855364996966898057270) (lf 17114325175) (lf 17114325175)) (node (lf 778329) (lf 1157533967026012198) (lf 778329) (lf 778329)) (node (lf 3383707) (lf 134149814780014) (lf 3383707) (lf 3383707))) (node (node (lf 128104447385737) (lf 6715425577628246376478) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638077641) (lf 9372062992111659581512) (lf 15638077641) (lf 15638077641)) (node (lf 13429788193594314407980) (lf 1157554862176436328) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3506497) (lf 11006754838) (lf 3506497) (lf 3506497)))) (node (node (node (lf 900812294652502150) (lf 3391869) (lf 1125997774384349234) (lf 900812294652502150)) (node (lf 1089973376620322962) (lf 9371873823335123632168) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 185823237144659) (lf 141303082975340) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204444672183) (lf 97865662578738) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47832447000599) (lf 9371648634557661675544) (lf 9076861025044543668262) (lf 47832447000599)) (node (lf 12685107379) (lf 9371909855430677545006) (lf 12685107379) (lf 12685107379)) (node (lf 9150562459341049888920) (lf 141300532297750) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 68727329366109) (lf 891803995080278054) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270367) (lf 9297969746852769595420) (lf 270367) (lf 270367)) (node (lf 1548473) (lf 9150666024534118629430) (lf 1548473) (lf 1548473)) (node (lf 1153042465383121056) (lf 1157533967831318578) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3375385) (lf 7305604285601620901902) (lf 3375385) (lf 3375385))) (node (node (lf 1351139265865973805) (lf 7822257243650597011486) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 119860593524939) (lf 9298140911126400680014) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129856700463) (lf 1157562559563251828) (lf 62129856700463) (lf 62129856700463)) (node (lf 3293515) (lf 1044946171204288534) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1216014782356914191) (lf 9371630615761105649680) (lf 1044950573277577298) (lf 1216014782356914191)) (node (lf 1098981675520925860) (lf 9371765739143089799212) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1089990970954113170) (lf 17248321676) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2039929) (lf 1044950571398529106) (lf 2039929) (lf 2039929))) (node (node (lf 50029859676187) (lf 8043600154838469885976) (lf 9076707909254282559538) (lf 50029859676187)) (node (lf 4094124061) (lf 9371765743541136310324) (lf 4094124061) (lf 4094124061)) (node (lf 138003407790235) (lf 90170759266330) (lf 138003407790235) (lf 138003407790235)) (node (lf 69827243729007) (lf 1107983374264221746) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 161631296618535) (lf 9371846795140289593372) (lf 161631296618535) (lf 161631296618535)) (node (lf 1630279) (lf 8043735281518988918842) (lf 1630279) (lf 1630279)) (node (lf 1621361844068098120) (lf 1157536168196784198) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3490079) (lf 7748380186566983991310) (lf 3490079) (lf 3490079))) (node (node (lf 11142112670088899641358) (lf 9150512888952648220702) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 130306960629963) (lf 8855419057754612645974) (lf 130306960629963) (lf 130306960629963)) (node (lf 1153054011597586608) (lf 135249326571638) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 3490145) (lf 90170289143834) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1187857) (lf 9150341744470226436112) (lf 1108019659758551156) (lf 1187857)) (node (lf 135802505322675) (lf 9297969756748374245422) (lf 135802505322675) (lf 135802505322675)) (node (lf 65426781003847) (lf 134151224262772) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854496202495295672) (lf 1125977981564436494) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 981871590655615122) (lf 9298140881439586730008) (lf 9076861042636729712710) (lf 981871590655615122)) (node (lf 16980091037) (lf 9298239976024551850036) (lf 16980091037) (lf 16980091037)) (node (lf 14832853197) (lf 108862658322502) (lf 14832853197) (lf 14832853197)) (node (lf 1056881) (lf 1126010966913269834) (lf 1056881) (lf 1056881))) (node (node (lf 1384489) (lf 9372080982320913285148) (lf 1384489) (lf 1384489)) (node (lf 1035945575865450695) (lf 9371864833728054919240) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1080992019110232232) (lf 1157552661139882058) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3162419) (lf 1062927584767868942) (lf 3162419) (lf 3162419))) (node (node (lf 7583703081) (lf 9372080983420424912926) (lf 7583703081) (lf 7583703081)) (node (lf 61028197523471) (lf 9298276037806919712880) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727597867093) (lf 135249057988630) (lf 68727597867093) (lf 68727597867093)) (node (lf 3285391) (lf 9224173762259030786074) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 891803995215036551) (lf 3424633) (lf 91270471860262) (lf 891803995215036551)) (node (lf 133602945179827) (lf 8855274917277769089064) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027448521) (lf 11007172744) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511255) (lf 891803994811842598) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3557007385) (lf 9150666003643397701648) (lf 8707773021182350671910) (lf 3557007385)) (node (lf 12416622761) (lf 7896134300734210031662) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 1157559254183215118) (lf 8120901705) (lf 8120901705)) (node (lf 138005018534075) (lf 91270472106022) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 52228882882575) (lf 9297870667660967264284) (lf 1108000964973805650) (lf 52228882882575)) (node (lf 516153) (lf 7896161326730020814902) (lf 516153) (lf 516153)) (node (lf 729121) (lf 1157552658723962918) (lf 729121) (lf 729121)) (node (lf 3326223) (lf 1126034056657453172) (lf 3326223) (lf 3326223))) (node (node (lf 8560118009301034107016) (lf 8043591150937750011934) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15638012041) (lf 9371927886321861476428) (lf 15638012041) (lf 15638012041)) (node (lf 139104396091565) (lf 1126027460996972648) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211591) (lf 801731996492808214) (lf 3211591) (lf 3211591)))) (node (node (node (lf 112711552868493) (lf 3506557) (lf 1062958374717325382) (lf 112711552868493)) (node (lf 101716973740197) (lf 9298122875837170237480) (lf 101716973740197) (lf 101716973740197)) (node (lf 133605092925651) (lf 141303619846260) (lf 133605092925651) (lf 133605092925651)) (node (lf 140204310421719) (lf 945864782526431302) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1252047979033067543) (lf 7600770210677578252312) (lf 9224480013630762303526) (lf 1252047979033067543)) (node (lf 138001394393243) (lf 9150666020136072118318) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626341195803) (lf 127554154201110) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792889672658288700) (lf 1062940780920668198) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319071) (lf 9150404801462079504412) (lf 1319071) (lf 1319071)) (node (lf 1515697) (lf 9372062982216054931510) (lf 1515697) (lf 1515697)) (node (lf 16577798375) (lf 1044932980890206258) (lf 16577798375) (lf 16577798375)) (node (lf 3490073) (lf 801730903155294222) (lf 3490073) (lf 3490073))) (node (node (lf 11611185293) (lf 9150422816960100646942) (lf 11611185293) (lf 11611185293)) (node (lf 1679437) (lf 9372026966613175435342) (lf 1679437) (lf 1679437)) (node (lf 13503584177088541573198) (lf 9396355094) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3490125) (lf 1126010965704917014) (lf 3490125) (lf 3490125)))) (node (node (node (lf 113809185431687) (lf 9371648630159615164432) (lf 1126015366570393682) (lf 113809185431687)) (node (lf 34638307680295) (lf 7896134299634698403884) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704738771155) (lf 141299190693938) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955258445950943288) (lf 1099005861554978920) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1270064574955225115) (lf 8043618169236979400728) (lf 9224317890641246437426) (lf 1270064574955225115)) (node (lf 4094009373) (lf 9298059832039456702516) (lf 4094009373) (lf 4094009373)) (node (lf 1126020867820175514) (lf 1157536165243994138) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 115457138711704186634616894) (lf 1044943974597197894) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 96218610196615) (lf 8043735265026314502172) (lf 96218610196615) (lf 96218610196615)) (node (lf 179226167279687) (lf 9298122885732774887482) (lf 179226167279687) (lf 179226167279687)) (node (lf 136905372803303) (lf 1157552660871446598) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260711) (lf 8560090969007209201678) (lf 3260711) (lf 3260711))) (node (node (lf 12819226791) (lf 9371900839435329765406) (lf 12819226791) (lf 12819226791)) (node (lf 14027432077) (lf 9150666042126304673878) (lf 14027432077) (lf 14027432077)) (node (lf 16577896691) (lf 747675612596191246) (lf 16577896691) (lf 16577896691)) (node (lf 3195235) (lf 6567788572444494970906) (lf 3195235) (lf 3195235)))) (node (node (node (lf 10035389090458612408334) (lf 8855220860888101011472) (lf 7453286337776762372134) (lf 10035389090458612408334)) (node (lf 9076653869361651925158) (lf 7822239238048180518958) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65427317907479) (lf 137449759146106) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827377979451) (lf 108861046964246) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1286173) (lf 9372026936926361485336) (lf 1126008766681956422) (lf 1286173)) (node (lf 4228309039) (lf 8043618185729653817398) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 141301338374226) (lf 16980353237) (lf 16980353237)) (node (lf 2105585) (lf 1098993767195508818) (lf 2105585) (lf 2105585))) (node (node (lf 97318121824421) (lf 8855193846986918133790) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035945575865442438) (lf 9298086864632337252424) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8255283307) (lf 1157559258209747018) (lf 8255283307) (lf 8255283307)) (node (lf 3309875) (lf 747682203089190934) (lf 3309875) (lf 3309875))) (node (node (lf 11879702673) (lf 7895990182247599030312) (lf 11879702673) (lf 11879702673)) (node (lf 114912858267791) (lf 10805674113) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675407239156768852) (lf 801725405194502170) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3408241) (lf 9076689881661633511450) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 92919001325703) (lf 3539321) (lf 891810593760657458) (lf 92919001325703)) (node (lf 102816619585683) (lf 7600959370658021179432) (lf 102816619585683) (lf 102816619585683)) (node (lf 16174948557) (lf 141299190661170) (lf 16174948557) (lf 16174948557)) (node (lf 1684415537923154006) (lf 1062940780652232742) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 5704687641) (lf 5829873772398985314328) (lf 9224281855247157641254) (lf 5704687641)) (node (lf 16711622825) (lf 9298086850338686091310) (lf 16711622825) (lf 16711622825)) (node (lf 14564384969) (lf 141297579147286) (lf 14564384969) (lf 14564384969)) (node (lf 1135045111048782010) (lf 115459727917138) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 86441664369572614550765582) (lf 6862963500321660567580) (lf 9224480052113669275756) (lf 86441664369572614550765582)) (node (lf 466993) (lf 8855401025763917086774) (lf 466993) (lf 466993)) (node (lf 1810641) (lf 141298385141798) (lf 1810641) (lf 1810641)) (node (lf 3457297) (lf 801718802353143822) (lf 3457297) (lf 3457297))) (node (node (lf 1425580) (lf 7896026205547059920926) (lf 1425580) (lf 1425580)) (node (lf 58829979623499) (lf 9372081008709192351820) (lf 58829979623499) (lf 58829979623499)) (node (lf 138554573168812) (lf 1157560360003092588) (lf 138554573168812) (lf 138554573168812)) (node (lf 3342663) (lf 1062940778772611094) (lf 3342663) (lf 3342663)))) (node (node (node (lf 112161729937549) (lf 3408255) (lf 1126008769500627014) (lf 112161729937549)) (node (lf 134702322573477) (lf 9298140890235679752232) (lf 134702322573477) (lf 134702322573477)) (node (lf 133604958691475) (lf 141304022499450) (lf 133604958691475) (lf 133604958691475)) (node (lf 140204310192311) (lf 1107994369112064070) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10330573028833030774806) (lf 9371657641756916432920) (lf 891810590136778802) (lf 10330573028833030774806)) (node (lf 138001528610971) (lf 9372062977818008420398) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072629275) (lf 10805428246) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067245789) (lf 1125991175703969830) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 99517413531813) (lf 7822257242551085383708) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105521) (lf 9150485882748046737466) (lf 2105521) (lf 2105521)) (node (lf 16577781927) (lf 97867340300338) (lf 16577781927) (lf 16577781927)) (node (lf 3293467) (lf 1044925283033743374) (lf 3293467) (lf 3293467))) (node (node (lf 130304007577765) (lf 8043681222930297585694) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124504285802504266) (lf 9371909876321398472788) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1974385) (lf 97865931227186) (lf 1974385) (lf 1974385)) (node (lf 3277139) (lf 137447141654550) (lf 3277139) (lf 3277139)))) (node (node (node (lf 113810124955783) (lf 6862900443329807499280) (lf 1108013062688784488) (lf 113810124955783)) (node (lf 65425170161703) (lf 9371909854331165917228) (lf 65425170161703) (lf 65425170161703)) (node (lf 16443449557) (lf 115459526590546) (lf 16443449557) (lf 16443449557)) (node (lf 136905775554793) (lf 137448081277038) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 102814874558611) (lf 8855392002071987912728) (lf 8707773038774536716358) (lf 102814874558611)) (node (lf 12685107373) (lf 8855392017465150701620) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 141297579835418) (lf 8389369947) (lf 8389369947)) (node (lf 140754603163894) (lf 1107994369380499526) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 100617059360903) (lf 8855419025868775440412) (lf 100617059360903) (lf 100617059360903)) (node (lf 113812943986823) (lf 9298140900131284402234) (lf 113812943986823) (lf 113812943986823)) (node (lf 136904835915945) (lf 141300532625478) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424553) (lf 8560181040999756775438) (lf 3424553) (lf 3424553))) (node (node (lf 855780697969049742) (lf 9371909846634584522782) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8707854109071898132620) (lf 9372062999808240975958) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846348531) (lf 1107963582786486286) (lf 16846348531) (lf 16846348531)) (node (lf 3342691) (lf 747682207921127450) (lf 3342691) (lf 3342691)))) (node (node (node (lf 114908697059465) (lf 7896044212248988041232) (lf 801732000519438374) (lf 114908697059465)) (node (lf 1107989974220161190) (lf 9297978763947629002798) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804250415303) (lf 90170759168014) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827243630683) (lf 129751768203286) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 10478164998020239958042) (lf 6346391615862070296604) (lf 8707809069770579001418) (lf 10478164998020239958042)) (node (lf 8523341871) (lf 8855337975369133785142) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 17248321646) (lf 16980353181) (lf 16980353181)) (node (lf 3285391) (lf 127552744964200) (lf 3285391) (lf 3285391))) (node (node (lf 128104984289447) (lf 9371720695450234617886) (lf 128104984289447) (lf 128104984289447)) (node (lf 1477237858288402505) (lf 9150548940839411433544) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 8255266891) (lf 1062964971585765458) (lf 8255266891) (lf 8255266891)) (node (lf 3359035) (lf 1107970178647539734) (lf 3359035) (lf 3359035))) (node (node (lf 16174686381) (lf 9297942731852075089960) (lf 16174686381) (lf 16174686381)) (node (lf 114363102478478) (lf 17247879201) (lf 114363102478478) (lf 114363102478478)) (node (lf 136905641320661) (lf 91270472073254) (lf 136905641320661) (lf 136905641320661)) (node (lf 3506545) (lf 9076843004048964386842) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 1196166) (lf 3211639) (lf 9224480007033692536858) (lf 1196166)) (node (lf 32439284441139) (lf 7600878305864728363048) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465169) (lf 10805674120) (lf 5436465169) (lf 5436465169)) (node (lf 139104664330421) (lf 127554355789928) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7674638256168252850312) (lf 7896134284241535614992) (lf 8707755006783841157158) (lf 7674638256168252850312)) (node (lf 3825541145) (lf 7600959373956556062766) (lf 3825541145) (lf 3825541145)) (node (lf 135254427492550) (lf 1157536164438687758) (lf 135254427492550) (lf 135254427492550)) (node (lf 13946306040904549089338) (lf 90170289389594) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 17044242358287) (lf 7526983236581629083676) (lf 9076861044835752968266) (lf 17044242358287)) (node (lf 17114325179) (lf 9371864823832450269238) (lf 17114325179) (lf 17114325179)) (node (lf 6375989279) (lf 801732003941990438) (lf 6375989279) (lf 6375989279)) (node (lf 3482023) (lf 1099008060846669932) (lf 3482023) (lf 3482023))) (node (node (lf 128104984289445) (lf 8855220868584682405918) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906183) (lf 9150666034429723279432) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129722466349) (lf 1157560358258262098) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408193) (lf 115459727441942) (lf 3408193) (lf 3408193)))) (node (node (node (lf 756688309946753158) (lf 3277179) (lf 97867541626930) (lf 756688309946753158)) (node (lf 1089973376620331187) (lf 8855364989270316662824) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1728595) (lf 115459526557778) (lf 1728595) (lf 1728595)) (node (lf 136905775538359) (lf 945853787410153522) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1243039680132513816) (lf 8043483061248158040088) (lf 9224317884044176670758) (lf 1243039680132513816)) (node (lf 11585104751533025091634) (lf 8043744282121173909550) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564368537) (lf 97867339808790) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084797) (lf 135250937217142) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 855771900802187406) (lf 8043564128240474112028) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1564849) (lf 9150566945342316298294) (lf 1564849) (lf 1564849)) (node (lf 1777825) (lf 1125991177113255974) (lf 1777825) (lf 1777825)) (node (lf 3277079) (lf 1125977980355657742) (lf 3277079) (lf 3277079))) (node (node (lf 164933992316973) (lf 7379535385880762466334) (lf 164933992316973) (lf 164933992316973)) (node (lf 1486246157188972619) (lf 9371909873022863589454) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 62129856929871) (lf 137449758998638) (lf 62129856929871) (lf 62129856929871)) (node (lf 3195211) (lf 1044943972181000214) (lf 3195211) (lf 3195211)))) (node (node (node (lf 43432789811215) (lf 5829855753602429288464) (lf 1098989370759610442) (lf 43432789811215)) (node (lf 1098981675520925874) (lf 9372062974519473537064) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 981902380739747986) (lf 88521021947930) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9150697582724241866934) (lf 1098989368880562250) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 972878685320454280) (lf 9297969744653746339864) (lf 8707773027779420438578) (lf 972878685320454280)) (node (lf 9224227824150620029082) (lf 8855256909476329340980) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855819) (lf 141303753916438) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513899808129212) (lf 1062947377990434866) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1368103) (lf 9297996768450533867548) (lf 1368103) (lf 1368103)) (node (lf 1671368) (lf 8855364999165921312826) (lf 1671368) (lf 1671368)) (node (lf 66528037642281) (lf 1125997774183022642) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490077) (lf 1125990076326559758) (lf 3490077) (lf 3490077))) (node (node (lf 34637770711055) (lf 7896134291938117009438) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832738507) (lf 9298239993616737894484) (lf 14832738507) (lf 14832738507)) (node (lf 111225898279995991730552880) (lf 129751768432748) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3408225) (lf 945846092036718618) (lf 3408225) (lf 3408225)))) (node (node (node (lf 927837190414786694) (lf 9150296708473952649232) (lf 134151425392750) (lf 927837190414786694)) (node (lf 135802102669491) (lf 7600869301964008489006) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106488855) (lf 141303083008108) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641238745) (lf 945833996469288974) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 120409073901723) (lf 9150548914451132366872) (lf 9076843028238220197958) (lf 120409073901723)) (node (lf 16980091061) (lf 9298140896832749518900) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 141298385584166) (lf 6241755165) (lf 6241755165)) (node (lf 1056895) (lf 111060070547530) (lf 1056895) (lf 1056895))) (node (node (lf 1035923583082487942) (lf 9298239962830412316700) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118211393151111) (lf 9298276008120105762874) (lf 118211393151111) (lf 118211393151111)) (node (lf 136904835670185) (lf 1157562556476244038) (lf 136904835670185) (lf 136904835670185)) (node (lf 3506477) (lf 9076707889463073259534) (lf 3506477) (lf 3506477))) (node (node (lf 3288702993) (lf 9150666011339979096094) (lf 3288702993) (lf 3288702993)) (node (lf 43435743043599) (lf 9298276025712291807322) (lf 43435743043599) (lf 43435743043599)) (node (lf 16309182643) (lf 108860778528790) (lf 16309182643) (lf 16309182643)) (node (lf 3309933) (lf 8707664928194223816730) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 11208351879) (lf 3342711) (lf 945847192219435046) (lf 11208351879)) (node (lf 168229171806259) (lf 9371765736944066543656) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436416017) (lf 10805641238) (lf 5436416017) (lf 5436416017)) (node (lf 1135041812513849524) (lf 135250937184374) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14161436819) (lf 9371873810140984098832) (lf 9224263840848648126502) (lf 14161436819)) (node (lf 12416639145) (lf 9298059828740921819182) (lf 12416639145) (lf 12416639145)) (node (lf 5973401625) (lf 1157554856136638478) (lf 5973401625) (lf 5973401625)) (node (lf 139105067032763) (lf 945840593539055642) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 52228882915343) (lf 8043492070646436053020) (lf 9224471026222716846154) (lf 52228882915343)) (node (lf 12819226783) (lf 9150512902146787754038) (lf 12819226783) (lf 12819226783)) (node (lf 761945) (lf 1157536166049300518) (lf 761945) (lf 761945)) (node (lf 3211535) (lf 135249326424174) (lf 3211535) (lf 3211535))) (node (node (lf 6789194545579406164104) (lf 6862999530218191224862) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399305) (lf 9372081006510169096264) (lf 14027399305) (lf 14027399305)) (node (lf 13429734148749316948012) (lf 141302814326888) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3522881) (lf 134151425392662) (lf 3522881) (lf 3522881)))) (node (node (node (lf 900812294652559497) (lf 3416479) (lf 909835987386449990) (lf 900812294652559497)) (node (lf 1482805) (lf 8043744278822639026216) (lf 1482805) (lf 1482805)) (node (lf 185823505580115) (lf 10805641326) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905775440087) (lf 1098976174741028914) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 47832447049751) (lf 6641539518842936737816) (lf 1098969576329035814) (lf 47832447049751)) (node (lf 138001394393267) (lf 8855419035764380090414) (lf 138001394393267) (lf 138001394393267)) (node (lf 1794139) (lf 141300800765974) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 909818393589792806) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270365) (lf 6863008536317934354460) (lf 270365) (lf 270365)) (node (lf 1548465) (lf 9298239977124063477814) (lf 1548465) (lf 1548465)) (node (lf 2900074) (lf 1157536166854606898) (lf 2900074) (lf 2900074)) (node (lf 3408153) (lf 7748326143371455447054) (lf 3408153) (lf 3408153))) (node (node (lf 11879686309) (lf 7896044219945569435678) (lf 11879686309) (lf 11879686309)) (node (lf 13826097355) (lf 9371927887421373104206) (lf 13826097355) (lf 13826097355)) (node (lf 69826438324303) (lf 1126035157578367094) (lf 69826438324303) (lf 69826438324303)) (node (lf 3342667) (lf 1062960569982205974) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1216014783430770703) (lf 5829873768000938803216) (lf 1062964971787092050) (lf 1216014783430770703)) (node (lf 1499191) (lf 8043618180232095678508) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 91270270779430) (lf 1744981) (lf 1744981)) (node (lf 66528440393833) (lf 115457848623186) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50031738724379) (lf 8855256894083166552088) (lf 9224281861844227407922) (lf 50031738724379)) (node (lf 8389107771) (lf 7822257255745224917044) (lf 8389107771) (lf 8389107771)) (node (lf 1126020867820241098) (lf 1157516374034399258) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 69827243728959) (lf 1125997772773736498) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 161631833489447) (lf 8043699236229295472668) (lf 161631833489447) (lf 161631833489447)) (node (lf 1468220762757857351) (lf 8043744288718243676218) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1621361844068098088) (lf 945864784204152902) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3162407) (lf 747675610851360782) (lf 3162407) (lf 3162407))) (node (node (lf 11142328850567662002190) (lf 9371873817837565493278) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 121509793849485) (lf 9150566962934502342742) (lf 121509793849485) (lf 121509793849485)) (node (lf 1153054011597390000) (lf 137448349827194) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3514795) (lf 1098968479367594010) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1225005489071464462) (lf 9371720687753653223440) (lf 1126034058268065908) (lf 1225005489071464462)) (node (lf 135801968418983) (lf 9371756733043346669614) (lf 135801968418983) (lf 135801968418983)) (node (lf 47834326425623) (lf 141303619879028) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 11007000598) (lf 2056315) (lf 2056315))) (node (node (lf 981886983952629915) (lf 9371927857734559154200) (lf 9224434995226674561094) (lf 981886983952629915)) (node (lf 4228341815) (lf 9372026952319524274228) (lf 4228341815) (lf 4228341815)) (node (lf 16980353243) (lf 141300533067846) (lf 16980353243) (lf 16980353243)) (node (lf 2105599) (lf 1044950571666964562) (lf 2105599) (lf 2105599))) (node (node (lf 57727649128487) (lf 6862945487022662680606) (lf 57727649128487) (lf 57727649128487)) (node (lf 963883583378350214) (lf 8043708267617806041160) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1117020816129196200) (lf 1157554860163170378) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3195187) (lf 9224434964440348983310) (lf 3195187) (lf 3195187))) (node (node (lf 7583703057) (lf 6641611585233067819048) (lf 7583703057) (lf 7583703057)) (node (lf 61029271330831) (lf 9372063014101892137072) (lf 61029271330831) (lf 61029271330831)) (node (lf 68727597867061) (lf 137448081276950) (lf 68727597867061) (lf 68727597867061)) (node (lf 3309935) (lf 7453376403172240179226) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 84122371432583) (lf 3449251) (lf 1098969579550310438) (lf 84122371432583)) (node (lf 102816485367955) (lf 9150422822457658785832) (lf 102816485367955) (lf 102816485367955)) (node (lf 16174948559) (lf 91270270746662) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511223) (lf 909818393321357350) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 5704491033) (lf 9372026932528314974224) (lf 909818391576526886) (lf 5704491033)) (node (lf 12416622745) (lf 8043708253324154880046) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 1157560353694859278) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663513306) (lf 97867541872690) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 52231030431767) (lf 9371657643955939688476) (lf 1126015363751723090) (lf 52231030431767)) (node (lf 516145) (lf 8855392018564662329398) (lf 516145) (lf 516145)) (node (lf 1056849) (lf 1062940782329954342) (lf 1056849) (lf 1056849)) (node (lf 3375377) (lf 1126035156169080950) (lf 3375377) (lf 3375377))) (node (node (lf 12550791341) (lf 6863008537417445982238) (lf 12550791341) (lf 12550791341)) (node (lf 8560262142083443769480) (lf 9150666036628746534988) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507057627309) (lf 1157562558757945448) (lf 132507057627309) (lf 132507057627309)) (node (lf 3227975) (lf 891803990382395414) (lf 3227975) (lf 3227975)))) (node (node (node (lf 112711552966797) (lf 3539325) (lf 108862657904710) (lf 112711552966797)) (node (lf 134702591025331) (lf 9371909852132142661672) (lf 134702591025331) (lf 134702591025331)) (node (lf 118211795902611) (lf 135250735857782) (lf 118211795902611) (lf 118211795902611)) (node (lf 135805995245751) (lf 1044943974328762438) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1252047979033116695) (lf 7895918115857467949080) (lf 7748524321546269409330) (lf 1252047979033116695)) (node (lf 12819325107) (lf 9298239972726016966702) (lf 12819325107) (lf 12819325107)) (node (lf 67626072694859) (lf 141302814277654) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672121417788) (lf 91268861247526) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319069) (lf 9371765730346996776988) (lf 1319069) (lf 1319069)) (node (lf 1515681) (lf 9372080996614564446262) (lf 1515681) (lf 1515681)) (node (lf 15638257863) (lf 1157552659529269298) (lf 15638257863) (lf 15638257863)) (node (lf 3195163) (lf 891802895702867982) (lf 3195163) (lf 3195163))) (node (node (lf 15906218149) (lf 9297996769550045495326) (lf 15906218149) (lf 15906218149)) (node (lf 59928820162635) (lf 9372062995410194464846) (lf 59928820162635) (lf 59928820162635)) (node (lf 13503584177088541573166) (lf 84671791693850) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3162451) (lf 129749754937366) (lf 3162451) (lf 3162451)))) (node (node (node (lf 113810124972175) (lf 6198817656675055681552) (lf 1062977066414997608) (lf 113810124972175)) (node (lf 30239992635415) (lf 8043708252224643252268) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832804051) (lf 108862456823878) (lf 14832804051) (lf 14832804051)) (node (lf 113643749955258445950812216) (lf 1126027459319251048) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1270064576834273307) (lf 9371864807339775852568) (lf 1062947375977168946) (lf 1270064576834273307)) (node (lf 8389107757) (lf 9371864822732938641460) (lf 8389107757) (lf 8389107757)) (node (lf 1126020317460381850) (lf 1157540563290570778) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 115457138711704186097745982) (lf 1062958373106712646) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 127005338443943) (lf 9371900838335818137628) (lf 127005338443943) (lf 127005338443943)) (node (lf 179226167328839) (lf 9371909862027747311674) (lf 179226167328839) (lf 179226167328839)) (node (lf 132506789404873) (lf 1062958374515998790) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309863) (lf 8707664921597154050062) (lf 3309863) (lf 3309863))) (node (node (lf 11745419407) (lf 8043744273325080887326) (lf 11745419407) (lf 11745419407)) (node (lf 15906611405) (lf 9298239994716249522262) (lf 15906611405) (lf 15906611405)) (node (lf 16846332147) (lf 801718808124735502) (lf 16846332147) (lf 16846332147)) (node (lf 3228003) (lf 7305658335394219212826) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1225023082331373585) (lf 7896026197850478526480) (lf 7748434242956652068902) (lf 1225023082331373585)) (node (lf 1107989974287311026) (lf 7896026214343152943150) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 65426780905495) (lf 141304022532218) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727732002907) (lf 111060070252566) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 4093878299) (lf 9372062965723380514840) (lf 9076897071433748742214) (lf 4093878299)) (node (lf 4228309023) (lf 8855274924974350483510) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 141302814769256) (lf 14832803997) (lf 14832803997)) (node (lf 3187075) (lf 1108000966450266194) (lf 3187075) (lf 3187075))) (node (node (lf 101716168335525) (lf 9150341752166807830558) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 9371873840927309676616) (lf 1646665) (lf 1646665)) (node (lf 7315742795) (lf 1157560357721391178) (lf 7315742795) (lf 7315742795)) (node (lf 3326259) (lf 801725399422943254) (lf 3326259) (lf 3326259))) (node (node (lf 16174686383) (lf 8043564134837543878696) (lf 16174686383) (lf 16174686383)) (node (lf 113813078204559) (lf 141300532297761) (lf 113813078204559) (lf 113813078204559)) (node (lf 1675407239156768820) (lf 1044919785072951322) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3441009) (lf 9224263834251578359834) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 110512261111943) (lf 3187075) (lf 909824992270172210) (lf 110512261111943)) (node (lf 133603213631667) (lf 7896107275837910876200) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027432081) (lf 108862456791110) (lf 14027432081) (lf 14027432081)) (node (lf 1684415537923153974) (lf 91268592812070) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 434205) (lf 6198808653873847435288) (lf 8560235097389424853030) (lf 434205)) (node (lf 1531963) (lf 9371873826633658515502) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 11007172630) (lf 16711885015) (lf 16711885015)) (node (lf 1144052310303523002) (lf 127554355822696) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 105014032031887) (lf 8043555121041219354652) (lf 105014032031887) (lf 105014032031887)) (node (lf 1056817) (lf 9150548930943806783542) (lf 1056817) (lf 1056817)) (node (lf 2105565) (lf 1098969579348983846) (lf 2105565) (lf 2105565)) (node (lf 3490065) (lf 909805195020648462) (lf 3490065) (lf 3490065))) (node (node (lf 1523884) (lf 8043600158137004769310) (lf 1523884) (lf 1523884)) (node (lf 12175328519692063703115) (lf 8043744299713359953998) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 131957301805228) (lf 1126029660020228204) (lf 131957301805228) (lf 131957301805228)) (node (lf 3424585) (lf 91266847391766) (lf 3424585) (lf 3424585)))) (node (node (node (lf 112161730035853) (lf 3473791) (lf 945866983428735050) (lf 112161730035853)) (node (lf 134702591025317) (lf 9371927866530652176424) (lf 134702591025317) (lf 134702591025317)) (node (lf 133605361377491) (lf 88520216641550) (lf 133605361377491) (lf 133605361377491)) (node (lf 135805189939383) (lf 1126008767621578822) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 119309428007049) (lf 9371720692151699734552) (lf 9076689894855773044786) (lf 119309428007049)) (node (lf 12550824091) (lf 9372080992216517935150) (lf 12550824091) (lf 12550824091)) (node (lf 121510733439179) (lf 17247879190) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180221) (lf 891810592150044722) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 98967590600869) (lf 7896044218846057807900) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105505) (lf 8043699252721969889338) (lf 2105505) (lf 2105505)) (node (lf 15503777959) (lf 141299190448178) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 1062939681543258126) (lf 3375389) (lf 3375389))) (node (node (lf 130304812884133) (lf 9150485867354883948574) (lf 130304812884133) (lf 130304812884133)) (node (lf 1495254456089575501) (lf 9150566961834990714964) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 62129856946281) (lf 108861047504966) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293523) (lf 747687708432056346) (lf 3293523) (lf 3293523)))) (node (node (node (lf 113811198697607) (lf 7379409277394614468624) (lf 1126027461198299240) (lf 113811198697607)) (node (lf 65424633159703) (lf 9298140892434703007788) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443482325) (lf 141301338177618) (lf 16443482325) (lf 16443482325)) (node (lf 136905775554777) (lf 1126034056389017716) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 120407060603027) (lf 9150539907251877609496) (lf 9076707920249398837318) (lf 120407060603027)) (node (lf 12685107357) (lf 9298113875234985246772) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 1157559254988521498) (lf 6241869853) (lf 6241869853)) (node (lf 1153061709118619838) (lf 1126008767890014278) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 127005875364007) (lf 9150566931048665137180) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 9371927876426256826426) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608430249) (lf 1157559257941311558) (lf 128108608430249) (lf 128108608430249)) (node (lf 3457321) (lf 8707754993589701623822) (lf 3457321) (lf 3457321))) (node (node (lf 3288719405) (lf 8855419026968287068190) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 9372081014206750490710) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 1125977981296001038) (lf 16577880275) (lf 16577880275)) (node (lf 3178857) (lf 9076545766473557393434) (lf 3178857) (lf 3178857)))) (node (node (node (lf 114908697043081) (lf 8043618164838932889616) (lf 9076599816266155704358) (lf 114908697043081)) (node (lf 3825655833) (lf 9371765740242601426990) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164807) (lf 1157516373229092878) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243630651) (lf 9396142102) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 990895282853224602) (lf 6641539521041959993372) (lf 945866979804856394) (lf 990895282853224602)) (node (lf 8523341855) (lf 9150485880549023481910) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 141303620075636) (lf 6376087639) (lf 6376087639)) (node (lf 3318163) (lf 1099005861823414376) (lf 3318163) (lf 3318163))) (node (node (lf 101716168335497) (lf 6862972508620426952734) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027399367) (lf 9298122893429356281928) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 1157554860700041298) (lf 1941613) (lf 1941613)) (node (lf 3391803) (lf 91270471270422) (lf 3391803) (lf 3391803))) (node (node (lf 11879653521) (lf 9371729708147047514152) (lf 11879653521) (lf 11879653521)) (node (lf 114363102445710) (lf 134151224172660) (lf 114363102445710) (lf 114363102445710)) (node (lf 139104664576213) (lf 97867541839922) (lf 139104664576213) (lf 139104664576213)) (node (lf 3539313) (lf 1062934181837635610) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 9597689991) (lf 3252619) (lf 801732004143317030) (lf 9597689991)) (node (lf 1378133375436881971) (lf 7896026211044618059816) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965261) (lf 17248125064) (lf 7583965261) (lf 7583965261)) (node (lf 1135043461982863572) (lf 129753379045484) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7674638256168252833928) (lf 8043708236831480463376) (lf 891803993067012134) (lf 7674638256168252833928)) (node (lf 8120639529) (lf 7896107279136445759534) (lf 8120639529) (lf 8120639529)) (node (lf 135254360342726) (lf 1157540562485264398) (lf 135254360342726) (lf 135254360342726)) (node (lf 140204713140467) (lf 747682209934393370) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 34636696870935) (lf 7600770212876601507868) (lf 9224434997425697816650) (lf 34636696870935)) (node (lf 12819292335) (lf 7896134305132256542774) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 1157522971909570598) (lf 8523603999) (lf 8523603999)) (node (lf 3514795) (lf 1108015260101427308) (lf 3514795) (lf 3514795))) (node (node (lf 101716168319113) (lf 9297942726354516951070) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125705) (lf 9298239987019668127816) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792233005) (lf 1126015366369067090) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440961) (lf 127554355527702) (lf 3440961) (lf 3440961)))) (node (node (node (lf 900803498022609030) (lf 3309947) (lf 1098976176620077106) (lf 900803498022609030)) (node (lf 1089971177462849682) (lf 9150512894450206359592) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 50033618231379) (lf 141301338144850) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204444672231) (lf 1044932979212484658) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 30238650343447) (lf 8855139800492854706200) (lf 1044926380397887526) (lf 30238650343447)) (node (lf 11585104751533025091610) (lf 8855401021365870575662) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711885001) (lf 141299189956630) (lf 16711885001) (lf 16711885001)) (node (lf 68727732019293) (lf 137449960472698) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 104464343359630) (lf 6862999529118679597084) (lf 104464343359630) (lf 104464343359630)) (node (lf 1564833) (lf 9298140897932261146678) (lf 1564833) (lf 1564833)) (node (lf 2105553) (lf 1157562554328760358) (lf 2105553) (lf 2105553)) (node (lf 3293463) (lf 738675010813771790) (lf 3293463) (lf 3293463))) (node (node (lf 1351139265865973805) (lf 7527109338470707314718) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 120410416455883) (lf 8855419053356566134862) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574799) (lf 141304022384750) (lf 69826572574799) (lf 69826572574799)) (node (lf 3244363) (lf 1062958370958917654) (lf 3244363) (lf 3244363)))) (node (node (node (lf 43433863553039) (lf 7822104113566684741648) (lf 1107996570014367818) (lf 43433863553039)) (node (lf 1098979476296319140) (lf 9372080988917983051816) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1089988771796639890) (lf 141297580081178) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9372063017957162926262) (lf 1107996568135319626) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1269787) (lf 7600878297068635340824) (lf 909824988646293554) (lf 1269787)) (node (lf 4094124085) (lf 9150404814656219037748) (lf 4094124085) (lf 4094124085)) (node (lf 120410684874907) (lf 137449758998550) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872510601273245884) (lf 97865931014194) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 30239724216359) (lf 9371783744745506291740) (lf 30239724216359) (lf 30239724216359)) (node (lf 1736904) (lf 9298086856935755857978) (lf 1736904) (lf 1736904)) (node (lf 62129453998121) (lf 1157562555134066738) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359007) (lf 7305658328797149446158) (lf 3359007) (lf 3359007))) (node (node (lf 61026049777679) (lf 8043708244528061857822) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480331) (lf 9372026969911710318676) (lf 15906480331) (lf 15906480331)) (node (lf 111225898279994892218925104) (lf 9396355182) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3440993) (lf 1044925283839049754) (lf 3440993) (lf 3440993)))) (node (node (node (lf 927837191354318991) (lf 9297870661063897497616) (lf 135250937036910) (lf 927837191354318991)) (node (lf 135802102669479) (lf 7822230230848925761582) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254295) (lf 10805674094) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445854497302812229816) (lf 1062927586781134862) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120409073868947) (lf 9371909843336049639448) (lf 1062958371093446726) (lf 120409073868947)) (node (lf 12684992669) (lf 9371927873127721943092) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 97867542044722) (lf 8389369885) (lf 8389369885)) (node (lf 1056893) (lf 1098989369148997706) (lf 1056893) (lf 1056893))) (node (node (lf 1035927981128999046) (lf 9372026939125384740892) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 127007486173319) (lf 9372062984415078187066) (lf 127007486173319) (lf 127007486173319)) (node (lf 1117024664621465800) (lf 1157540566511796298) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3359023) (lf 9224281842053018107918) (lf 3359023) (lf 3359023))) (node (node (lf 7583703085) (lf 9298239963929923944478) (lf 7583703085) (lf 7583703085)) (node (lf 61028197556239) (lf 9372063002007264231514) (lf 61028197556239) (lf 61028197556239)) (node (lf 9224480056519836713138) (lf 127552476479510) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3211631) (lf 801725403449671706) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 13355835527) (lf 3375481) (lf 1044926384021766182) (lf 13355835527)) (node (lf 102816619602099) (lf 7379535391378320605224) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965201) (lf 17248092182) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982617780) (lf 137449960439930) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 115460667555987) (lf 9371900831738748370960) (lf 7748542329347709157414) (lf 115460667555987)) (node (lf 12416639129) (lf 9371846805035894243374) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 141296774529038) (lf 8120901717) (lf 8120901717)) (node (lf 140204578857147) (lf 84671791480858) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 52231030431771) (lf 8855148809891132719132) (lf 9224480033421971603530) (lf 52231030431771)) (node (lf 17114325167) (lf 9298086854736732602422) (lf 17114325167) (lf 17114325167)) (node (lf 761937) (lf 1157540564095877158) (lf 761937) (lf 761937)) (node (lf 3244303) (lf 137448349712494) (lf 3244303) (lf 3244303))) (node (node (lf 8560118009301034123428) (lf 7822230222052832739358) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638143177) (lf 9371900864724097204300) (lf 15638143177) (lf 15638143177)) (node (lf 13429788191944845393964) (lf 1157559260223012968) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3547567) (lf 135250937036822) (lf 3547567) (lf 3547567)))) (node (node (node (lf 95118293082253) (lf 3441021) (lf 945864784405479494) (lf 95118293082253)) (node (lf 4094074931) (lf 8855401018067335692328) (lf 4094074931) (lf 4094074931)) (node (lf 185823505596499) (lf 17248092270) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905775440055) (lf 1107983373995786290) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1252030385236410391) (lf 6862900447727854010392) (lf 1107976775717994534) (lf 1252030385236410391)) (node (lf 12685107355) (lf 9150566940944269787182) (lf 12685107355) (lf 12685107355)) (node (lf 51133398278219) (lf 115459526115350) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 945847190608822310) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270361) (lf 7896026204447548293148) (lf 270361) (lf 270361)) (node (lf 1548449) (lf 9372026953419035902006) (lf 1548449) (lf 1548449)) (node (lf 1990887) (lf 945853789087875122) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 9076491716680959082510) (lf 3424537) (lf 3424537))) (node (node (lf 15906250925) (lf 8043618172535514284062) (lf 15906250925) (lf 15906250925)) (node (lf 14631403723) (lf 9150666037728258162766) (lf 14631403723) (lf 14631403723)) (node (lf 69826438324271) (lf 1157562559697469558) (lf 69826438324271) (lf 69826438324271)) (node (lf 3391821) (lf 111058056986646) (lf 3391821) (lf 3391821)))) (node (node (node (lf 87420906365063) (lf 6862891436130552741904) (lf 115459727671378) (lf 87420906365063)) (node (lf 31339772698647) (lf 9371846803936382615596) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852433491) (lf 141298385387558) (lf 7852433491) (lf 7852433491)) (node (lf 66528306077785) (lf 1108000966181830738) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 50031738740763) (lf 9150404799263056248856) (lf 8707809056576439468082) (lf 50031738740763)) (node (lf 4094074909) (lf 8043618184630142189620) (lf 4094074909) (lf 4094074909)) (node (lf 990912328639266970) (lf 1157522971104264218) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 69826975227999) (lf 909835985775837254) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 161631833538599) (lf 9371864809538799108124) (lf 161631833538599) (lf 161631833538599)) (node (lf 1468220762757857351) (lf 8855401027962940342330) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1621357445551554600) (lf 1157540566243360838) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3211559) (lf 7453286324582622838798) (lf 3211559) (lf 3211559))) (node (node (lf 11879702695) (lf 7896161313535881281566) (lf 11879702695) (lf 11879702695)) (node (lf 130305886871693) (lf 9298140915524447191126) (lf 130305886871693) (lf 130305886871693)) (node (lf 1153054011328954544) (lf 78074452557838) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3539297) (lf 1107975678622351386) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1225023081257508878) (lf 7895990169053459496976) (lf 1126035157779693686) (lf 1225023081257508878)) (node (lf 135802505322663) (lf 7379517380278345973806) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003799) (lf 135250735890550) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979499) (lf 91268860657686) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 981886983818403986) (lf 9150666008041444212760) (lf 1098987168515080262) (lf 981886983818403986)) (node (lf 4228341791) (lf 9372080995515052818484) (lf 4228341791) (lf 4228341791)) (node (lf 14832853149) (lf 111061681578058) (lf 14832853149) (lf 14832853149)) (node (lf 2105597) (lf 1062964970176479314) (lf 2105597) (lf 2105597))) (node (node (lf 10920940896786848227366) (lf 7379454321087469649950) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1035941177416278150) (lf 8855365006862502707272) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1117024664621220008) (lf 111061479833674) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3227955) (lf 1125977980356378638) (lf 3227955) (lf 3227955))) (node (node (lf 11879702701) (lf 7379481348182792060968) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300615) (lf 9372081028500401651824) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528305913909) (lf 90170289356826) (lf 66528305913909) (lf 66528305913909)) (node (lf 3342703) (lf 7748524308352129875994) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 92918464454791) (lf 3473785) (lf 1107976778805067814) (lf 92918464454791)) (node (lf 133603213615283) (lf 9297996775047603634216) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448465) (lf 141298385354790) (lf 14027448465) (lf 14027448465)) (node (lf 66528440148023) (lf 945847190340386854) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 434201) (lf 9298275985030361579536) (lf 9002920926362240368678) (lf 434201)) (node (lf 16711622837) (lf 8855364992568851546158) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 1125988427059118094) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663513274) (lf 108862658150470) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 86441664369572614550798358) (lf 6862945485923151052828) (lf 1108015258624966764) (lf 86441664369572614550798358)) (node (lf 499769) (lf 9371900852629469298742) (lf 499769) (lf 499769)) (node (lf 106390194915959185433296928) (lf 1157554857747251238) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408145) (lf 90169483116558) (lf 3408145) (lf 3408145))) (node (node (lf 12483674284) (lf 7600878300367170224158) (lf 12483674284) (lf 12483674284)) (node (lf 1663051) (lf 9372026965513663807564) (lf 1663051) (lf 1663051)) (node (lf 139104127393965) (lf 141303082762348) (lf 139104127393965) (lf 139104127393965)) (node (lf 3260743) (lf 945847186716147734) (lf 3260743) (lf 3260743)))) (node (node (node (lf 94568470151309) (lf 3359103) (lf 1098987171736354886) (lf 94568470151309)) (node (lf 103915996995749) (lf 8855419032465845207080) (lf 103915996995749) (lf 103915996995749)) (node (lf 133605361361107) (lf 141303754063990) (lf 133605361361107) (lf 133605361361107)) (node (lf 140204310323415) (lf 1062958372838277190) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1253401) (lf 8043492068447412797464) (lf 8560181060790966075442) (lf 1253401)) (node (lf 12819325083) (lf 9372026949020989390894) (lf 12819325083) (lf 12819325083)) (node (lf 50033349713947) (lf 129753177489430) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792886373586534460) (lf 1098969577939697702) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319065) (lf 7379535384781250838556) (lf 1319065) (lf 1319065)) (node (lf 2105529) (lf 8043681238323460374586) (lf 2105529) (lf 2105529)) (node (lf 15638257831) (lf 1062947379399721010) (lf 15638257831) (lf 15638257831)) (node (lf 3244315) (lf 909817294212382734) (lf 3244315) (lf 3244315))) (node (node (lf 12684992653) (lf 9371783745845017919518) (lf 12684992653) (lf 12684992653)) (node (lf 59929625469003) (lf 9372081009808703979598) (lf 59929625469003) (lf 59929625469003)) (node (lf 13503521126143666798638) (lf 11007000712) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3195219) (lf 1099008059235991574) (lf 3195219) (lf 3195219)))) (node (node (node (lf 113811198713999) (lf 6641539514444890226704) (lf 127554355576936) (lf 113811198713999)) (node (lf 65424633258023) (lf 9371873825534146887724) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206611) (lf 111061480079434) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955258445145505848) (lf 129751499784300) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1270064576834289691) (lf 7896134288639582126104) (lf 1125997771565678642) (lf 1270064576834289691)) (node (lf 8389107741) (lf 7896134304032744914996) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 1157552657918656538) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711701987074490430) (lf 108861047291974) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 127005875314855) (lf 8043744272225569259548) (lf 127005875314855) (lf 127005875314855)) (node (lf 118211393167559) (lf 8855419042361449857082) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789404841) (lf 1157554859894734918) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326247) (lf 801718806379905038) (lf 3326247) (lf 3326247))) (node (node (lf 12819226767) (lf 8855401012569777553438) (lf 12819226767) (lf 12819226767)) (node (lf 14832738445) (lf 9372026971011221946454) (lf 14832738445) (lf 14832738445)) (node (lf 16443662547) (lf 891790800672309262) (lf 16443662547) (lf 16443662547)) (node (lf 3260771) (lf 7453232287984164061210) (lf 3260771) (lf 3260771)))) (node (node (node (lf 79724190736521) (lf 9150404794865009737744) (lf 8560090982201348735014) (lf 79724190736521)) (node (lf 1107986675685277862) (lf 8855256906177794457646) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 119311441748167) (lf 141296773808142) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732002875) (lf 115458116829206) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 6241361947) (lf 9372080980121890029592) (lf 9224471024023693590598) (lf 6241361947)) (node (lf 8523341879) (lf 9297996782744185028662) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 129753379250284) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 1126015364959780946) (lf 3219847) (lf 3219847))) (node (node (lf 92919941079177) (lf 6862963501421172195358) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874311) (lf 8043744296414825070664) (lf 57729796874311) (lf 57729796874311)) (node (lf 8255299691) (lf 1157562556744679498) (lf 8255299691) (lf 8255299691)) (node (lf 3359031) (lf 891797393312530454) (lf 3359031) (lf 3359031))) (node (node (lf 11879686313) (lf 8855220874082240544808) (lf 11879686313) (lf 11879686313)) (node (lf 114363102478534) (lf 141301337702433) (lf 114363102478534) (lf 114363102478534)) (node (lf 1675405039931916340) (lf 1098962980601495578) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3457393) (lf 9224281848650087874586) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 110511187435657) (lf 3195259) (lf 945853789289201714) (lf 110511187435657)) (node (lf 133602945163411) (lf 9371846801737359360040) (lf 133602945163411) (lf 133602945163411)) (node (lf 16174948553) (lf 141300532838470) (lf 16174948553) (lf 16174948553)) (node (lf 1684412239320891446) (lf 1098969577671262246) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 696349) (lf 6346382606463792283672) (lf 8707809049979369701414) (lf 696349)) (node (lf 67624059232283) (lf 9150539919346505515054) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384921) (lf 17248321558) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 129753379078252) (lf 2072701) (lf 2072701))) (node (node (lf 855771900802187406) (lf 9297933718055750565916) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 96718788214909369626001440) (lf 9298122883533751631926) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810593) (lf 1157559255793827878) (lf 1810593) (lf 1810593)) (node (lf 3522833) (lf 1062927584632946702) (lf 3522833) (lf 3522833))) (node (node (lf 1523886) (lf 9150404802561591132190) (lf 1523886) (lf 1523886)) (node (lf 1486237360290627659) (lf 8855401038958056620110) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 138554371571884) (lf 1157562559026380908) (lf 138554371571884) (lf 138554371571884)) (node (lf 3457353) (lf 1098969576328445974) (lf 3457353) (lf 3457353)))) (node (node (node (lf 918828892453732493) (lf 3506559) (lf 1044946175231066186) (lf 918828892453732493)) (node (lf 134702859460773) (lf 9150666016837537234984) (lf 134702859460773) (lf 134702859460773)) (node (lf 120410953375891) (lf 141296774774798) (lf 120410953375891) (lf 120410953375891)) (node (lf 9372063017957968363734) (lf 945866981549686858) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 101165808427144) (lf 6715425574329711493144) (lf 9224263847445717893170) (lf 101165808427144)) (node (lf 16845856947) (lf 7527091336166825705524) (lf 16845856947) (lf 16845856947)) (node (lf 138003542139091) (lf 134151224066070) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664527037) (lf 909824990659559474) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11544101029) (lf 8043618171436002656284) (lf 11544101029) (lf 11544101029)) (node (lf 9445588753034933305504) (lf 9371864826031473524794) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1108013067185733798) (lf 1157559256599134258) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3391773) (lf 90169483837454) (lf 3391773) (lf 3391773))) (node (node (lf 8707709976289488437388) (lf 9371846796239801221150) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027432139) (lf 9298140914424935563348) (lf 14027432139) (lf 14027432139)) (node (lf 62129722695761) (lf 111060070760522) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342675) (lf 801730903960600602) (lf 3342675) (lf 3342675)))) (node (node (node (lf 113811198828687) (lf 7895918111459421437968) (lf 129753378832492) (lf 113811198828687)) (node (lf 93694038668630720082395158) (lf 9372026947921477763116) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269854716114) (lf 127554154496104) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775554745) (lf 1126035155900645494) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 120409073885339) (lf 9298113859841822457880) (lf 9224281872839343685702) (lf 120409073885339)) (node (lf 16980091067) (lf 9371900851529957670964) (lf 16980091067) (lf 16980091067)) (node (lf 8389369941) (lf 1157560354500165658) (lf 8389369941) (lf 8389369941)) (node (lf 140754603163838) (lf 945866981818122314) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 127005338427527) (lf 9298140883638609985564) (lf 127005338427527) (lf 127005338427527)) (node (lf 118210990497927) (lf 9150666026733141884986) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905372803273) (lf 1107994370789785670) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506473) (lf 891790798927478798) (lf 3506473) (lf 3506473))) (node (node (lf 3288719401) (lf 9150566932148176764958) (lf 3288719401) (lf 3288719401)) (node (lf 44535523139655) (lf 9150666044325327929434) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880243) (lf 11006967830) (lf 16577880243) (lf 16577880243)) (node (lf 3211625) (lf 9224119719063502241818) (lf 3211625) (lf 3211625)))) (node (node (node (lf 6493974569610265067656) (lf 7600959357463881646096) (lf 7453376409769309945894) (lf 6493974569610265067656)) (node (lf 8120639543) (lf 8043618181331607306286) (lf 8120639543) (lf 8120639543)) (node (lf 1108004270019068102) (lf 1157522970298957838) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 69827243499579) (lf 134149814779926) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8117414157133615939724) (lf 6715326497336932417564) (lf 9076743951245441122378) (lf 8117414157133615939724)) (node (lf 12819325111) (lf 9371846809433940754486) (lf 12819325111) (lf 12819325111)) (node (lf 8523604059) (lf 141303754293366) (lf 8523604059) (lf 8523604059)) (node (lf 3350935) (lf 1108013061078171752) (lf 3350935) (lf 3350935))) (node (node (lf 128105521160359) (lf 7600842271570151194654) (lf 128105521160359) (lf 128105521160359)) (node (lf 14564270279) (lf 9371909869724328706120) (lf 14564270279) (lf 14564270279)) (node (lf 68727060930667) (lf 141301337931858) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506491) (lf 97867541135382) (lf 3506491) (lf 3506491))) (node (node (lf 16174686377) (lf 8855247895680004816936) (lf 16174686377) (lf 16174686377)) (node (lf 113813011087502) (lf 141303753916449) (lf 113813011087502) (lf 113813011087502)) (node (lf 139104933028053) (lf 108862658117702) (lf 139104933028053) (lf 139104933028053)) (node (lf 3178869) (lf 9224434971037418749978) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 11208302727) (lf 3277175) (lf 891803996690890790) (lf 11208302727)) (node (lf 168228903354419) (lf 8855256902879259574312) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436448785) (lf 88520216608782) (lf 5436448785) (lf 5436448785)) (node (lf 1135043461982863540) (lf 11006967918) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12013756563) (lf 8855364976076177129488) (lf 9002902911963730853926) (lf 12013756563)) (node (lf 8120639513) (lf 8855337970971087274030) (lf 8120639513) (lf 8120639513)) (node (lf 5973401685) (lf 1157552657113350158) (lf 5973401685) (lf 5973401685)) (node (lf 140204713140411) (lf 801725405462937626) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 52228882915351) (lf 7822131141761518780444) (lf 1107996566927294538) (lf 52228882915351)) (node (lf 12819292319) (lf 8043708257722201391158) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 891803996489564198) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 1126029658610942060) (lf 3547567) (lf 3547567))) (node (node (lf 128105521160357) (lf 9371729702649489375262) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147913) (lf 9372026963314640552008) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788193594314408012) (lf 1157562557281550418) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3473729) (lf 129753378816022) (lf 3473729) (lf 3473729)))) (node (node (node (lf 900812294115631238) (lf 3375485) (lf 1107983375874834482) (lf 900812294115631238)) (node (lf 1089973376486105234) (lf 9298086847040151207976) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1522266157846528083) (lf 141302814539880) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204444672215) (lf 1062947377721999410) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47830836387863) (lf 9150287705672744402968) (lf 1062940778907402278) (lf 47830836387863)) (node (lf 11585104750433446281242) (lf 9150548926545760272430) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14564270233) (lf 108862456250390) (lf 14564270233) (lf 14564270233)) (node (lf 68727732019261) (lf 801732002532704294) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1318945) (lf 8043591149838238384156) (lf 1318945) (lf 1318945)) (node (lf 2105535) (lf 9371927874227233570870) (lf 2105535) (lf 2105535)) (node (lf 1712289) (lf 891810593559330866) (lf 1712289) (lf 1712289)) (node (lf 3326231) (lf 6567734522651896659982) (lf 3326231) (lf 3326231))) (node (node (lf 164933992415277) (lf 7600896314765679738910) (lf 164933992415277) (lf 164933992415277)) (node (lf 119860593524939) (lf 9150566958536455831630) (lf 119860593524939) (lf 119860593524939)) (node (lf 69826572574767) (lf 1157560360539963508) (lf 69826572574767) (lf 69826572574767)) (node (lf 3260747) (lf 108859033698326) (lf 3260747) (lf 3260747)))) (node (node (node (lf 43433863667727) (lf 7895891089861657165840) (lf 1126010968523882570) (lf 43433863667727)) (node (lf 1098981675319574692) (lf 9150404810258172526636) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1089990970819895442) (lf 11007172748) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9372058511608756486326) (lf 1126010966644834378) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 32437673631771) (lf 7896026202248525037592) (lf 9002920932959310135346) (lf 32437673631771)) (node (lf 4094124077) (lf 9297978767246163886132) (lf 4094124077) (lf 4094124077)) (node (lf 138003407855771) (lf 141304022384662) (lf 138003407855771) (lf 138003407855771)) (node (lf 2089087) (lf 1098976175009464370) (lf 2089087) (lf 2089087))) (node (node (lf 1324087980348211239) (lf 8043681221830785957916) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1736908) (lf 9371873833230728282170) (lf 1736908) (lf 1736908)) (node (lf 66527500509225) (lf 909835987185123398) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408159) (lf 7453232281387094294542) (lf 3408159) (lf 3408159))) (node (node (lf 61027123585039) (lf 8855364983772758523934) (lf 61027123585039) (lf 61027123585039)) (node (lf 13758980237) (lf 9372081013107238862932) (lf 13758980237) (lf 13758980237)) (node (lf 1153054011597586640) (lf 134149814943860) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3473761) (lf 1062939682348564506) (lf 3473761) (lf 3473761)))) (node (node (node (lf 927837191354310790) (lf 9371657637358869921808) (lf 137449960325230) (lf 927837191354310790)) (node (lf 105015642841255) (lf 9150395804158429397038) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641470487) (lf 17248125038) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854497302006923448) (lf 1098956383800164366) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 837756402579759250) (lf 8855419023669752184856) (lf 9003074066341757288518) (lf 837756402579759250)) (node (lf 16980091053) (lf 9150666023434607001652) (lf 16980091053) (lf 16980091053)) (node (lf 14832853205) (lf 141299190890546) (lf 14832853205) (lf 14832853205)) (node (lf 1056889) (lf 1107996568403755082) (lf 1056889) (lf 1056889))) (node (node (lf 1035927981531652230) (lf 9372062967922403770396) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127008023044231) (lf 9372080998813587701818) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117024664621465768) (lf 1044946175029739594) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3457327) (lf 9224317870850037137422) (lf 3457327) (lf 3457327))) (node (node (lf 3288670225) (lf 9372026940224896368670) (lf 3288670225) (lf 3288670225)) (node (lf 61029271330887) (lf 9372081016405773746266) (lf 61029271330887) (lf 61029271330887)) (node (lf 2007157) (lf 134149546344470) (lf 2007157) (lf 2007157)) (node (lf 3244399) (lf 9076599809669085937690) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 13356032135) (lf 3408249) (lf 1062940782531280934) (lf 13356032135)) (node (lf 100617462112403) (lf 8043618178033072422952) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027448525) (lf 88521021915162) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 801732002264268838) (lf 2023543) (lf 2023543))) (node (node (lf 237593) (lf 9371909838938003128336) (lf 8560199068592405823526) (lf 237593)) (node (lf 16711622839) (lf 9371864819434403758126) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 1098966829294845966) (lf 5973385241) (lf 5973385241)) (node (lf 140204578660539) (lf 1098962980869931034) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 34636696838159) (lf 9150296715071022415900) (lf 1062964968163213394) (lf 34636696838159)) (node (lf 17114325151) (lf 9371873831031705026614) (lf 17114325151) (lf 17114325151)) (node (lf 1056857) (lf 1044926383820439590) (lf 1056857) (lf 1056857)) (node (lf 3293455) (lf 1108019658147938420) (lf 3293455) (lf 3293455))) (node (node (lf 8560118009301034123400) (lf 7896017198347805163550) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14564270217) (lf 9371909871923351961676) (lf 14564270217) (lf 14564270217)) (node (lf 139104396091597) (lf 1157560359734657128) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162439) (lf 137449960325142) (lf 3162439) (lf 3162439)))) (node (node (node (lf 112710479126669) (lf 3473789) (lf 1044943976207810630) (lf 112710479126669)) (node (lf 7852171315) (lf 9150548923247225389096) (lf 7852171315) (lf 7852171315)) (node (lf 120410953392339) (lf 134151224230004) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775308983) (lf 1125997772505301042) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1252047977422454807) (lf 7526983234382605828120) (lf 1125991174495911974) (lf 1252047977422454807)) (node (lf 16845873339) (lf 9371927869829187059758) (lf 16845873339) (lf 16845873339)) (node (lf 52232909905995) (lf 141301337702422) (lf 52232909905995) (lf 52232909905995)) (node (lf 114852675792889672658419772) (lf 1044926382411153446) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270353) (lf 8043600157037493141532) (lf 270353) (lf 270353)) (node (lf 2105533) (lf 9298276005921082507318) (lf 2105533) (lf 2105533)) (node (lf 1982694) (lf 1157540564901183538) (lf 1982694) (lf 1982694)) (node (lf 3473689) (lf 747687707626749966) (lf 3473689) (lf 3473689))) (node (node (lf 12684992677) (lf 8855274911780210950174) (lf 12684992677) (lf 12684992677)) (node (lf 14631420107) (lf 9298239990318203011150) (lf 14631420107) (lf 14631420107)) (node (lf 69826438094895) (lf 78074721927182) (lf 69826438094895) (lf 69826438094895)) (node (lf 3457357) (lf 1098989367538040854) (lf 3457357) (lf 3457357)))) (node (node (node (lf 96216999387271) (lf 8043483056850111528976) (lf 1108000968060878930) (lf 96216999387271)) (node (lf 65424767508519) (lf 9371864818334892130348) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564368595) (lf 97867340546098) (lf 14564368595) (lf 14564368595)) (node (lf 66528305946681) (lf 1126015364691345490) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1270046982769180699) (lf 9371765728147973521432) (lf 945853785665323058) (lf 1270046982769180699)) (node (lf 8389107765) (lf 9297996781644673400884) (lf 8389107765) (lf 8389107765)) (node (lf 1126020867820241050) (lf 1157533966220705818) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 115457138711704186634747966) (lf 945864782794866758) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 100617059377319) (lf 8043708243428550230044) (lf 100617059377319) (lf 100617059377319)) (node (lf 179225630408775) (lf 9150548933142830039098) (lf 179225630408775) (lf 179225630408775)) (node (lf 1621361843598065704) (lf 1044943976006484038) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3227943) (lf 7748434229762512535566) (lf 3227943) (lf 3227943))) (node (node (lf 11879702671) (lf 8043735266125826129950) (lf 11879702671) (lf 11879702671)) (node (lf 15906513101) (lf 9371927891819419615318) (lf 15906513101) (lf 15906513101)) (node (lf 9445818463007429755056) (lf 90169484050446) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3162467) (lf 1125990077131866138) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10035389090458612408334) (lf 8043564121643404345360) (lf 7305712385186817523750) (lf 10035389090458612408334)) (node (lf 855785096552530086) (lf 7600878309163263246382) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 52232641372183) (lf 141303754096758) (lf 52232641372183) (lf 52232641372183)) (node (lf 69827377979483) (lf 97865930522646) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 981886983952621714) (lf 9298239960631389061144) (lf 1107994367904038982) (lf 981886983952621714)) (node (lf 8523341883) (lf 7896044233139708969014) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 141300801503306) (lf 14832804045) (lf 14832804045)) (node (lf 2105593) (lf 115458117058642) (lf 2105593) (lf 2105593))) (node (node (lf 1333122668064800809) (lf 8043537107742221467678) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 1035945575462789254) (lf 9150512912042392404040) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7449976939) (lf 141300801060938) (lf 7449976939) (lf 7449976939)) (node (lf 3277107) (lf 90170288455702) (lf 3277107) (lf 3277107))) (node (node (lf 11879702697) (lf 7600842277067709333544) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300559) (lf 9372081032898448162936) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727329169461) (lf 747682209665957914) (lf 68727329169461) (lf 68727329169461)) (node (lf 3375473) (lf 9002902905366661087258) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 110510650499207) (lf 3506553) (lf 1125991177314582566) (lf 110510650499207)) (node (lf 133602810945683) (lf 9371783751342576058408) (lf 133602810945683) (lf 133602810945683)) (node (lf 14027432137) (lf 97867340513330) (lf 14027432137) (lf 14027432137)) (node (lf 69826975031351) (lf 1044926382142717990) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 696345) (lf 9372080975723843518480) (lf 9076707902657212792870) (lf 696345)) (node (lf 12416524441) (lf 9150512897748741242926) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 1157562552718147598) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663316666) (lf 111061681406026) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 86441664369572614550798350) (lf 8043537106642709839900) (lf 1126029657402884204) (lf 86441664369572614550798350)) (node (lf 499761) (lf 8043744286519220420662) (lf 499761) (lf 499761)) (node (lf 1810649) (lf 91270270533670) (lf 1810649) (lf 1810649)) (node (lf 3440913) (lf 747675606019391502) (lf 3440913) (lf 3440913))) (node (node (lf 12483674284) (lf 7822239229252087496734) (lf 12483674284) (lf 12483674284)) (node (lf 50033081294923) (lf 9372062994310682837068) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554573168844) (lf 1157559260491448428) (lf 138554573168844) (lf 138554573168844)) (node (lf 3293511) (lf 1044926379994693654) (lf 3293511) (lf 3293511)))) (node (node (node (lf 112160656195725) (lf 3383707) (lf 1107994370991112262) (lf 112160656195725)) (node (lf 134702859460787) (lf 9150566937645734903848) (lf 134702859460787) (lf 134702859460787)) (node (lf 120410819158163) (lf 137449759113338) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204310323383) (lf 108860778856518) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5972893719) (lf 9297870665461944008728) (lf 8707755013380910923826) (lf 5972893719)) (node (lf 16845889723) (lf 9298276001523035996206) (lf 16845889723) (lf 16845889723)) (node (lf 67626072694811) (lf 141303082745878) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245805) (lf 1107976777194455078) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319057) (lf 7527109337371195686940) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 8855337977568157040698) (lf 1450145) (lf 1450145)) (node (lf 16577781959) (lf 1157554858552557618) (lf 16577781959) (lf 16577781959)) (node (lf 3277083) (lf 945846091231412238) (lf 3277083) (lf 3277083))) (node (node (lf 15906218125) (lf 7600959365160463040542) (lf 15906218125) (lf 15906218125)) (node (lf 1495245659191222346) (lf 9150548947436481200212) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 13503584176538449985582) (lf 91268861460518) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3227987) (lf 1126029657402867734) (lf 3227987) (lf 3227987)))) (node (node (node (lf 96217938911367) (lf 6715326490739862650896) (lf 1099005863434027112) (lf 96217938911367)) (node (lf 65424633258007) (lf 9371900847131911159852) (lf 65424633258007) (lf 65424633258007)) (node (lf 16443416787) (lf 141300801306698) (lf 16443416787) (lf 16443416787)) (node (lf 113643749955257345633878072) (lf 1126029658342506604) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 87421711769747) (lf 7896161310237346398232) (lf 7748542346939895201862) (lf 87421711769747)) (node (lf 12685107381) (lf 8855364995867386429492) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 1157554856941944858) (lf 6241869901) (lf 6241869901)) (node (lf 140204578889919) (lf 1098987170125742150) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 127004935774343) (lf 9371909845535072895004) (lf 127004935774343) (lf 127004935774343)) (node (lf 127007486189767) (lf 9150566947541339553850) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835915977) (lf 108862456578118) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408169) (lf 9224173755661961019406) (lf 3408169) (lf 3408169))) (node (node (lf 105015105872015) (lf 9150548917749667250206) (lf 105015105872015) (lf 105015105872015)) (node (lf 15906480269) (lf 9298276023513268551766) (lf 15906480269) (lf 15906480269)) (node (lf 16443662515) (lf 909805199181824014) (lf 16443662515) (lf 16443662515)) (node (lf 3309923) (lf 7748380193164053757978) (lf 3309923) (lf 3309923)))) (node (node (node (lf 97316511015049) (lf 9371765723749927010320) (lf 8707664934791293583398) (lf 97316511015049)) (node (lf 1107989974287311014) (lf 9150404811357684154414) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804250415315) (lf 1157509776159227918) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727731871803) (lf 127552744914966) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 6241624093) (lf 6198817663272125448220) (lf 9224480031222948347974) (lf 6241624093)) (node (lf 4228243487) (lf 9371783759039157452854) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 141303083204716) (lf 14832738461) (lf 14832738461)) (node (lf 3252619) (lf 1062977064804384872) (lf 3252619) (lf 3252619))) (node (node (lf 128104447402149) (lf 8043555122140730982430) (lf 128104447402149) (lf 128104447402149)) (node (lf 12101532535098593321030) (lf 8855401035659521736776) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 7449960523) (lf 1157552661676752978) (lf 7449960523) (lf 7449960523)) (node (lf 3473719) (lf 84669777526806) (lf 3473719) (lf 3473719))) (node (node (lf 11879686289) (lf 9150368779262130241576) (lf 11879686289) (lf 11879686289)) (node (lf 936862535504150670) (lf 141302814277665) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1675407238955171892) (lf 1107970179856252954) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3482023) (lf 9076743924857162055706) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 110512261177481) (lf 3219847) (lf 1044932981091532850) (lf 110512261177481)) (node (lf 133603213598867) (lf 9371864816135868874792) (lf 133603213598867) (lf 133603213598867)) (node (lf 14027399313) (lf 111061480046666) (lf 14027399313) (lf 14027399313)) (node (lf 1684415537855774774) (lf 1107976776926019622) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 5704687645) (lf 6862891440528599253016) (lf 945847188595556390) (lf 5704687645)) (node (lf 67623924949019) (lf 9298113871936450363438) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564368585) (lf 91270269943830) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084845) (lf 11007000686) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 87971601793166) (lf 9371720694350722990108) (lf 87971601793166) (lf 87971601793166)) (node (lf 1564861) (lf 9371909859828724056118) (lf 1564861) (lf 1564861)) (node (lf 1777873) (lf 1107976778603741222) (lf 1777873) (lf 1777873)) (node (lf 3277077) (lf 1098956382188781582) (lf 3277077) (lf 3277077))) (node (node (lf 1417261) (lf 9297978755151535980574) (lf 1417261) (lf 1417261)) (node (lf 1486246156383649867) (lf 9150548944137946316878) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1135039063399170220) (lf 141303619682414) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3490121) (lf 1107976775717404694) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1171471) (lf 3539327) (lf 1062960573740580938) (lf 1171471)) (node (lf 846777897163571364) (lf 9298239969427482083368) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 133605361344659) (lf 10805674006) (lf 133605361344659) (lf 133605361344659)) (node (lf 9372063017957968363702) (lf 1062960571861532746) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 118759605141657) (lf 7822230218754297856024) (lf 7748542335944778924082) (lf 118759605141657)) (node (lf 138001260109979) (lf 7822239241346715402292) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139083) (lf 141303619682326) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345131196) (lf 945853787678588978) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12080971941) (lf 8855274910680699322396) (lf 12080971941) (lf 12080971941)) (node (lf 14295867593) (lf 7896134307331279798330) (lf 14295867593) (lf 14295867593)) (node (lf 1908841) (lf 1107983375673507890) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 1098968478562287630) (lf 3440925) (lf 3440925))) (node (node (lf 1433647) (lf 8043699237328807100446) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 9371927890719907987540) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722499121) (lf 115458117271634) (lf 62129722499121) (lf 62129722499121)) (node (lf 3318163) (lf 891802896508174362) (lf 3318163) (lf 3318163)))) (node (node (node (lf 783713206245908614) (lf 8043492064049366286352) (lf 1108015261712040044) (lf 783713206245908614)) (node (lf 93696104730989123407757334) (lf 9372062976718496792620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 141302814572648) (lf 1761367) (lf 1761367)) (node (lf 136905775456473) (lf 90169484083214) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 102815008776339) (lf 9371900836136794882072) (lf 9076743949046417866822) (lf 102815008776339)) (node (lf 12685058221) (lf 9371909858729212428340) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 1157562553523453978) (lf 6241820701) (lf 6241820701)) (node (lf 140754603131070) (lf 1044946173620453450) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 819750800968704134) (lf 9371927859933582409756) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 127007083520135) (lf 9298239979323086733370) (lf 127007083520135) (lf 127007083520135)) (node (lf 136905372803241) (lf 1157560357452955718) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522857) (lf 7748542316153569624078) (lf 3522857) (lf 3522857))) (node (node (lf 3288719377) (lf 9298140884738121613342) (lf 3288719377) (lf 3288719377)) (node (lf 44535523106831) (lf 9298239996915272777818) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846315731) (lf 91268592222230) (lf 16846315731) (lf 16846315731)) (node (lf 3178861) (lf 7305712378589747757082) (lf 3178861) (lf 3178861)))) (node (node (node (lf 7674566190327676371080) (lf 9150485859658302554128) (lf 7748524314949199642662) (lf 7674566190327676371080)) (node (lf 3825639449) (lf 9297996778346138517550) (lf 3825639449) (lf 3825639449)) (node (lf 118761685926086) (lf 891801246435426318) (lf 118761685926086) (lf 118761685926086)) (node (lf 67627146502203) (lf 135249326424086) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 990895282853224588) (lf 6862900449926877265948) (lf 8707908148962381332554) (lf 990895282853224588)) (node (lf 12819325103) (lf 7896125297933001785398) (lf 12819325103) (lf 12819325103)) (node (lf 6376087583) (lf 137449960644730) (lf 6376087583) (lf 6376087583)) (node (lf 3416479) (lf 1126027459587686504) (lf 3416479) (lf 3416479))) (node (node (lf 128104447402121) (lf 7895990176750040891422) (lf 128104447402121) (lf 128104447402121)) (node (lf 15638012103) (lf 8855419050058031251528) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930637) (lf 1157559258746617938) (lf 68727060930637) (lf 68727060930637)) (node (lf 3350935) (lf 108862657576982) (lf 3350935) (lf 3350935))) (node (node (lf 16174686353) (lf 9297969753449839362088) (lf 16174686353) (lf 16174686353)) (node (lf 5436465229) (lf 141304022384673) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028021) (lf 111061681373258) (lf 139104933028021) (lf 139104933028021)) (node (lf 3277173) (lf 1125984577426145306) (lf 3277173) (lf 3277173)))))))
set_option maxRecDepth 524288 in
private def p44234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bb437591af234e18445938b2d161e2ccc2d48a7b0326166452485811ad612d466b51af88be14941fa83f9001a0dbc1bf8381235e3344666857722d546be61886f10dde1bac8d78b2316522cc425a85a122d634aa8d7c6eb0c9618446b484b5164d31460a18327066a09c469d8d7d1b3e368412a820b0ed61dc437a86fb10061eec62891ab88da32ea628cd7d1b421bc437786ed0a421874214864b0bd2362c58e8565157b0dfc23e42058a362af426691a1040a31448d584ab0a5e17642f08d411a7634dc2b7852b0faa1be43dc842d08da32928d5cd2f232317842974c518dda1bac2968695057a314262dc3c7068d3146102851b157a13342558c5b1a5e34ec69e86f10dda113421587b90df21f54295856f1a6e165c1e68c50a23b1bc437691ae98b72af410284ab0a5a1bb43778607065e34bc19a823f18b606fc88e819898b714b437686ef0c0a112c21587b50dea1d3488e8149184b05a409e42058a362af426684ab0dde1bb43758201184a14b434a829b232246346bf8607040a092c12a8d830a6e19046a6845f235647043a986fb0f2e0d4c1ed83ab078e316a8d5c335065e06fc0cc91ab047d47060a4816919e246ac09e42058a5a1bb43778607045608143b586f50e9a47028e1c5af0b4e2c228e0c14d037e066467891ab8362316a8c6c52d04021bbc3768335065e46ac216842b08be112c30291c104161dac37a874d029605a48c68cfaa3831bbc375824b04aa19046d351ab8a5a1bbc37686eb0a42146c3da87bb0dea1bec3c887710416082412582550456181c6d385370c82356c22f91aaa32312ac8c851bf88be10b28c8c29b232246fc226842b0f661bcc3fe822f0be946fe8dc91bd889a10ac3d986f30ffa08bc2fb51bb8a82362a8dcc5eb0bd246de1049181085546d63df87baa3670e941a351ada35a14aa8d8c52b085646b63ea91a38fd21ee28cac14119ed46462f3852d0de21bbc37686eb1afa464429b8d4d2346092c320845f235a1e4437a87d1232a14aa8d7c1b30b3146b6290851b23570d441b991a988ba0d128d1c6f10dda458c8cac56f1af616640d98cf0a32308040a186f10dde0cd419382711b060954105876b0ede1bd437c874d0f22200c3ea91911aee192c30d91951651464637886ef0dd614cc6a6814b029a05a42b68373069e16a42d78b2c984b2af4100851b099a050c37886ef0dda1bac19a83270a5e174c2ec869104e246446c18d7d1afe09546128d4d2346469c3258d770aca159c1b9816902961d343a986f50df61dac3cb820706a217ac3088b32a347095437886ed074a165c8d18d7a984b050c1938339184a0fcc8d2c1d90339309661291a4a34f1bc437786eb16622ca42d28b0aa34b14842408368984b0e04612519986fe15928c8c51b099a1bc43769199232246948cb8d96a34b367c8d1c56f233f14ac3e886f5033a1d348cf51918a3613348cc814304020c9c19a82712321468637886ed232d464625591910df21d440ce919f837e05328c8c6ef0dda1dbc3dc8207232210aa8cec52b0e9a207c3e85199895609546d08da723321be43dc919b889a10aa8ccc6f10dda1f54295856f1b32465e1e28596a32b16842955193885a082c8c0c7bb0f7e1dc28bfc1c502992af62ef8abd0a5d45c640f876aa2df36841f08d5ea2d709548b1c52b22d6082a890c6ef0dd60cd4193826f0c7d2af637686eb0bbe1a5426182bd09561bc48b88abd1a5615dc8908d3722c2165a890cd2b0aee12ac29587d322ea1bdc1d887a522420d0c1a3835f188310dc0014abd8bbe130c37686eb0d2a0af4255917122c60a6c8bf918118822af42ef84c30dda1bac34a82bd095645c48b1829b22de45fa8c8c5ed231f17bc597516f84560a6c09f816902962b1e3a68ac38dea1dac1054abd8bbe130c37686eb0d2a0af48b784ab22e2458c2bd851b0a4a050c14d917f23020f641978335064e090c620826f0de21bb455e8ac30afe2b1a620c25318814636121813ea2df1bbc376916ea31708148c4c14d230f44943b55185840e1dac37a874d0295460e1298cc2a3031bbc3768335065e06c40a0916f048545fe2b7917722da33ea8bec255041545ee3ea852aa2c71bc437691631ad616640d98ceea2c71bc43768577229a0ec42cb8cf718c6146c19d832f0362458a8bcd16b0a5545de37786ed066a0cbc11f8606a2e30a6c37886ed1ade34ec8b88d950b3206cc67c51758ae645328b9d1290f4945c62b986ef0dda45b46cf916f88ae18128b6c22f0a5608248b5c7d522d31fa43b75167802e020a8b2c075000a018a8b1c0fb007545861d8914ca2bf14c46d0515d8c2e2ae28adc61722b318545d951578dde1bb411c8606a2ab451c1d151538a560f843eb91518746453e3df87a8a29b451c1d0514b801a000a8a4c6f10dde1bac5218a3d0b4e27da8a3d1310f4945161a99143a26a1e8a8a0c6ef0dd611ec31e513f8de21bac5558aaf0b4a0e8a89ec25b029544ee0028002a27314ac1a991378fa244d640f8790a26733646b784b51af944c637b912f8fa614aa531c6ef0dda298c54b85eb153144b65d585a7174944ae23f863ca25320143e95127804a01d41ec5125903e1d32891c3e106a52b9e37886ef0a8e151457351219a7634ac694857707c20e8a88fc6ef0dda1bac320820d0c0d44760d88c50a2370ce419a814f0319) (q (ReplayFast.packedGroup 6 0x5a42ad85d50c0e14bc09c823f011608a414d8cf30a6a14c419c8335065e0c9c6718cfd19f24a4437a8cfe8ab71bac2ad86f10dda166419a832f25624abc56446f5829615d43a687510dea1be440e88070d06187c95bc4ab08be1122958c6eb0dde2cc457e84910de21bb42cb8599255215ec59986e10bd60b3c1408657101e1bfc41486b509ca24cc0198c6a8ab71bc437685970b321bac3778b3116660cd495b92b10ab614bc2f1922f159217ac95cc6f10dda16640db8c6aa5631bac37886ed0b32165c95b92a90dde2cc459983351b1a17ac564922f01164ac295bc6ef0dda175495ac33f0c094ace2f58cfaa5631bc43768339066a166409c81910036000a954c6eb0de22cb43778b310a822bf437692a90b2e0f5c19f86ed0dd62ccc3778b31162a17a463552af82720922956c03325414aae37786ed06720cd429786070a7604e40c652a98de21bb42cb85990dd62cb43778b310a822bf42a18a0b066a0cbc19f86050c1a175c09c823ea54f364c6b484b31aed4a96905880ea547148419d8335017d4a8628d833b065e03fa94fc0ff12654a761978327040a0b0a948c5df25214a6e2f082bf010e08a294cc5770a554a5e6b183e11b49455e2eb9156a52b03940015293a33a0532948c6ed0dd61a4c2638204a51f001461451db8eaa476c1a8528d84a62b1a945c08900054a2637886ed0b2d4a1e3758528a50b157c334526583ea04e4932528383ea04e40c5491da5060b2c163891ca50724641698942a5031b9c24484fb0a2949fe24486e704fa0bc430a831d0caa49443c2527d864e048a06cc0d9000549ee2ee826ea4f304cc07d5277881e0d0a93ac5dd045149ce28a86d1248a1f02938c13301b603ea937c14f03b149b624f845ca4d7127c1a3525b8bb209ca8d9c4112365173e37885cea36749a492d91b3093e14a2934c4e709d20d1a3c1c7830639499e2dd85b4a4b7104492d8528a4cb062c0c8853502cd491e923831ca4c705440ec52618272064292fc1390329004632080110c7e176c001835d08fd49762e8863ea4b70df41fb525986b2000a92bc1ef03291906320852d0c8949562ec863ca4a71c1c3e65171829e09ba390d1710e4149463808810a49f145439e882b0f85493618e81a10f06492e4158760a49304cc27b803301f91f2638287c90a291ec616984e10b0a06a41dd87630f961ec2923c781248b20dc41a5243903e1c82920d051096a411a91fc18f001e0e4a91ec8050e6948ee0e8819ca4730adc0ce4c498ac619a2623cc49188e0cf291bc2fd033933fe67f8d01067948d609a92270a420cf2919c5d90a5d48c62e9852ea45f04e416f8240a45b0b7c0fa833c817b04d405e411d82620472915c00f000533c66788720a45314ec2975227826a0302912c13106020472385c70b103e1e8a008c5390a6e0044001522399e21d32910c4250f6d20963df8824a43f44943d1521d80961d3c90dc8050e1948660df9210a42f119c2308514a42b11ec2245213906e1de2908c2bd0339483e2999054876f0e5c1db520d8dc61b52905c82b0e79482637485c3240f0c743fa87f70f0d48163db9203900a2082900c37f06d147fe0d88034a3fb177429751fb88561eec2fb86fb10011f7e40d87dea3f30f1c01b46f38de61f7c2c351f7a33a05228fac7d10a551c8e3f48722a3e70cec19380e1024147c637886ed0dd62aec55a857f151d47be28d808b010e133a509c4b7238d2846292833b067200c4040467f8dda1bac8f786750cf619fc5f34a0d8de21bbc5098a0d0a822842890c5db224147be37686eb23de2d6c3398b66a3df19e43368b58a3db022c00151d1a3a20d3a8f5c7bf0f2d1bf63aa842d0dfa1ef28f4c00500c1479e0018005031d472637886ef239147961d191e3a2860d3a8f0c6fd0ea9477e3aa91dd86a6476e37e87988e67040c06a804b0e66476640f870aa3af05a409e8cfc98a30f8c6284ac7958e05328c4c255231245f28eac6f10dde15942b3837302d20d3c8e9c14923a31e5c3df8752a39f0dcc1a14ac395861e428e6c6f10dde15142a38b28a39747041a951c98a8a151c5e851c788d247161a9842d23831e44678c81f0f6931462b99154884b20143d242058dda1bac10286970d2614b42e985d90bbe178414d8c51084a34bc6c1917d0ede1be43ea86f7164e35ea37bd11d19e1109614d8c51084a1edc3dc87bb0dee1be437d87a50faa1dc459391c522fa34dc37886ed0b2e46841d891c11a5615dc1d051c59b32447467e4b278ade14aa212c29b18a210945938d3d04aa369a593cb2704aa33748e28d73234236642b7916ca38b12d48cd4b278dde1bac6a08b27238210b430a861717c92c9e8d083af1a6e0f6c2b7852b0fa21bd43f28a7b0c2e11a42db8d29038a0fcc63e4a7b889a10a2212c29b18a20c9c0a1833504e229ec212842d08522c9c8d0844d1a7a46bc6cb4b27a3822c9c6b884b519b5470669584b519992c9e37886ed04161dac37a88030c3e18742f491630b422caa53dc6ef0dda35046d38cdd14f635cc25a8b2323722c9253dd1a1235e3662212c32f0536050c28d833b14f646841d683af078e03f45938425199a335c8d7c56f22c52c9e37786eb1646184459344258de21bbc19c8327084a46bc3088b291262169c0648a77133a01740ec51af8dd6148428d8b0f88ba2c5253dc29b0de2) (ReplayFast.packedGroup 6 0x179c07f894d0df2287c2b68285038f1bac3768b99065e146c19d80ff129a0b54272812b0eb6220437886eb172a10340f486ed17321b8419c832702de1d5c3ac86ff0e0220a438b87850fe61ad4038831d0b8600fc0e381d923e11d6e37886eb172a07a43778b970dc2149419d8339010a00740b788d30eb6125438188150cad1be637586f915a6317c94486ed17321bc45ca852506760ce409c8189149e02144994b318de21bbc29a81770acd1be662f92890dde1bac5cb86ed17321bc419a8327045617ac37c8d9722ae181c69b852d0ba2159c6cc8177157b479c68a46f98dde1bac3768b990456317c3788b950a4a0cec19c8335064e15f463591570c0e14b42e885d50ace15940c48177010a09c444081e5025e07ac295822b0dda1bbc30686eb0de22e545cc8581149e0b3c5cb85210faa1be43dc8b3104062cf40c991f124fe2af45c74b31889635045988d2ea3cf09c48b9c25503c931ae37786eb172e1bb45cc85eb18d52cc630a8428965b1dbc10447cf8f9e14aa58ac52b22e60e7a581c08908b92bf637786eb172e1bb45cc8335065e179c2f5824915a52b2638187f49493002c0414a0b866a0cbc124493381e2067c2c0803d18c5233e00580028ab70ce419a91e683cb1bc437786ed0dd61b845998b2d16622c5457e8409092215042ad8a4903ca16042e288778fe61c043cd83788ab71bac95886f1165a1bbc5988b1515fa15042ad86ed16660cd419792d10bd62b2443b8b030afe362412486f10dde04e42b648778dd61bbc59892a3119e0a1c0968b1515fa12443788b2d0812282c0198031126621dc0f592cb0e2a1c5c38c86ff0e021c0c39e872d0f0e1f1c96180b894171bac3778b310dda2ccc96885eb15924a8c46782870de22cb458a8afd0a821244204855b06720cbc0de813906f2282c3d081e925a705bc383875ea5a31bac3778b312546233c14386f1165a2c5457e92cf8a82124420486e12593195c3cec8150e061e741bc52bd831204f2958c6eb0de22cb43778b31162a2bf42a0849108121bb459986e10a420cec19a85e7256229240f285810b8a1fcc3808811259e195a958d2c90dde1bb43788b150aca14b4303856d0bce156c3758339065e04e40de92bd0dd61bc459686ef16622c5457e85410922102437082870cae204438092b1025a1c5c499802d10ee07ac03952b18dd61bc459686ef16622c5457e854109221bb459986e1257e4ac42bf887700622c0a964c6eb0de22cb43768b330ab61bbc5988b1515fa15046c4857f1606160452485e70922148419d8335259200c4019887712664ac4967c287259d4b2637586f1165a1bbc5988b1515fa15043768b330ab636242c08a490a42146c19d8339066a0cbc0de80ff12664b24967c0bf119d4b2637586f1165a1bbc5988b1515fa150424886e1050e024432b8ac9102a04e43818a0b0eb607a40b752c7836200e2958c6ed0dd62ccc16a84e50de22cb420681eb025e1bbc59886e10676195c40788110dfe1c0439e87170f8a03e40378515018a042c01f927d134130c62dd8d9e962b156c37586ef16621bc459686ed16660ce419a92b10a7e150c5058b15185206442c0857f14922c0c09c833f159218342f58c30962b1bac3788b2d0dde2cc4958854314161bb459992c70042007c4678877025a103458a8b0309c215fc0398715258b1bfc3d683ba962b1bac3788b2d0dde2cc495885431416007c43b8021119e4b2496392c5067e2c52966c1390c192c5637686eb16661bbc5988b150bd2156c3788b2d06720cbc6318c6b0b021834524813903794b1637586f1165a10343778b31092a04b43768b3300e61c5438b87190dfe1c04381873d0ec21cb43c387c701724b0c49980331492160416981a4a5871bb43758b330dc20cec19384e505aa145407c831d0226031409089a0a5634ac496292c2a5631bac3778b310a420cec19a828725924ac2961c6eb0dde2cc458a848d0dda2ccc2f486f1165a4b0c2bf8b030b0229242ad86e106720cbc32b88110e021c5c9668c270dea30c443b81eb0c1a1814965852d037a04e42b352cd8dd61bbc5988b15091a1bb459985e90dc2195c40a87030eb6204438087170de22cb4961857f16061604524855b06720cbc96392cb037a0e446c6816f0c1a04e450552cb806221dc09792c0a587156c96152c9850a0a1c5058021119d4b1e0f481eb1416007c43b52c58ab61bac3788b2d0dda2ccc19f8b030afe4b0e61483911b114b0620680728ab71bac3778b310de21bb42cb855b091a124458a833f15f94aa625c8d64961f07ac20685c48fe30b3c35a455b8ab61bc437685970b321bac28d833b065e2c3c3f88933006603fa3f8d2a90af61bac3778b310de22cb43768b330dc2148419d833509ca0b5435a92bf10520c6414282870dfe282c46787f101861714010840915f92c3e37586ef16621bb459985210a36179c2f48b0ea57f0b5427286570d6a4aee407929f905620a22adc6f10dda165c2cc92a90af61bac3778b31165a2ccc370851b06760cbc2ad8a0b050a07a495d92bf0cae203c40886ff0e0220a43f985c50a1a103435a887705aa00c494f52bf8dd61bbc5988495257b4a8c46752bb8dda1bac3778b3116660cd419785e70bd62b2488e8248a563030c46746f58a4a0cec19c80310109156e37886ed0b324aa43778335065e))) (q (ReplayFast.packedGroup 6 0x224c2c292df0a4a4b741fd85850dd61bc444986ef17d64a8c4788495025a1bb45f686e117624ba455a804503be3234640806f07ce0f8438c8c830e060f1c3e3801909c21452974c339064e498a96fc0010de21bac377833b06720cd4193800d001e04940c789e70a664b7c2b28bd524b2029c5d8804318e9161637586f11126000495188f1025a29040f392e90b0a4bac380871700e601ac201803f1762496496e52eb83ce1bac37786f117d60a1c24a812d0dc21494290872d0eb2204405c92eb072614fc0b686550286183c97152eb80021bc4375833b064e49640068bb11812049402189e6a5d31bac37888931482079c95188f100021bbc5f58287092a04b43768bed0dc2148428d833b066a0cbc19380050012001c015812513ce4ba403987170e021cb440880b925c6029c052860f17aa0794329847f04de17a42f58bc515d60cfc217820d006e03bc07d52e98dd61bc4292840307f62ec2973c72d10261c5a972c5250a420ce419a818f07261612971c6f10dd6148419a8327090609dc970cbd50152079296fc6f10dd6149419d833906c600245d880831126010c60452dd8dd61bc429283390676020c4498403080e2ec400c92db878e0fda3bac8370ee9493e09580c909fe493c07c52d98f961cc296bcd511ad20f846c547f18bd61fc2527cd3d1a3a0cd41938a4f197d4b5668e8cbf066a0c9c13b8da715fb096c0f24a4f84de2bf250ec6f10dd628742a08a4e943b1bc43758a1d170d498619c833524c14b462a18c26a597145439688130f894b1e3818718a5871d1408b52c187c22eca958c8370e89499630f92358ed6200e40f8802a3070a7c8b14b978dde1bb437585d10c7a18fc303845f049608ac5cac4292302081a5c8ccb71a6e0cd419382731b322e3e12b81e49383148424089c1054d2e3637786eb0a6e18fa55ec335064e09ba547c339065e00dc0de49c18de21bbc37589c08b0735546bd84691b31071e37886ed0dd6071c2c18bec94c334dc6cc8335064e2af2527c547148128762a18a1c949323cc30a88e49383234c2bf8beb129b18545ea48d38dde1bb43758bef0c2a2f6a2c1c58314c1071e37886eb038d220619c8335065e0c9c00392348b0b1bc4377856d0dd62fac5208b870a8e309a153cd41230634820e3c57f0b0a297200cc019171a179c153853f038e1bbc3758b970de22e5437089c12546234c09684950cae20443808717129a29244408a1f83d64b024a6c2a70de21bbc19a83270ace14d42988277065e0cd40e38b8d0dde0a9c37686f10ace14b4303823f0dd62e5450f81e9172e14fc2f380190dc2270495188d3092a195c40887010f0a04b40008b9917221604527851b06760794114819305762a3c07d82f1129a0b5418e49c1854e2e340e386eb0de21bb43778b970a420cec19a832f064e000c93285670a5a14cc2988607047e083c951808701160794469812108fe27045c780a524ff18546615265838e1bac3788b950dda2e645c88581149e000c1538b8d065e0ce43ab86ef0a4a146c19d833524fe175c043860701f6083c01b83430722020c0c581d324c949fe1538b8d038e1bac376832f0dde2e5c2908335047e181c2e885d506860dfc23e8b8f247e079430a8cfca47f0cd4193827295a70b0c0ce4019838e1bac3778b97066a0cbc142828104fa287c56981e50032000c107823e971b48fc0e386eb0a42146c19a832f04924a8c22e8ad311a602645c6523fa47e071c375832f0a360cec19a85e301164a8c12488d315a6089c15d80fb01222532524c52506760ce419a80151492062a00cc6ef0dd62e5c2908335050e234c00c9226a47f1bac3768b99038e1bbc5cb8335065e09049598ad2985335c42598da897234a240e38cf696d30e441a14b3d8de21bbc29a817f0acd2bf612981e48eaf1bac94486f1172a1bb45cc832f0672071c0de87568e0f1c1c38e4933800a309a153c6ef0dd62e5c3788b95054e287c2a181c719e50a9e0e386ef0dd62e5c3788b9512660ce419a8191031a001c1538b690a8233ca153d289065e0ce40e381bd0dd6000c57e86ef172e1bb45cc86f1172a1b8428d833b066a0c9c00f8021110200dc469812f03d610340398495050e1c4c38b87090e021de440886530c1e03ec062808701b2036c11f8273167a2e4456981e50596080c33b82a69267071c94486eb0dde2e5c3768b990de22e5419c8335149e16046c485410a862da450f8191003e24cc4a680392541071e614813d0362071a1a5c34b18d744dc2954c2986861bac614801f18d62202614c1c70dd6148419d833518d62204614894d007604e491f8ad29853071c94486eb0dda2e643788b95005a293c2c08c2898d701a496381c78dde1bac5cb86f1172a148428d833b066a0cbc0e385410a862da450f8c6b02722b4c07f894d24fe48fe061923ea4ff008491fc09111a547c6292852106720cd400d923ea3cf003c0c74c6b8dd61bc45ca92890dda2e643abca4f0b02318a37cc52506760ce400f8084838f1bac28d833b065e071c37c80ff1299071e3ab8c5f16621bac94486ef172e1bb45cc86f10a42146c2b681c70bd22e3422e8391182a30a4948869f187120a637686eb1a6e341434f8d450d2a1d6e1608204838f317c37886ef0dd62e5c50f82850ada2cc40e3475798be2cc437586ef172e1bc428d833b065e) (q (ReplayFast.packedGroup 6 0x452036c6ed0dd61bc45f686ef17d6068457585eb059e013437080d900062d8406d8be109b219dc358406b8dda1bac37886ef03422bac2c289e7009a4a8c4788335064e029c0528bd503ca01ac1398633012225940ed80030112181c03641db8a360cec19780fa80d71bc437592a311e216144f380a717aa01ac0268521148247b424041a18dd61bc402692a311e2076c0358a410342455c001808b041e0f9c3bc81e48343076c37586f10b0a279c02692a311e22ad4001820f034232fa55ac1db0dd61bc402686ed17da1bbc5f585210a3617a45e291ed08b9297666a864b19b9290637786eb0a7209ac4a6c5dd0c7d076e0ed8335065e08fc39ec1b10279076e37586f10b0a279c95188f1066a0cbc11f8243027229740ed81e5014a1cf43b0877911271bbc375925c8ef31bac37786f117d61484661848112991d8637786ed08ae1754302473d8dd61bc42c289e7254623c40f280a500d61bbc5f586ed0a4214b429d85390c0a115c23e927f17a9076e37686eb0de22fb4169858513ce01ac3778beb254623c4143812d0dc2053c55a82f703b64932396c31d01721e14381c8130e591616026858500061c0619d8327010e04822c2c335064e1614139804d00061bac378832706760484062860f0dde2fac95188f1050e125409686ed17da1b8406b808912ca01b427282d50bce03e495286528b0b01ac37586f1254623c437785850a7218fc2e885db00db1bac37885210a360cd4197824308ba01b22c2c1e5009a161400146ff8122259237dc7850639161637586ef0de22fac290833b064e161430a8bd50902022409045858dd61bc495188f10a420a840448cc309021612150c33b064e048206bc51b06760cbc06b80fa80d7013437586f1254623c419d8335065e0c9c03580030e021bfc37d82a104851bee37886ef0dda1bac2908335064e455c37d826f0c0a07940548bd5086611fc5c684808dff1bc437786ed0dd62bac37f86ed0dd61bc45f686ef17d617ac28d833b065e1c0a380c6eb0de24a8c478806b009a000c3768bed0dde2fac28d833b065e0f9c57585eb0e021c0e5278091010e03ec4b24701a54601ac37586f111e2013400183e70dde1bb437fc6070df71bc43758521066a0c9c2e885d504ee1204970458581522f521f3c6f10dd60cec19a832f064e08fc150c20f010e079409080a513cd068605281e480db2f1404c8aea80d70ce419381a103b2013403686eb0dde1bc45f592a311e20a1c24a812d06720cd401f8c0d00ea02e44498023004a1cb41c38701031a1c5c0d8806b03c629720d3c5332331068665086eb0de22ad465d81c5054231d2036c04d0dd61bbc3788beb254623c41438495025a1bb45f686e10a42146c19a832f0172000c3988705102e01b429f86570bce17a42f58bc515d611740b5c08b048501b637586ef0de22fac95188f1050e12540968c0d01721cb438087c50e561bfc3b0873d064e0cec036812513ce31d46548ca11966327437586ef0de22fac95188f1092a04b43768bed0dc206c452e82d30342069c0f1816b038e224c5208019003e00bc5c3896506ea139407c810b0a2901b66508ca907ce06fc0368c0c8a07447465b406d807e013437586ef0de22fac95188f1050e125409680750172224c01180250e5a05a41b9870102921c5c3a9806d0df6100c3cb834e87cf1bac3788ab50543303401f86eb0dde1bc45f592a311e20a1c24a812d00ea02e4449872d03be1c0438b806a809b1bac37892a311e20f9c150800d009e01445d8804d195232ec1f08cab033200c41d5404d8dd61bc41f392a311e20a8402689e700a22ec4281804f156a0bdc006800500164b9429f803f0dde2fac1438495025a1b8428d833b066a0cbc19392e3014a183c0f2865504de20343848745022e031407d8965018e2d84048820d15d50a8637586ef0de22fac14384950dc2149419d8339066a0c9c0418009000e005c00a8125143a15b44f38cb3190e4b8c052810f0206183c0f28cd50caa09bc40687090ef2080437686eb0de22fb415d8b6105960a821f3c6eb0de20ce419388930b0a0f9c0028009000e006c5c3840b0e0614fc96181d915694b0e37586f1064e0cec09289e70dde2fac95188f1050e125409686e103be01040398c750e2e4b8c380860f10221952381c6f10dd60f9c00383391126161400d8b8708160cd40c686eb0de24a8c478812d0dda2fb40d88a5d05a6078c0d080730ec220ac38a43e78b0a1bac3788893254623c496f83e70e06302460e86f10dd614941fd8c2d07d22ec2381c0010de21bbc005855b181a4b8c298856487cf161437586f111261bbc5f592a311e20a1c24a812d0dda2fb4370851b06760cd419791f10a7e0f9c01f800b25ba2ec420192eb156a015c4f385030e060c4c0f18a5d25062bac2f580910cae259440680fb0e12031496147038dd61bbc3788beb254623c41438495025a1b8419a832700de1c5c381870105e64ba2975c6eb0dde1bc45f592a311e20a1c24a812d0dc20cd419381df00de1c5c381870105e24ba640881e50caa183c13b52dd87ce002c01f858523e214fc37586f1254623c4449812d00b2016c4f38ab505ee077c03587038dd61bbc3788beb050e125409686ed17da1b8419a87170e321c0438188110f0e195c18e85eb05a62bac9418a5c87cf1bac37892a311e2) (ReplayFast.packedGroup 6 0x12241c8874291e7120c5ed47438dda1bac3a192a311e91d0e37786ed0dd645dc5c544898e8600741bf86ed0dd61bbc19d83350a42030c47a801d0ec211fc47985d70c0e25942448b33041e000a4b2c6ef0dd614c431e48f38a4211fc37786eb12ca1d14407c5d10c791d1637686eb066a0c9c47947438dda1bac377833b066a148406188f5003a1bc419c83270ada159429885330a6a062c8ab8271166619462418488803b1bb437586ef17de0134328801d08e32fb45c5401d8dda1bac3778bef06760cd42908651018623d424a828708e20cbc28d801d01f6179c02686e10a4a0e4c3b0800301ae036c04389e917ce1d0c30785d10a6e194c302863d101e0cfc1aa882b17322ed43d68405076f135c1db465188e20cbc28d833b003a03ec06285e70dda1bac3778bef009a1b8429083350006036404480d701b6021c5b389e917ce02fc3a182ed025213fc47a860f050e1254329880d106e1d1462281151716029c1c0865088e3179c37686eb0dde2fbc02686e1254623d4143925d08e2002437686eb0dde2fbc026852100361d84522847f0a86297a8f8ccb308d635da238c6eb0dda1bbc5f791f10099007637686eb0dde2fbc0268471003a47c690b8b8b23e21cc200ec6ed0dd61bbc5f792a311ea0a1c4b485e7009a1b8400e925d988a2e2a90bc6eb0dda4a8c47a86ef22ef2fbc14385e7259e0132238c6eb0dda179c3778bef009a1b8419d8521066a11c45c58c45050e313605f88f497db150461344718dd61bb45f68aed12d21bbc5f7804d067614942908335003a030c1c988f500da11c401d92610e634b4452244718dda1bac8bb401d8dda1bac3778bef003a0a141438a45004223d200ec3810ec2179c37686eb0dde2fbc02686e10a42007447a84950e62150c522801f112e07ac2068c4d0ca6183c23e8bdb08e22e648bbc33f01262f1a238c12b09c601cc38e87190f1a1fdc3e6872f0a2a11c405c4c4d809a10340f5812b22ed1cc637686eb0dde2fbc00e88f5092a0e043b0812b0bce013437085211aee195c0498811102e2f1c40987cb067e1f143988b990172101427192170ca311fc5ed401d87021d8409585e70dda1bac3778bef009a1b8400e8021112e29140f5840d0a8635dc6a88c4d0ca245de40888130e2e01ca626c6ed0dd61484307846908fa2f6a5f6c6ed0dd625a42f386ef17de0134370822b0502183404888f5188a2e2c19f928917d93116204854109224b225f6c33b066a148406186ed0dde183419f801d004204fc547803d038d23ce13988f294bf35446bb8cb308d62f6a4b3c5d522ed259637786ed0dd6148423f81db1666255e320848891e7122459948f18ba22396298852e91a714941fc47438dda1bac3778bef0a420cd4193848104e62f6c0f286150156330a0e3c6f10dda071c00c406d80da079419a832712ca1c1413985d103b614ba382c08700051bfe1c0834280db2594945806c84fb0aec114406d849623c419d83350a4202fc197851b01fe1bfc2f3804d0dde1bac240806d09121d0c2c0827d12ce1c144ab47438dde1bac52f8a590e0b1854622427d849623c429084810bce1bfc197851b067603fc19a80bf00da12244b280c504f9122637686eb11a631145ed427d825a1b8427282d50d6a20c4382874301f101b602686ef0dda1bac37088bb115223cc47a88e514920b4c272827d0b02122403686b4972f17445cb844b0c0927063e587428eaf35048c98d828dff259437886ef0a420cec19a86ff22ae06cc5f68abd03ca23c453080030112270405f82a709021d5c6268139149249fc92e85330acd49fe1c08028a4bb49740548c0c94931bbc3758a48a4bb013437786eb17b24b445194c4d8dde1bb43068607067e14b41b749c1811227025f6c9650dfe06cc8ab853b17da00640018089189a49362e8852e989b013437686eb0a420cec19a832709022e4405f82730afe07944698bdb11ea31160548cc297db14ec8ab86ef0dda148419a83270ec214bc2e8848104e60dbc0b2833f25991bfe19786ef0dda148419a86ff188a14ec29785d50ba2175c11f8bed0c19311619a8327188a175c04382bb0a5e08a429b8276988b1bbc3768521066a0cbc55e823f11e21834303852d0baa2fb619f8b5b89020dba4b2c6ef0dda0cbc19380fd12ca0b0c2eb86070426000a4b2c5d30a5e081429d8c4c854316ec68a40fd8a360cbc19d80fd0dd631045f682a1188a25164b2895f128a0334489496592ca26d40648b5aa40f33642dd8cd498831bb437585d30d292fb628d84cf0baa1bbc3768c410c092fae8f7800297c30fcc1d74bd5819a337a5e2c6ed0dd61a5a5d8c6ed0dd6146c26884cd0bbe1a525c6c52106762e1e19a80bf00492d8637886ed0b312bae2a18285156b481c2e24a178702009a4f3c04d0dde1bac5b28543142d259606580c713c123c62e88b8c8dff0ce419786fe8ef30fe41b643e79a22363c12a8d32809b1bc4375851b06760cbc02683e701fe2592384c3810049071e2cf81c718c51bfe94481bc8b0b076c0af43e78dd61bc4951808f11e1076e19a832704de14e413941a185aa1394358806da576194a02cc05924f901ae30a81e4809b1bac37892a311e2068457586ff00d61bac378858513ce013495188f1025a146c19d832f01f6031406c806d00062d8441380db05da1c245f0874509fe)))) (q (q (ReplayFast.packedGroup 6 0x1bb41eb859692cb2a0c5b985a716d9016619d80588bf717ec297495783ee0202499c5770b6a0e7c47ad14f0fd523ce53b915d154d225e2d985430c35220620b84e90a51204637485c28feb107c04047a18c0613c4360479d8dda0a542ff866481ff04cc07f475f8bba1d1604584488e3b0b5435947198bb22392238c499082214a207bc331064214ec0ec40c3881e00cc1ec4021893a02fa00ec5d90d290046008801d0dda1bac19a832f0186000c002800b0042090c5278aed045e3062010c335002200140058021034e1bc4377832701ee092c13b85310bba159c2b2896502d20dcc22f8c1d182a10168ed814a81ef1bac376833b066a00442908005018223d401081a70dde2ccc4ab86ef0dd6148423f84830bc614c431f40c38002008437686eb0676148419a80f70722030c47a8405178e024c38c8968880b0074290851b08ba10e4045843312ca1d1207bc021003a1bb437586f10dde0cec290851b066a0d142b2845d0a62022c21987451899008600e86ed0dd61bbc5f7804d06761494290851b066a0cbc07b8405178e11c42a08543171629141c9801b0042000c47a809901262bb44b48243010e03ea238c6eb0dda10145e386ef17de00746c685ed15da03dc00885250a420cd4197844d048635dc1a2808b0813000c0028392880b004420284091266000a204c01d1b1a1bb437585210a360cd4197845d01161022202c0f7002200fc00e86ed0dd61bbc5f7804d0a4a148428d85410a862e2c5228393067e006c00f84711732000c44b8405025e01c438e878d0f9a1174219843717b62f9c26b928081ef004400680030ebe03dc00e85210a36022c8d4475f81ee0044006801d0a42146c1a280031606013437686eb0dde2fbc5c585410022003419a832f064e1d7c94e82c31a2214ec0e9852f24b6059a3afccd51a66004437686eb16ce0a7c6c982051a221cc60e9819c81ef004400683810e6203dc001465197622f1207bc01d0dda1bac19d85210a360cd41978651011202fc121845d01ee23d2328c01d0dda1bac19d85210a360cd419780c301f6090c32888f48e631bac376801d0676148428d832f0e62022c04392a308ba03ec47a8bc7012625a2398d14b002110261218d33045e2bb20d3c6f10dde069a009c5370e610046009840906fe102400880130dda1bac3778bef009a0ce419a8cf30a8629141c081908813004437686eb0dde2fbc0268b8b0a8233cc37780130de21d7a0b5cc91190e192c64940118026004400e86ed0dd60cec29285210a360ce419a832f0812225c0418081070205aa3afc5330ac905ae1a2834308ba00c4001816b02811026009840907020cec2048069002214845c3440988123012398c5db2281102637686eb08122e2c19d83350a42030c47a8069002600443778bef009a1c641bf875f0e61102637586ed06760cd429080c311ea1bbc5f7871b0099004e0098c09183a1024616471b892a10340f5812f0a8201cc1bc871d0f1a1e8238cc01d0dda1bac19d85210a360cd419780c301f623d40018089010e49b412180f7978e0264576401380221bb437586ef17de013419d85210a360cbc19380130a82150c5c58a4508e2008400f88f5112e04b41438495081a01cc38d871d0e321f2c3c687f70f121f3439780b9024a27a40538bdb08fe03dc3af928b01f51d7e00e86ed0dd60cd41978969012602445e38aed067e092409c803c81ef1bb43758327067604944f486e10a360cbc61e80ff021e04444b4831d01ee1452328c96901222bb2009c0130722004c238804d0dda1bac370833b0a4a0ce46438d51081219442e1840d0802101444b8bb517324b6c0404651802611c437686eb0dde2fbc3fa87fb0fee1e343af865111ea00845228285850a05ba328c72f102a2fdc6a886ed0dd61bbc5f786e10a420a1c24a86550172183c23988f288e3013437686eb03d207ac522801f112d102637686eb0a4a0fa43ce40138dda1bac5c5833b064e04944f492a311ea004c2048cb280271bc4377856d03121bac37692a311ea0c9c19d812513d22e2c2048c9c80231bb437586ef17de013419d8525064e00445c5854108e2002409289e90ca2321c659840911ea004c44b80430f3b0fec5da44098dda1bac3778bef092201342a084090dc2148414380a717b6120c307879d0ca9194637686eb064e11c400380090a4a0ce43f9889707f6076432844718dda1bac19d852506720c9c041889708e2003c09289e9181201040ec8aba88e311c437586ed0a4a0ce419d8083112e004437886ef064e15b41fd92630ca31bb43758bb5009a2aec2d4865088e31bac376804d0dde2fbc238801194be0042328c6ed0dd62ed455d80451919004637686eb176a0044028889706760c9c09289e900863232244c7cb0e35014619d85250672459a008c0010dda1bac02686ef0a420ce419385a9157607644408159000e003c47a8b330022194200ec6ed0dd61bbc5f7804d0dc2179c00e853f09124a8c47a812d050e125432b881110261c5c02887f3143e225a52fc52506b20fea3f9c6f10dde0cec29283390106005c00a856c80a31bb437586ef17de179c24492a311ea0a1c00e853f0dc2125432b881110261fcc38b812d009a00fc0378897009e014455d8bb503c210042d485c280df07ac206806e8e870cec2928339010a00140404489803a) (q (ReplayFast.packedGroup 6 0xcd419782531966326414f8503141a10f42198605048632fc59cc22f159e19bc5664a0d8dde156c2048a0d166e15142a18b388a0732cc19c8335009a279c2dd850303194c7e6a28253198d4c76197832705862bcc6928d05199615d48c14af383ca117c0ce81bf0de21bb40a687530f7e1e5c1a9835107b60f842d2837315e62cac3388d931aea28041d7843d0ab54c6e6d28d191a76336465d829f2519282698086f10dda148419a832704e24c3c504847d26320a9c97281e5163a2c6498d86c90b4a169c6228d24a6370c9c19a827103ca4c3c290847d263236b46908d411b064c540f286f10dde1bb40df85a7033a2cac594829b231b19bc8c65319864e0cd413886ed1b4a34646d08d3b1afa095423481e5163a19c4988c66f2325476e6868ccb0d9211a425b8bce94134c3c193833504e214942908a09037e4c440448483054e4b7c0f283f526264c5c36491db1ae94c5e193833504e20a9c0f286ed1b4a346469d8a73163a4c563388ac6a6270c9c19a8271054e07943768dad1b4234846a08d7307c24bfc3388b0ca62328240df8327066a09c49849311054e0ce419a832f064e07943648d25029a1d543bf87d9164e367488e8cfea6230a9c57f530f864e0cd41388d591ac6357c68491731a514c363c9930b8aea1b2440287e70b6d2bfe6d68d211a822bfc66e53099b4a34646d08d3b19b2095457fc29f158d2826193833504e214b4292852106720cbc0cc819d0586022424182a725be11241fa80e301ba01940338743000a06c4018818b08022824575ca731ab1282629283f503ca1bc48d391c30c222822539cda108e632ea200c1e50de21bbc37686e1163a2c145398b1b163226644968aff140a100417c81e102520b542bf8aeaa5df4b949778d5ea5cb4ba497253018a4a0ce41938c7b03b20fec9805307a54a1902982c4ab09660ebc64152ff8de24bfa980c19d0536323463e81db26014c0e5d98a970b4e2eb2479c6f10dd623cc54853018de231d412992ff958e470c0f252dda5ba325a97ec1bf25254bee3388b2ea5f306fc56352f783b611fc32052f5960a4bce3098b9ea5e31bc43778bd10c262c62588c5210a3611743778d8b1ab235f46cf92e9089a192c5db49cd8a42146c22e833b066a02fc23e8d5f1b06330c6d3844d08d6273458880a511ad4bbe6a692ed88da32a2975ca1d13e2169c51652e988d211cc6574a2d8de228b28b7c61323252826537916f1ae50a9e5048ca1054e095c6824b37943a1bc43778bdb0ce228345ae8547166d2f6e37886ef0dda2f6a5c4c6f10dda05142d38a3f0cde28d2521cb89143a19bc3648a4314614b966c1846b19854b268f5835296ef148424186f11b4a358c6c98dad198e11cc9648a2d945a47245bb4b89a5ca28743648a439b06330c2358d5e943b1bbc375804d143a290c2a28b88a5cb1bc496886c91abe360c21687b5103e1e441a983510b4a472451652058d06481421652e38dde35646c58da11afa280423492d10c2628bc8e48b78a5c332842358d0ca29305343a987550f7e1dfc3cb87ed069e16d42a08545229127c637886ef13e12a1e5448a8715612a262a18545151127ce37686eb13f627e433789f293eb2ac44fa8a878a8e2a1a96fc52d098a112296ec327066a09c46468c7b192631f48b9c6c922e54b6e8ae8d8ea5a31bbc375804d17b2150c51952cf9b5a358c37885210906331c239825716314b361d28596a31b46e48c652c98de21bb42dd91971b3927c655389f10a862a92961c43d2577076c320467b8a6e14b437786eb0a42190433d8228a54b092c8b1528188be44e233dc08b08fd19d633a867b002146262348afba35a10b2500c6f10dde28048e68af90a862bea37ecdad1a8a361c12a84690dfa0532504c2a704aa096c6524a079b5a46246a243e79a220f9c5638d3294031bc43778a07141215045005263a33a052a930cb19140a150c58d525d9ae6352437585211956120c2398aa89433288c51285411431290e37786eb143a290a92dc33b0a420cd46168005017e00a290bc25322c5477e36485b6a3b74a5c6a291779ac614842418cc708e6095c58246158dde1bac30a4a838de21bbc54b8a950a822a0a8b3c473196528c63768a3123922dea8aecd8b196634cc5c7c6c9171d450629084830de21bac6d28dad1ac64a5c663847311e72e8c2d38b9c8c2b23cc30a86130c2229ca30ac6eb0dde23cc0f28615155144de40f87e4989b0cd4193827107ce0792622d1df029930762a08a2e982b09546974c059b4e1d846c14bcd979a19c45e74bf78a5a2e6619a832717312fbe3ec852a97db185c3414be788be0d4a5edcbe9147e151c5c244098a4a14842044bc79a2a366412a8d3695eb1bb40f28af10cde2bd25dac67d0cee00425d8c52d066a0c9c0438b9984ee08a25c5cb4517562e1e3388ba8968f36541f08d54968b1bb43758b41168e19bc5a249838dd600445578677150121c62d288710086260a5b9c5250a760fd25b3c3b11629296e525867114b516a62d785a900992cce66c84b91b49260668c8175185921be4c0885f008e21ba4c0c043008a2602581c6eb06720c9c6468c77192e0f8425c8c810a7614dc0ec8c930d922bb602685a9155d2aee37886eb1396271c2d3897c94bf0f9458a4a4f8a822e9a522c4b9143f15e48a649e98a5644dc1a749698de2) (ReplayFast.packedGroup 6 0x1fb40e3881d165b0f846b2846b1955207633f86ed0b6e2d145da8b86838f35f42358cba809f1bc43758bcd22662ed45a98b4d0b4a2cfa016c6eb0a42207423e802d010e47bc0e3804f037e0cd4193802d04ee1c048f780870a42207423e852d0dde1bb498092e5165a0ebc1ed92d519ba360c4e684b70c0e084c5e652d588024a0e9868352a3b720143f34b2d805a207497291ef010e148423e852507ea2cb46d08d7319ba360c1f08bf7896a2e6a596c02d00021c0429283f500c220749728087260247bc290847d0dd62cb45e69133176a1b245a94b2d903a148423e802d010e47bc98088e125ca013c0df853d0de21bbc3768339066a064c109859902822cb403a818b0ada0dcc1a887910f2e207c3df87d10ea6053412d8cbb164e32da027c335064e00b413b870123de021c0008521103a11f429686ef0dda1bac2928199033a019c02f821307ea181c1d689cd00622cb46ac804f1ac52ee636484b708da2f3a596c5210a3614b437686ef0c0e117423e86eb2602319c97286c900224b545dc85ef15bd2c5e12d846d162d00b601682bb17ed00b6290881d08fa1bac28d84cf005a071e6ac8d631abe013e6a68ccf0d9212dc9768bce805b146c40e84cf005a013c1d7805980b6000a027c81d005a4c0428d84cf0a4211f437886ed0676149419783f500b22fdc0c98599038e000c02780fb0069071e292851b07b2319c36481c680b336846b98d8307c212cc9728b9a805b20740ce829b057600b46ac8d631abe353466785750d9212dc596402d903a067415d851b099e0664290847d260200b41d783db00b2238420086c9000614b43758335064e001413b92e5044a18540f292831467051451948e18dd6476c68c44019afa284c66c4059875e0cec2908335064e33746c184b70006001402c827725ca330c06089d3162e0294470402d8a4211f4296833b0a4a0cd419383f5225a000c002827702424b94112861500ca4a0c3a1802d0dea10049908d190b5223ca990c14504b628842d48cbaa25b1bc43758da11ae6360c1f084b322594c0628d84cf1b5a361c6d2846917320ebc1ed83530f22207c3e88b27234236725cccb99252e35d251bc545146d31ce6868a1319952e666d68d8719be35d425a91c6903b14b428d808b26021114224881d17320aec0c98c7309a14a3e2ba86c9165931ce37886ed0b3214f43778339066a000c002805b07560cfc2b6818b22ae0f1c6338c7318de1b2400892d50d3e4a3a98ec1e50b4a2c625ccc52d01162e6240ec08b066a0c9c001881d04ee32a46ac8d631abe342412d86c903c92076296808b2602112428d819d0576134414d81990a7a12ac22286f10dde0cd41978327000a09dc11292830ada0dcc19f8761075609241ed81b1069e1e4440f881d18e6319c2ba8c6f26371b2434153018a42120a898ccd51ad2338e2bc84b907453276281852506720c9c64b8c7b1902327429881d9191a0fec643819d057631dc89884ab19c60a6c64685750a62321c37886ef0dd61904125852b0fa21f4c40f88050f221d34410814d02961a0c2d485a7069e4bde2a38baca2631bc437583af19060f8425c912da25a2a4a671c45f033a0a6c2ba86f10dde12ac29587d10fa6207c40287910e9a20841a983510d0616a42d28ab10a8e05225e6c6ed0dd62f345a54c9d8a06325c6498c810dd6149419c832703b232341fd819d0aea1b2414d8c9d075e320c1f08bab057612e463b4c9d89562cb63418a09a2622082281d3011412140c4144af3a306333a573c5750a552b462ba9138950f35f46ca842d0ae246b2511cd2506720cd40b4818d029244743aa8d9d0efe27fe2b78bee92cf1bc43778b7f17ba151c51a48298dde1bac29092f68a0714c42818d091aa234a4414808903b6156c2048a0104a632a2414cd631a52342419783270586333c0ce829f037e4a3465445038a6214b437886ef0dda1bac28180890ab610240ed8641199a2bcc95d8575105234446828a2312ce0a6c4ff8bdb13ea064c2cc8d150d3e14ac68e87d50c0e1fa41158b2c93eb1bc437789f493ff16ec68a911d19c5259e2ad84091a22287468286ed066a0cbc5068b37040619c42dd8d15223a259c1208ad115ce27fa511c57508be16a489c4829a5760224204855b0a5a1bc43768a871a6628745118c9d263a064c2cc8d370b762f6c414931b1a794c7637886ef264227d264ed321166d2a1e95d80890812156c37886ed04a632cc50e8a23193a2a1c0c98599196e16ec5ed869f197e4c6e09e8966950f1bc4377931b098a2a1c4f9531b8a4a0fd465583e1150532762ad840904a632cc59b85bb196e447464e4a238de214942d48b89028a169c26283f514454aee68c8d3b04a632ea579c45f140234446c58d3315e60a6c563820b0b5247768ee8772999b34946c9931f1401140e37786eb0a064aea59cc29f19a9140e1978327058606740df85310a5a1bbc37686eb0676146c19a863b02424c6c98e85031a4a34446828ccb053e283421e843301f618144a28d1d04862ce2281c3270676048419782c30de21bb498f85031a663334990932316be2834337843d16a94c8e37886ed176a19c45ef843d0ab610245ed53218b7634dc88e8ce6999b34cc666819b0de21bb43758339066a0cbc02685bb1a6e165c88e9249031a251450e843d0811140e29686ef0dda))) (q (ReplayFast.packedGroup 6 0x2c8451a8bc90c2e475a3f2c6f10dda166467b476d8eda1e9666f8d87096a35d23b6c6f10dda166415085bb009a1b2433791d7147d0a8666b84b71af5077637886ed009a19bc5d7404f8a42146c22e86ef1b4244cc6c58d7d1b3e11343258bba805b14b437786ed0dd600b434a869305360af416084ab040a31ec6828ccb009e14c468c81dd08120a84281867b841208ac303822f1a39140e3b9877f0fb22c9c4f542a19a223464684829b0de21bb429283f51a1615dc1f083a30f461e9c40f87e90fca1cdc06a810116a206fc0c985b50b320a820eec1dd1051083e2b7917a83bb1bbc37592c2809f1bac29686ed0d2a0af416082051a0a342434984ab0536348402784c31a1a11a41539192809f34646828d091a1615dc1f083a30f4a20143b682a7041500b62818c9d005a14c402782bb010e07746ac8a3d1ac507762818c9d005a013c15d867b0c76092c0ce81bf0a62021c204855b03ba34946c98da5198e0534529875308d61efc6c387a925be1d7c6ba84ab252e15dc41a41dd8a063274016804f057619ec31d824b033a06fc2988087081207741078d11029a1d4c3aa87bf0efe1ea43dd87ed103a4b7c6bb91f1169a259e255842c903b15d40ce81bf0a4a0fd496b8d69103a12ac41ac39b0e870ec41a1420f857619ec31d8531010e10242ad819d0dda149450e8a0d166e19c42d2820f07ea017441a80ee841f289c2a28b70809f140c64e802d0a6214b437786ed06760c9c027808b0ab610241078d591ac634246a8896713e612ac51e829b13fa10bc09086050e8527f619d8327024227f251ec4090ab635445be8b3693fb12ac6ac852d0536447c3a1c7431ab620ec6aa49f38a6235446ac808b08121d7c1d7863b1712016437789f292cf28746678d631ab21bbc292851b09a20fd46a484b912ce16945278b6a841f3274281804f0116083c4fe4a31a3b61e4a4fec003000a30e2350c3a50685083e2818c9d009e022c01685310a36083c26886a113fa10bc20483448e871bc437685970b3206dc1d281930e8527f6255808b0a621bbc375833b064e19041258121106a34444fe81bf029a1d543bf87d91462066c62f8b271b1128c6298852d0de21bb414d911f032636342cc883b1b1127f625585310a5a1bc43768199033a0a6c88f8d8d107636242cb81b7074a1d0e033874300c920ee2ba869f164e1a0490187d2906b14c4204855b107620d44fe852d0de21bb488f81931a3a166468a85bb0d3e2f6a4fec4090ab62cdc4fcc5bb13d7468468a48358a6210242ad8a1d0a5a1bc4376819d223e347441a89f50b4a16ec54192cd1a2920d6204855b143a1bc437685a717b61a7c68a88350b2d20ee29884090dd61bbc320824b0aea4bf41a18835874a2d4236ac1930b311a862818c9d005a14c4027808b0812156c92d41dd993a140c01685310812156c6c58a1d1a321bc437786ed0dd619041258a310a0207740df814d0eaa1dfc3ec86a1032616645d446a1941a19d429541dd8dd61bbc32085311b16183c29686ed033a083488f8d9f03ba27d454489f913d617ac4fb41dd943a1bc437786e105f21b5441a883b106e1fdc4138767039607840ee8bdb13fa28f434f86a10fe128c650e8a310cda14ac3e8881f0f221d341a891c90295083e016804f0ebe117c10783af07b6467c2ba83af07b644e262fc1b718bd2e2650e8b891401467e1a991498f22207c3e89131970e2ea66ca85710a552e1e88e8cf8841f013c045802d0ebe117c29884090ab6496c56892d7143a16944b3866f17b5013e01685310a36133c0278d591ac634246a88d4d199e15d425b820f0ab610244b38b7d8b762dee6aa8ae5a23a33aa107c6ef0dd6148423f8641049608648cf404f8a36133c0168531009e156c1078d251b0e2b942358cc695cb36942988d930812148423f8a53943a1bbc3758641145a092c51bc5a70b4a3112107c52108fe083a515c5bb1749289637886ed226636545d48ba50b02294a4f9c9f3151227d24f2ca1d1402169c5c489671a1a12dc665420f8a6210242ad86ef0dd619041258a25075e0eb41ed820f033a2d340df92e123e22d4c5068b37176a150451b420f8dd61bbc320824b0a6214b4106911f041e4b840e3857523e24bf42ba83270676048419781992292492437786eb13ca2dec2d38011143a2f945158ae496f71bc437786ed17be259c5708bdd145717ac6c649e593ca287466a84b71aed279637886ed0b4e19bc5ed89e512c6032466a420f8dd61bbc320824b0a621bc4376820f14562cb40df81930b3231146888d150b7628b2596c6f10dd64bac66a8d77096e2a8c5e785a7179128ae6be8cd91b1612dc8e48a2a944b0c9c19d81210a4a0fd45bd92e1038e2df40df8b2d029a1d543bf87ed0ea61efc3d485750dde2d4c89885b50a8215145124b7d8a4a0fd45a849658de21bac4b24b7b8a4a0fd41078b7525ae28c450e91c90cde28aa5bac6ed0dd62e845d1866f17352d460cc806700ca001437a8342841f1bb43758b7d16ea19bc5bd404f8a36133c016852d0dde1bb4375852108fe19041258219041e067430381bf08ba013c1d783db16a22d4c69292e116992d4e8e8814c96a30dcc1a24b4d8dda1bac5e68bb516a619bc5a8404f8a4211fc28d84cf0a4a0fd40278d871b4a331c6ba846b252e15dc89c404f809e4b840a687550efe) (q (ReplayFast.packedGroup 6 0x27dc2a089ec84bb09746af802d007e149428d8339064e28346d683fb03b2067415d84cf075e44b2517c6ed0dd6146c5d18ba116ea19c426782bb167d28b668484691a19084e37782f10425289e8e38d0c9447150c6c44a1b8d921a7c0084a1387ca0fa46a44a0d8a5a1bb43758a05857a1a524fec25b195e284c64c49eb9a12096c65448e18ece1bac4708a3318e5273643980411331238637787670c2631cc0a28a2e84bb00b401f8339064e076412e477788d2361a3b3cd2504b6331a12ec335064e09dc12e46f58a4a00fc1fd8da51ab235bc33d86a187c62dd233dcd5908d235f2178c6ef145a472460e425d8a3648440ce82bb099e148423e802d0c2a09740e28d0911c2349212ec51b2422067415d84cf005a00fc29283fb1b4a35641d7840103930f8c6b7402d8a5a1bb4375802d0a76072434984ab04ba320464682f10986320c281c57722a50bc60e486eb0a5a1bb434a82bd04ba31f40168539192614ec640869309560a6c3778c8508d210b43dd87bf0ee208241158607045e324212ec02d0016074c0e486eb0a5a1bb434a82c10d260cec193825d09862dcc090806684bb00b4375852d0dda072434a82bd0a720cd41938273005a074c005815f0a761bac29686ed03921a5416086930332146c26685210a6a0cec292833904ba05d40d88393010a1a84031425d805a1bac29686ed03921a5415e82c10d26074c0cc851b099a14843778335065e08fc303845d06720cbc8d08c5b03790726016825d00160724001425d805a14e429a86f10dda09720e4c001039200b429d852506720cbc19381d30332067416180e501be076c033805f02be0fd41d680310dea05d48d081bc839300b429c85350de21bb40e4825d992e32346438c930d9201342dd8c8b0b3206dc61e41c98392022c467802c842728b45bc854314350726016852d0a3607248f784cf057606740ad8228839300b429c853b0a4211f437585250392325c6408c8d07f6324c64293050d9211a45e741c9805a074c0058003033a00b429c853b0a4211f41008535028614b437786ed0432084c38086072546273430a8b110392169c36492f125d2358a0e4c6eb0dc2004402681e514920784178812d04f607243b387f70f0e1ddc18e825d059e02a456f402d8a5a1bb4375802d0d2a1a4c15e82c1040a346402787730efe1f641b384c32532342a1b3c51b0a061332027cd05053614b437786ed0cf500b60168537009e0d9c8a592dc903b0c9c19a8271054e333450092da86cf013c016881d06ce281240ec02d009e14dc4fe4367903a0d9c28d802d009e27ac26885330d9201348a58a0b990e16ec8d08c8a93d70ce419382bb229646921b3c04f005a14b44f5844906ce000a4f9c6c903ca2874688825b196527ae016853713e614cc37786eb13d60ebc1ab83f3192e32346438c93190a31dc36484b7009a2f942a08b8093d700b402789eb140b452c64b49eb805a14dc4f9804f13d627f68a58c9293e70aec5d849eb903a1b24027802d106a452c375852507f2320c5818baa906b20d49548cd2906b12dc2598cd0903b013c016914b19191f9637786eb009a2f942a18a3a81f735f46d08d190a420cd4193827709022c5c65d404f805a14dc19d8521066a0cbc1938001009e4b7407d91f30eda0fcc1d58061103a022421e82c3017e0dac0cd80310fca1bd240ec76d075614dc19a80010676148428d84cf01ca02fc0cd848100621bd41b587e58df249fa3b6c51b09a20a8604484ca81f72f8429b8327066a09c4299832f01f60a8404482c3054e06740f281bf01fa34946d68d45198e288c0a68ccd0ea61d341ab87bf103e469c392876b0c2202c404a820681fb2bd45da80fc854314dc07d8327066a09c429982a703ca0a8469286c91a410a86193833504e20a9c0f2852109021bbc1508d931b5a361c663846d25e22c6c2d3854314462812150c1e50de21b246a08d831ae612cc07e8b210536169c56340fd8dda079457a8671164903ee193833504e20cbc6d28d191b4234ec6b7825501f635f404482c319b20a7c57a40fb83ca1bbc37684b3164a2c8c33886112325013e01685370dd6148404391ef011612040278c9718ee32346498c7517723212027c537010e47bc04580fb17c2013a07dc52109021bac6928ccb1a3234846508bb91a19013e197833b0a36021c07d808b0e0247bc29b85330dd6013c3b680fd1b26363c40e8cd481fb14dc04391ef01161db42968335064e09dc111852109020a8407e8dad198e2c5c6c340fd8a5a14dc19a832704ee088c0cd832f0676146c04380fb0e021bac3d285bb0fca282c07e8cd71b322076364894481fb066c04380010a6e06dc07e86c919f91f9688e81b118c51e9637886ed009a2f7c3388b54854314dc04391ef01161db40cd85330a5a0a842f392ab0f4a2ed44f386c9180a12dc66e42a18116021c505911d05411db629084811b4a36848998cbb1afa11b45e6404f8a6e022c290848123de021c299852d0dde1bb437582130c0e013c3b68d931b1e33546598bb91aed1db604391ef011614b437686ef0426181c290851b08ba1c04000876d0326019c1ab834485431e94290851b08ba1bc437682a10b760134364866f1b06369c2268bc28edb14cc29b852d0dda1bbc303804f0a42120419a832704ee1bc419c8141031a1db43f285bb009a) (ReplayFast.packedGroup 6 0xd6c5008aa984b632ea42ec33b005a00fc0ce82bb24fa013c0458a0d0a5a146c224885d075613421b2c36500052a9e307853c94a7013c29689f78dda1bac4f7c4c30d2521a63c8881f0ed645f2403c7e9100d208e3f488228eb71d6c0a2899d008221d23adc973008221a21b3c6f10dde27bc54b8543152909760268ab90a8627ea027c75b08be097429d83390a660cd41b3804f031e00241c0836a809f00b401f825d0a760c9c19c81d9033a14b437686eb14a627dc553869305824a740274aa784ba14dc193853b066a27dc1388a5306ce00b401f833903b2067414d875b08be14cc51486151a4235041538ac694531bbc37585a9038a34446908d250d9201345d98543145127de5298367005a00fc12e853b064e0ce40ec819d0a6e14cc28d8a0d0576133c1d78aa7038a27dc1f28d691aea35cc36488350fc92a9e6888d211a1a342c69284b30d921f921b3c02d007e097429d8327067207640cc85330676149419a835706ca2a9c0c6818f036202045c6404f86ce013a553c02d007e097429d8327067207643ad845f0a6e14cc19a8a53154a07144f68d8f0c2a092c138814d141a1d546c9877f0aea2fba552c335064e34446908a1d0c2e1b245008d25242209c2529c25d0eb614dc6d091ab1af9292619d8327024927c626482048eb700b401f825d0a760c9c19c81d90a6e14cc19d85250a420cd40cc819d0eb627c40c6818f03620024040800314a612041ed8a4894a70cec19380df024527c612e85370a4212043ad802d007e097429d83270672076437886eb13e216a455285a5155127c63ad802d007e097429d83270672076429b8533066a368468c8d8b13e2011c52982711a76095451d4a5384ba35f4016803f0a760c9c19c81d9033a0cec28d8a0d05763694267927d19b212dc4e9475b805a00fc12e853b064e0ce40ec819d033214dc299852d0a420cd4529818d25564474553848111e61d6a553c02d007e0ce419d85250a760c9c0ec81990a660cd40c681b10102063c004835717191d6e37786ed1b4234646c58d9f1b2a192c5eb869f0eb63692529c02d007e097429d83270672076429b85330a42294424086f10dde28845ce8b9f11e6150c6c54a51805a00fc29d83270672076429b85330dd60cd41ab8361042634446c58d8f038a185455482710d9228346c94a4f8a7214d437886ef0dd62e745d18b9f11e636846c586130a862c140aa8a20944b0cd4197823f0de21bbc3768bad175e4acc56b425d805a00fc12e86eb0a5a1bb451286950582146c34984cd0a72148423e833b24fa4bbc292802d007e0fec1d585390a6a1bc4376885d02b6054c0c9859914a2220c96883c718ce0fa42d292f11abd220e6a883e91b1521b66d08d3b04ae32ea42ec02d007e06644368a1110ba270c0208882944b097429c92ef04ba293c0ce815d02a6056c0cd8a250a4214e423e85350a362a9c2658525005a00fc1fd83ab14a600b401f8a11067614942908335072602fc0114adf8de21bbc37686eb167e2e745d18b9f174228842a186711b252a9e292802d007e0fec37786eb075e2d340e48dad15134bd45d14a4f84ba14e49778a4e950b19ec6d04a4f944a0cbc19382c30a42097429c847d0a4a00b401f83fb0de21bb4527815b02ba064c2cc8a5103924a541d74a5396ee084c96d4a518dde1bac5d18b9f160a289c3098d98949f2894197832705860a6c290825d0a7211f4292802d007e0fec29a8199145607241d583af1422038c524c86d10bb0114023885c94571bbc37686eb17462e7c5d088f31b4234ec6be8da50c264c42512c52104ba14e423e8525005a00fc1fd852d141a28940ce815b0452021c8f78701075e07249778b3f138628bc5ea8b9a944b2834290825d0a7211f4292802d007e0fec29a86f10dda146c15d84cf075e07244fa8a49032616645128a4f14261ddc2c188351455293e5178a271b392926290847d0dda1bac4148a9b15322a4c337877693eb146c267852108fa1bc437786eb037e20a43bb8835174e2e945d586110b4e3682414c8f3145e369212ec9f504ba20a24f6c6ef13d9259601f83270672076429283fb0de21bbc68c8d1112fe259450e8a190b4e4bda51fc525005a00fc1fd8531038a362c500814514320724022804707560ebc50880e310a5286637886ef143127d6016803f064e0ce40ec852507f6097419a82710a4211f437786ed0dd6067414d89f5261e28f498c8a2d0eee0fa40e2861515362a5c54c8d41231a360a4fac02d007e0c9c19c81d9033a097416089f5253a25fa51ec03f064e0ce40ec852507f6148423e930f26320fa44794a3b8de21bbc9304a3382d247da3bbcd630eee36b2516ca2d1a41289e37886ed173a2e842c08a50942735446c784691aed27d612e852d0dda1bac34982c109564a746848a271a4125fe68483e91a3121b601f86f10dde1bac19d852506722a445528aa9154e25fc2d280431b1621b44f885410106007c542425d8a4211fc016825d0a4a00fc1fd851b141a0c9c19c81d9033a0aec26783af039214b437786eb0c82447c4fa820d14262a4c53188351b51284e5098d59038a3422509d2e1038a071a0e4ca13039235624fbc51b099e1bc43778a95152e2a4c4f788350a86364a4fac525007e0fec4fa8a1311e527d619d803f24fa33648998cbb0206274a4f6c9f51512))))) (q (q (q (ReplayFast.packedGroup 6 0x222a386c9c900822222351c02d007e0c9c19c81d9033214941fd8a0d0a36067415d860f0d4613441d58a11067649f4290848306ca1bbc37589cd25e62e8a351c04f011614b42908367890611221b2c6ef0dd60d948ac81e486cb184430b8b0a84271cd468841db8a4a00b401f83fb066a0c9c3078277049d0146016803f0a4a014429a853b0a720fec1b282131b1e220c1b381db02ba000a0edc0510a6a0d9410985391b1e067435182c11b26076c8ae46a38a6a14ec292802d007e0fec4418d8b067649f435143679a66013c016803f149202240ed8cb319aa095c08189948427014429d8525005a00fc1fd8539009e0d9c0df82131abe36841f4806b06e621a41a780890f26330c66e880502061c34025421380a20d9c0ae815b0a761494016803f07f6013c42d8a1d00d628040e48617075e084c21e800290b701441b3815d02b60d9429d8525005a00fc1fd85390a6a013c19d852106720cd419783930ec202fc1218023027e02044b4885b039221c61e383aa90b7148424186ef144a214c2c292d125e628ea429cd590b7635522c2ca7308e616ec65b436786ca014429d85350a4a14844298393000e16121b2c0510a761494016803f07f614e429a804f011621a41b28d8f1abe36841f4806a86cb2834028853b0a4a00b401f83fb0a6a216c6a88d8b1106364c2ba86c906ca06fc0ad85b703ca1fac8f5836686cb00b429d85351106149401f83fb0dd60cec0ce82bb24fa33541b289ca90b70144027808b10d214ec29c8521143a214c0ad8a010c2e120c1094853867600b401f804f00a214ec29283fb00d6072412c927d07561bc40cc89ed14220114023886110b6151442948698a7614d4292852107262176003800280a300b401f8339064e076402843e796720f9a3adc85d1889151e4ce804310e90d9e37786eb22b60d4a12ec64b0c3907a64dd804310fd01ae3788a1900d6151c2a18b6c80d71bc43778bad0a8a2dba028c04f005a00fc37886ef0dd60cec0cc806b00a214cc29b8d211b1e36840e289ed06ae0d9c1f28d7307560964508927d10e20972028c06b005a00fc29281e900a2348429883fb12fe0d9c688405183d201ac0ce804f005a00fc37886ef0dda1bac292929100a24a741fd825903922a6c1b38a99152a1cd4298856d22be357c6d68d7306e6168433791e48e6b00b40e4804f25221bbc375853d1aa2362c6c98d690b4219bc1d187a3103e1e443a6835322fe117c125864080a3013c948802d03d201ac0ce86f10dde0aec02885310ada457c6af8dad06e60fa42ba89e880a31494016803f07f60cec93e804f011601444f68d8b11061a8e66a836515750146292802d007e0fec19d927d000601441af836712fa33541b2c10319650d7e0278761067600b401f927d0de21bac0e491a106be0fa44388ccf1952040c4c3435f867600fc93e86ed1b4a336465d8d9f1b2a040c34f898483d301ac0ce802d007e14940f48d091a4214c41fd8d1912fe25941b9834f0f22207c3d187d114a20674016803f06760aec3ad41e980d606740cc802d038a457c0f481db005a071469d8d590a7a4a7414d86ef0dd628fc320837308be0d4495d8ac283d3013c0ce82bb005a0714948829b03d214f46d28cd90c7632ec3af81030956035439a88050fa644c20f4c33b005a00fc0ce82bb24fa071437886ef0dd614f466c8d8b0c82117c65d810303d228040a2897312e215044b641e9805a07146ac804f252236941b9914906a101ae027806b03d214cc1b2861506be0d6c94889ed1a210d963078335064e09da1afc5330c2a0d6c4f68d8b13e6364a0f4c06b0c1e00b401f86eb0a4a0cd419381e907f634644bf8a9b049e1b241388a0d1a4907a6035860f033a013c016803f0a4a0cd419381e904e24a741fd824f0392096626283ae83d301ac307819d0de21bbc19a832705762a9c29f856d06e609dc292802d007e0fec02792910a5a1bbc37686eb0c2a07a412781c907d20ebc6b1842f0d9218140088ab9154217a46ad424f86be29ba0f4c61508be1494016803f07f6013c948852d0dde1bb43758bf91ab236941a887910f2e207c3df87a30ea60d940a68149075e0964127842f0c0a367c1af83df03d2184c00885e9154107a637886ef0dda2ac455b81e90d450d7e37786eb1536184c54b406b833a00b437886ef00d614cc2b6837306be21a46848d1912fe0d3c3c8881f0f461f44528ca2905822b9c6924a298a5a1bb4375832f064e0b0c3498a530956342c2bb83a290d3183c193833504e21bbc378856d06e614cc14d804f005a4a440e2929d261e34ec12a8a2908be21a41a84a2983ca013c0448525005a00fc1fd86ef25be0724582885d8c222c2a1afc19d05761bbc378806b0ada14cc307852109060d7a351c6a324110d966d281c91ade2ccc2bc83a286bf00b401f804f0116283429283fb0a5a146c224844509a20cfc1d5406b8c1e0674016803f06762a9c035835f1a3216a41b28a2905821d6e93e8ccb1576040c65043659a320d5c5528a5086bf183c193833504e2013c01681c5253a362c69d808904aa28041af800280d72a9c307802d141a01ac68c8d111a4a28a43648357143901ae553860f066a0c9c13b8199009e022c19d802d007e067415d927d038a362c1b28a0d0a5a1bbc28d8ad70892217426883ab14221d6c308806a95af) (q (ReplayFast.packedGroup 6 0x148423e81430dda0ce419a832710c200b413886fd018a06740df81d9007e0a9c97781e5029a2bbc58e875305de19c416587bf054a1c943bd882b0e8e1c3c6ac8d5f17e632a4366811701651c3e0a182a7029a1d4c3df8797064e0cd4138852108fa1bbc9778b1b0de22c640f2870f06a216948dd46fd82860c9c19a82710a4211f428d832f040a133c987819d037e0f7c0cd87111a8a2e6466f8dad140e1ddc37e83ad04aa032c924892c8e23146c10284cf02860c9c19a82710de21bbc33f8b4d01fa1c4466e8d831a820a7c25b8b5716aa150c8fb402d803614bc37786eb0a3601442eb802d099e21cc431402d80a22184290847d02860ce419a8327010e06740ec855b04ee4bbc016814310c20674193833903b2021c2ad852108fa4bbc43e840913e6290c6c7487d9b16368465d825b147521d604380ef00ae000a439c14310c201440ce81bf0a36133c43a83af07b621cc6d68777009d21ce43080510a36133c290847d10e521d628d84cf0a4211f45cc8873a5de2d32430c52108fa050c3788335064e2184138929d05824c3c98c8873037e0a9c977931d0e1d21ce0a1929d0582148423e930f26320c9c19a8271053621cc43a85a90c2a350415392fe90eb050c987852108fa4c6443992ef145521ce0a18327066a09c4290847d0de20f6c15392ef0e1e21a60f285a71631218600d852f0dde1bac28d80510576175c267886110c735646af8d511ac6333c6a68d5b0d92192c25b8be490c3146c02882bb099e006c297821f0a4a218443183af033201641fd48638de21bb4430859900a20aec00d852f042a086c10f85d70536050c19c83271732218c41a81d90ab604ec432852b0fa62014410868119de33ec34f8d950b062d1c56848658ae215d46ca48618a36014415d84cf003614bc10d821f0bae050c292819310c2207c3c88863075e0f6c1fd834f06a6156c1b98a8514261ddc4f289ec90c7146c267852108fa1bbc29283f5173220d4896861513ea4b5c2d4867b1b3e192c5e548618a360144267852108fa050c29287b50fa221841d783db07f6156c4318dad1b261ddc30a88e11475218e0a1886315ce2a12431c55b0a4211f42928003000a0e4c59692e290c3146c267852108fa14941fa8b99106a44b430a89f50b5235f433d842c90af47741054855a26a1daa322c01b0dde1bac2908335064e09bc23f86448fe70b0434b47559a42342437686eb0a4211f46868a2d06a61e4440f876b0f6a10b421484ab0eaa082414d8bb50d2e34923aac44b0dde1bb4115860d1a3a192c2f78bd68e6b1bb437582c113e21a5a388c46918291c3e15392ef18891c3600d91d48d470a7c8b643e7803614ba1efcd9307ce34ca1afc77f0e21084e90e814c83871efc387415788e60d4a0aac5dd2255014637686eb0bc22812027cc4513fa1d9a022c4b7085900b66d68d930ece28ea00dc04f00360cd429d8051067214cc0c78009031a000c0448537008a0a9c193802d007e07640ce911d05364a7468a8d19235e341200dc01b00a2054c0ab804f033a4a2c016801b00a2055c022852d0dda1bac197832705861a4c52981c900061494016803f00360fec028815502a614e4027843d149e070c57541dba63e349200dc045009e00b401f852506720c9c1fd81d9033a006c0e4897f04b24a7200dc02d007e0c9c19c81d9033a14941fd8045009e0cec00d853103b6022412c82c1261e0d7c092821286bf14c4016803f064e0ce40ec805102d21bb4375885b22be34846b98dad15362a640a485750cde093e3aa83a30efe1eaa109c327008a0cd4298827106ca0d4c3cb87bf0ea60c9c02283350a6209c4016803f06720764127805102d21bc437786eb04261cd438686132386052c68c4213805a00fc3f9800283b70c9c0228335003614c4138802d007e0ce40ec819d0a4a0fec94e8d091a32348451483652289006e016803f064e0ce40ec819d033214941fd804500a2013c29686f10dde1bb4375833b066a06340c781db223a06c409c80810c0e0d7c94e808904b2000c00d83df15362a6454a8a8304250f7e37886ef0e1a07144348d8a86bf00fc193833903b21bc468c8d111a2a347455d85bb14c6010444342819332010c43941db805a00fc524404580a2013c045804502ae000a0e1c33b007e49f455d836519ba040c6614045809e022c0288339066a0114299818f038300240014045805a00fc193833903b2066429283fb038207241d58a11008a067415d8a0d06bd0706022802d007e0c9c19c81d9033214941fd805102d21bc43758a9b152a07040e1853122be34842d091f6838700b401f832706720764027808b00a20cd40c6818f22ae04e453180031b1a006c54141c1808a00b401f8327067207640ed4045867600b401f8327067207640ce82bb24fa066429283fb00a21bc437786ed0dd60cd419786a3039225fc02280470b520eac0e181c117f23564508924907be2194425886110ce218c16a828122be06348ab81391b3e17ac42a42818c1e184c29e88570a7e0834904828110a91a8e19d802d007e0c9c19c81d9033a0aec93e81990a4a0fec027808b00a21bc437783350d46216c298818d031e06c404080030e1a006c4348d11038a362a434c869008221f42a0888690d3271c2a089b690b734840e28da08d470c9c19a860f04ee1a8a39ac9cb0082) (ReplayFast.packedGroup 6 0x11f46c58d7d150a10b43da881f0f220d441b982f1130233e2444c8891b491ee6091802d0f7234924e6c825024600b44e689850f730d9c3aa83af0956148423e802d00361bc437786eb1a3234446908a2d1a1a10b43dc87e90faa14bc2e98d1d0c9614ac5e885a117b127364c28d248eab209429283fb07b62614412802d1a221d54682482580361c44016812300a234946d28525104a0fec444cc9707d22222412c01b03a625a40ce8219119d0d9e091802d003614941fa83df104a0d9c4e6898513921fcc6d68d750aee4a044f9c335064e279613981dc939b0d9c412802d02460f7c29283f50dda1bac290847d130a272444489cd05821a5c255923f03ba35cc2bb9154939b048c01683df104a0d9c4c289c9139a360c6b98cdd0aee12d48aa49cd824614941fa802d07be20941b389851392222437586ed0a36133434b829b0a4211f40ee824b139a11a46978d650aee458a4e6c6f10dde1bb45cf88f3173a053c0c98a21144e166451149b78a361334290847d066a0c9c13992ef03ba2e6c6c18d73096a3372444c52108fa1bc43778dad1b261ddc0ee8b9f11e62e742a1814f144121e629283f51aea4a5c4444367805a048c1ef852507ea14840288dad1aea21e494b85e301160d9c1148483198e45042398a911117053c56f4879824601446d68825005a0f7c29283f50a4211f443c89c90eee20a444481dd029e0aec56f48898a361334290847d1aea361c3bb8bf719bd21e6290847d0a4a0fd40e992111aea1ddc94b8828904b00b409183df0036369433d87f38bbe14ba33dcda100a21bb4375867b1afa261464681c9238a12ac3f9913287bf14941fa86ed0dd6148419a83271a3234846858d250aee0f84028827103ba11f42ef869306cb12ac8aa41dd86ca1bbc3758a888247149419783270cd6222409181dd07be222c21ac9b7058606740e983fb075e1a0c00d85250a42000c003852f072610d41a24683803610fc29743df805a344469086c913f201320eec5210906048c01688890a4a0fd443c83df130a27240ee45858d0620943d441dd92e615d419a832704e64b6c1b28d73228e0e8c1cf81dd07624a242c249738aea1bac5d186c912e635ca1efc02d1112048c29283f510f219ac19d85210a360cbc19385e301160d9c241844909a2233c09280e701fe27241ef897f139616148b38d8e8b0b16ec2c28d98939706dc0cd49c983920f84641497f8dda1bac5d08b3f0ce22e8a43cc6ef0dd634446908d0b0d920f845d9864b0ec23472091c521090600b468c8889111625fc335832f064e26dc161819d03a6066c29283fb0756284419d8123191a34ec66c829f14e626ac59f804310f126de2928259130a0fea4bfcd6f10e614941fa8985191a07249408a7312e72dd41a984ab12e1222e3a3888886cf022c2f185210a360aec1b34889a5de2224445897f12e6148423e8525130e2d340ce84ab03a60fec4db89bb8dd601345d183e91415261e290847d0a4a0a6c4c283fb075e12ac4c389b78d92360c649899987d247124c3c5750dd62e8c1f492051909261600d923f12d125fe290847d005a0ce419a8d111a4228b4364840925a244740c649739116148423e866b005a149428d83f5099623844b6d2ef12d925c68a183a292db14941fa8b75039216a41f08c831ae6074c364925c91c3146c33584cb0a4211f45168d0b07c22dd2445c8890a4211f40168d191afa34ec6d08a85111623845a684ab170e2a1a470c335064e09cc14d8d3b003614944b483fb075e12ac4369192911735f433586ef0dd6146c2658d6f169a12cc14d8bcb22de2f3a444c01b0a5e222c47089650a4211f433585250bae25b40ce81d307f64bbc335888902d60fa4517496d8036149428d82bb0436133c1d783fb12d3074c005816692cb148423e852507ea4bbc28d866b09961bac5ba8b4d07c20aec6b988350d922f3a470c52108fa00b419c83351a22348451686c911124b44325818d22ae3472445c52108fa362c6d08a851112192c6cf85d707cd222633586ef0dda1bac28d8bd717b219c43378b4f1796221e15d84ce910707946d68cc7259e11cc51b475b83ca369437886ef0a4a0fd46ba91c3252e1d6a43fc735040921ce2ba85791add00b60a1801b005a21cc890864490fb081400ec2c10dda1bac00e455b968a2ed42ad4873805a006c8fe43df809a1bc437683de8ef71a7c6c6474d8a8a052a2adc6ed0dd62e2a204c04d189a16ec53043df968619c45d7402d805a0f7c044814300361494948852f0bc61d3412c83fb0ab6102440e474d82860c9c19a802d003614bc2f182710baa4a44377852507ea1d346ba8d451b5a364c6d4929704aa192c585474d8a4a0fd40a1802d2522006c29785e3261e0c9c19a82710baa1bbc376877b1b1636846cf87970e9a192c97d81e48ef715d43bd8d7310c70f84430c52b0fa21f5c40f87bf0f221ea4429c34f239e0ec41cf477b82860c9c19a82710dde1bac3648c4d03ca095469e8d2b0c964b023a6c5e31a7636846b7857922d50f7e3bd929d02860814193833504e200b400d86f10dde14bc2ea819d037e0f7c984874d0aea35146d68da904aa192c0f285a116511d360a1852b0fa2207c3a682a702991e5e69d82551b411dee016874780361c462f1852e86cf13441b3470f9ab2357c6a88d6310a61bf6364804c805b))) (q (ReplayFast.packedGroup 6 0x1bac2908339066a0cbc193847f0c82159c8b883c7037a066207dc51b09961494027809f02460fec0aa802d00361bc437786eb0a420cd4193847f0c8215942b3837322e203ec6d28d87198e272423588f281f71bbc375852108fe190429283fb02aa071c4e488f30ab60d3c14d8791103e1dac07d8d2f08d632920e3cd6f191a071c3504123805a2cc40aa852506720cbc19381d300161cc40cc82c302460fd48d081bd078e000c07283ac8247002c21a87d081f7092c105409f82d6013e2928335064e013c1fd809f024603ec13984011b4a35146d68c9707d245da200c52507f60eac1e283af09561004290847d066a0c9c13992ef130e25fc1f48c7d19262e3c63a440190ca35f45428afa81f714941fd852108fa0cd419380fb139210044f28dac880303ec28d84cb0a4211f44b64123805a027c5988525009e0fec19d851b06720cbc193812307560ebc26791ef0576066c1e281bd0066049407341238676146c19384cb01f6259443c82bb010e049407740fb8a36132c290847d1b421bd4646409f809e148423e802d013e4c6496e8a3d07d228b40e2870c813f013c193833903b214941fd851b013e0ebc443819c813f013c193833903b214941fd852108fa027c6d28777139223ca04fc965013d013e00d804f00b3002c4b48731130a0864001404f8a4211f43788335064e013c98c827100b234946a28dad0eee09540f28a3716310166027852108fa4c64193833504e2148423e86ed054e4bbc0f28b1d0d9219c43378756809f03ec016801b0de21bbc28d8335065e0c9c02783af099e47bc15d819b04ee159c29782210bae4aba027c52108fa0f6c091805908021ddc6928dad0de20cd419382770ece21a402740598576021c02c819c8803048c2ba92ef2271048e016801b1a3236946d08401057606740df91d481f714941fa80fb0e621f444c2833b064e215a07dc51b099614941fa852108fa0cd419380fb263209c409183679a4a35146d682550eb5048e193833504e2238409183e11ae645cc69541238a4211f49778b7481f7146c265852507ea148423e809f12ca1ddc6ba8879252e0aec43a8828813f146c2658da51afa35bc25980fa805b006c37786ed0dd6048c6ac809f06ce01442ef8d290d261a54261829b1a9215dc01692a50c7d00b6091809f06ce1bac37685df0d26130c0288d290a4a0fd40168d090a42357c4c28c8109061ea21b3c1231ab2358c2ba809f005a342400d86ef0dd614941b383fb19021c3c52085db1a5218fc125867304b22bca339cd590aea19cc6a44367813e00b40918d090e1e29041b3470f8246266204fc01b0dde1bac290870f0c8a1c3c09187d9190214941fd8d4d137634a46ac85211abe11f43d483af13e612ac2648ccf0b4614ac3eb87d50f7e1fa439c87bb0ede10ac04f829b188227d204fc209013e034a2d1c5ab0b4601323d4cd590dda1bac6a481c90aee0774295824b0fae458c3df829b0f521a5c4f7c4ab07451c3e09187d9190214941fd8d4d1ab2006c37786eb1ac615d429587d70f7e1ea43dd870f13de0ebc255842d0856117c31e85d113eb11346ad49ef9ab215d46a481c909660e8a387c1231ab2358c3ec8c810a4a0fec6af870f0d92222c4e6c3c507551f6601681231a12006c4b4824b137634a46ac87310536082c3b9877f0fb214ac2b78b7a9377048c0168d0900a229044cccae50e1d222e6b18d4d0dd6146c6a484cb039212cc5d5485785760482412c089119d1f460e9800b00cd1ee62ba83e922710d9e197832700161cc494582c28247048c00d83670eab176c29746738392458c8a38bb507450d9e091801b0dde1bac29083670c8b1764895436786ce19cc322845f0a4a0fec3aa8d87192e0fa48e2835309561e4440f87d10a5615dc1d78d748eab14941fd85750eaa0ebc255852b0fa21f5c40f87bf0f221eec1a983e9085a32123aac575139244e2322c1230c8a19cc292836707f61ee41d784ab0eaa361c6638c9708d626623aac1230dde1bac29283fb07561904125815506720cbc2ba875522c614ac14d87d5033a066c3f4814f0ede081c11583c5078e04fc0de47558aea1d541f48c7c8f731bac37786410a4a0fec0aa851b099627243dc829b0ab6361c663846b111623ca339c52506ce0fec09181551b4a35f4646867308be209442b888989560eba42bd1a1150d20960e48d6f0ceb12cc8e246739afa369437786eb0c82092c33981c7176a19d457d46458a4a0d9c1fd812302aa00b419c83271a3234946828d0d03b231ec2ba83e9033a0a6c322845f238a12ac25983af1a15191637786eb260d0d9e091815500360cbc193864506ce074c0058969033a092c14d82c30ce620941ed87b8904b0ebc07180668f73092c3dc8d871a8a331c23588568f73092c2ba91630eab34bc652867988d644e2339cda51a7635f40e3919322c619e433980108c8b048c0aa8525065e0c9c1fa836703a6002c0ce8067058610d606f800286cf048c0b5c64502ab006c37786eb0a420552091c6ed0dd60d9c0b581230bbe27ba091c16b104a0d9c091802d0a4a0cbc19384351a490bc61f491c682d700b41b38755075e12ac4e681230f722224178852108fa006c37886ef13ea0fa46428c9308d226ec2d28bd1246205aa4fac367104a1d541d784ab0a4211f44f989819b064bbc8e242f18a42) (q (ReplayFast.packedGroup 6 0xe8c91087a08fb30b9c36047d7889a08bc5ca47d58762112c1a047d38c961f368fa88030c391f2e3e4883c8f8f0a6c3cb47c58bc20afc3e1c087044d1f068da84288f7f450c1cf47bb86e61d0a3d7c0a1012e1c86103872101611eb61c0800900491eae2e986088f531dcc3d547a1896a10b23cfc3e306a51e6e564870e8f2f187c21686c709561a6a3c8c577227d068637281a08f1b1b9495f478b89b6493a3c4d2f10099030e27b80c28e3b1b9438e47878dce1fc23c2c6ef25091e06148922c8da70a2c8b846578dde312232ac6e70cad04ae373865481f304ac07c46d18dc61b42367c6e30da51abe37186ce8ca71b9c329412f8dca1aba039c12f00e5171637485c4817304b405c46b18dca1ac235ac6e50d691ab637286ac8d671b9435945c18dd217023bfc7cb0f3d1d263e587488ee71dfc3b947278efe1c9a39cc7bf0e711c963df87248eef1fdc3d7476f90261e6a3b2c82b0f591d6e3f487fe8e6f1fa439b471f8fd21c7a3acc8050fc11d5e40f87dc8e8f206c3fe473590361f6a295c7d70a5514563e685148e1f1f1c28a470d8f8a145237ac7c30a291b7e3e08514863b1e2418e46dd8f0e0c7208ac1290229045e094811680e304bc03841198252046236dc6ed0f411b6609b89568d9704dc3fa4021826a0082037c12f00dd1b163748b0e8d870a449174085826e021203fc13700fd01f609b807c810704dc0414081826e0202092c1310249048609881208b9b1bc42e645cb8de2172a2e4c6f10b91171e37885c6817f04d405f46c18dda1b12334c6ef0cd11afe37586de8ccf1bbc33346658dde199208fc131023d1a8637586dc8d071bac36d467b8dd61b6233ac6ed0d8519ce37686c08c8b1bb435f45c38036224a2d1c16d063a1e142c1c8130eb1156e34e869888fb0c7428a92530f1510d625a83a288030dcc1a743678f020c721b2c31d0f1a1e2a19dc00d06e105ae03a803882ab14ac8b187d70fa61efc40287bb10422fb421640c188d219d2027c52b22521f9a016c04f005a027e00d8754805b013c00d87f3005901662bb856f1ad500b60168155013e00b40aa80c1009e14941b383fb07560ce459883c5065e01641938259058605ac0cd40c180b20cd419382730181072e2bb839e839315d48ef40c1805a0554292836707f60cec2908327090604940e489c903ba36b46b98cc30aea25cc1b2833b0a420cd40e580a901562cf406088b0839314941fd8da1191a07240ee436782aa006c19a832712d209cc0aa800b23da013a0aac04f00360554388930e82ab013c2928339065e0c9c0aa805906ce0fec0ec825915a50d9e2908483009e055402c8367080209641978327058606740df82a7064e0cd413881e5234e2bfc30881dd0b4a4bc2200c32700b20554027832f08021314161819d00b61a0c00144018a42120c0aa804f075a0164016801b0de21bbc197832708020b0c0448443067e1592200c36700b20c9c19a8271054e03f46a288831a490f7e0df819c86cf346402c81e1005a006c37886ef0aca159c1b9816914e610120e3c2430281055629283f502aa016496e81c9038e00b44398327066a09c4940836687bb1754297436780360774690885b23a907863cb8d1883971bb40f28b0d0cde2c1a0e3c327066a09c41b341558a4a0fd4016853f0a42016424181551ade36846d28327066a09c468c879703ca1b2c01f86e103ba4c5c53983dd25e207842e181cb0fde20dc3b24155864e0cd41389313054e07740f283e10d9235d207dc2a703c901663a3804f80361bbc3758521009e191429280fb1ab2353402c815507f60eac1d783c5095635542b7852b0fae1efc3dd92ef085905560e38059809e016407d8d5f00a234a4290847d0a4a0fd44c287a9190103ee29280fb02aa0f7c1fd83af095610041f485a3190a4624649440181f6013c29283df07f60ebc255802d00b20eac1e2815500a2148423e8401049610d42ad829b22c615bc2c186728ab7006c37886ef0ab60672339c01b0de21bbc479855b829e159a21acd41238e34ba200c3df01f614941fd83af0956148423e81dd13010f7e07d81c7809e00b402c801b03a61cc40cc81c70d2214ba0e3cb3106720cbc1d683c502d70f1c0de4155805a01645988cf881f700b402c8b310a4211f4027805100361bc437785250a360fd44c280fb1392055426682c1033a159c0a781dd19f9055602c804f00a2261407d89c90a4a0fd437686eb0d2e0b044db4123a2c634ba07dc0590cf6013a02cc52108fa013c0288525066a0c9c13880591ab234a46af8d0904aa08140f2873507ea07748d385a50c224bc202cc059009e0144193833504e2148423e86f125de0a9c0f28b1901f612ac4f88d191a4234342d291c681f7014437686eb0d2e0a6c16082051a3234142d0916280b3013c028866b005a006c37886ef07be15942b3837302d24bbc1538404809f00b40278059013f2cc4675405982d6013c6b18d590dd60cec2928521064e357c23e86c90022013404f80fb00b20fec64083ab078a35542c092ef024a29645d189d91422010c44740598036016207dc09f009e358c6ac8d5f0d92353437585250a360fd46a484cb111612cc6408bab03a62bb204fc04f1ac635646af86c91abe0cd4193827713d60792027c525009e027c09183fb01f60eac01683c51662055400d86f10dde) (ReplayFast.packedGroup 6 0xb400d821517320cd419392b90ba209ca2f6c01b005a0854007816317321bc437685990b2e1bbc2f386510bba18cc361836f067e1f0455b8a690bda2a7a3e0c9830f81194637686f10b2e00b400d82151732003c5c386ef0a42194491f85e304222f54240836f067e11345f647c197b62a72328c5e70dda1bc42cb802d078a006c10a8b990496003c0b18b870b32177c2f086c30f8235cc6a085770f22458c14d86508f83069c37886ef0dda27ec5598ab714d21684308864b0bda14ac3e08d7693f7069c1d886ef130627ec32585eb1ad235dc5328577067e2b5a4fdc6ef1306006c3788ab1153a168419f917b06de201c22f861c930717a42f78a668863179c2f58a6b04221b0a10ac6ed0de2165c016843114da0854009802d0dd6146c1e281a709962abc95381a70dde1bac55c804d06720cd44c142158dde1bac2188ab9009a00b419c8335042a069c4c18d8e842b29b437786eb08622ae402686ed0de2165c0168339066a0f140d38215189a260e2a1854113f62c4454642158dd6146c2eb85e309962abc10a8c291afd085637786eb157200442f5864b14d6364c10a8982886310c4536c6ed0de2165c01681a7078a17642e98b87076229b45388d1c94db29c46908d1114da342a538c2050f230b040ce4431970e1bb43788597076200b421885dd0bae1e446d68da9078a069c6ba8d9314db15dc3258ba916291e465c384310bba178c5ea86ed0de2165c28d85750d920f146b984cb096614ac8a7879088630cd4193826f086118566928dad04aa3512218cb870dda1bc42cb802d0dde1bac28d843100261744320861514de076c5368ab30cde2aac1e284ca94db076c22f801b0de21bbc37685a514da2adc54c83550aca2a2c2a08d111966094c6994a6d8b4a1bbc28d866f14da2ab454b83a5099529be69e8cbf04a63472536c66f0bd229b46978427236a2eca536c66f176232bc1298d0c8c2b006c37886ef0dda29dc53a8a790b4a29bc1aa856514da15046c98d771b1a34cc3378bb088631bc437786ed0a420a9c53b8a7916261b2430a848108621d845d58a7096270a9c6d68d41262a3482538cb130b4e29c25d7c633175d1be600d83f300c61be41b64bed953a2a7c5edc5eb14c92f566c186c91b0d2f366d486c91b4d2f2e15d819c977715dc58a4bb99b261b246c74bb38b4214aa5d8c67123712ebe2908335064e09cc2f184808a9f47d43ab854e93d30f842bb89e8975b478c1cf4bab8bd236a25d2c17517492ea62d486f10dde1bac55885a515712e9e1e683aa974b001c0b149ed93da16a40354ba19b1a31046c94b9f851e199a5cec4e709a12e6e0f985ca9733003c0b34b8f861604725c5c49f092e0da25c4c45917030df41a24b7d8b76288c2c54b7b8bbe131c044844696f3192c2a54b7786e615a25bac06700c22dce0f8808496e3192430e4b6f88da10b25b6c3e1073d2dae6598cb10679046e08d81d700cd2d462d7861e969f1ac45a3d29f0f052d162368428954306241c38aa1027a0db40fc8a0496870d1c22585f6967f131c0448a12967b067c6124b3982762cde195833104852cb612b820a964f04840334b2585be07b419e4b2382ea04f2539c69b0d2a13ac5394b1b8c96153a0a3c255028d2c5e12a82068be7192c2f94b118702063a587c4a3017d2c360fc85ca960f08ac09f4b03a2f645a48fa9125141709540a5816914152bfe897852b084a47ac3f84af5831204fa3f7c4690fdd282e505813e95cf14d45734af38d56136423e499988da2662577c46906a12bb627783d895d7104c1b64ae782ee058a572d2470d9d2b7e148818e95af44bc2958425236a0e7c21483db08be0daa568c23904492b0e22f83709577061c553c23b027d2a9620d86d8954306241c38568953719243024a95811608a2548c3e102ad2a262ef8447088a11d45154a878d2a0c2435f4a858d361a4c16e86c0950705fc0144a7385c61b02531c28f0cc9214e04582268fe30f8c42942798882117c3f8427584f20c8413a4a53800a37e2528c25722c5293e22b83449487096c7c44a3f88a60d1a51ec0091bf128de22987f4945f0a643324a2d87620d1a515c4bd0a5128a61bf8342944f0ec437f4a258d321b0418f86be94471f7c3e74a2189e21a6250cc457068d284e2ef8448941b0f8c9644a0b8456081a503c4190b95281620985ca93fb0e8c4fcd221085527d68b4820a93e71b1c30f49f192ce1a5a4f5c5bb0a991f6e25a87da93cb48841d149c987220d124ddc44b085526de00788929333096c0594987889626161c0834493030dec1b6497f8a660dfc1b6497398d6448a449c53311250d361f0834c92db096c0a6496584b64a4a3a4c7490639255e403879691e71f0440448e18e921df2449c37f06dd1fbe63587ef11170d14225882a910f31ac1a84883868a0d0c24b84ef0a5121e61b9887588960d12434c6c70d29204e1b988130689216e25583a090af0ec42258346906f192c2fa482b8f8214aa414c3e3228a0e7a410c343068e0dcc225881f86a2206e8e084289027112c21442b9851609ca158c2b10571201611d8173027d1ffe103809908511ff611782068fef106c04142b985720cf227cc6850a5d0ba627c82e901fd1fd61ea83468fe30d143f7c37306a11fa622587e7845618223f0c46908da3dfa3eec4b506da0dbc1ed845f0fb7)))) (q (q (ReplayFast.packedGroup 6 0x34822a2c01d00361512498c02d06e6006c007836d06de1a9c0b38baf0a5d203e30786d08e77176424046a78a4a074c1fc467f800e19fa352c64b0c26458c69e467f82ea00a206ec09f003a006c06e85459b3a14bc00e85d30bb2365c3258d9881bb15041b9811501ba24c207dc01b06720cd407d40dd822a0dcc3a180dc822b15cc2b78d6e81bb453406e40fb86da00248f340dd813e35d42a08373068a112c06e8d710ec245ec07d8d6481bb112c00d86ef0dd6179c32585eb1ae6176431f863d08be03746b291ad084d037637886ed0dd60cd4197842f0d2e2b841068242813f0dcc3358545009a027c2b88a690ce219bc35286a70d3e1eec06e83450cfe04548bd91a308961d8439d845f084e45346b2473b809a006c37886ef0dd62f24308880f0856301233fc66b0a36132c3b08115a29a35c206ec04d0de21bbc28d8bdd16ba134406e80e3018a25844f1834505f6141407c867f0e764a8c5e892b111da029c08a4a69813e15c42a2837312631f3c3ef87430b0d1b5633586f10dda0cbc193808901161db416185ed97be2ed45af409f8a8a007437886ed1ad617b436a8bdf096635ec498809f1b3124c6026801d14f11b5637686ef0de215142f68be9009a19ac00e851b09961b546cc864b0c22365c5e985d50cfe181236ac51b09960dcc00d86ef0dd6176c31e867f068917b600e8d6b0af21514026801b0dde1bac337802d0bda36543648d99002635ec5f7917b0ee6468c36a8d370bba46fc31e46d58cde19c400e86ef0dda2ec41048d970456174430345ed805a0074026866b0de21bbc28d8bdd0996004c546454592620dcc2a2854114d217b42dd869f005a15e400d86d51b422a7454f8d1917de4784554814a953f003c0b3836f0496117c3e64a9d805a006c29281bf14da0db41fc91f703a6346236ac01b249a367a2f6c02d0af2007400d85251b2a19441fc800d06de117c8fa917b1006468c30c8d99002617b46bd46198d921862328c01b0daa194254bc01b07b61b545d44a699262150433583730dde1bb428d8a690b760d1454b84cb17c62a662598d7c952f112c2bc87610f9e1d1c2f88d9e94d30dcc2a0893114d215e400e917b0eb60d143b0844b0be2365a546cd9914f31b246ca4a698cd6007437786ed0a3635ec26584b317c5288e511858c942f1d1c3e74931803a35ac2dd8d6e919b095462247e58012285a37bc335064e29dc13946d594da0db200ec01d0483069c016401d803a447467940fba34610aa00ec6d52342090400e8a69223a14fc07d87e51a0103ee88e802d234203ec00d852506720cd40c6819103a605441c08778803b00b4009851b09960074266467f8a3610bc265424181f61bb4375867f14f219fc37b853f234203ec00d852506720cd4016911d251229a402883d714da09040c8818d0702074c3bc424181f600b4536851b08464684266911d0a4a148419c8335119a074c1208085017e49fa466c0fb005a29b48d0801b0a4a14841fc848106e1090619a832704e214fc19c818d065e090421185210006285c06d922709020a9c51d8cfd03ca1bbc3088931119a0244562467f8cfe2a3237bc67f0dee2a3688e8d008def297437b4a798ba62d840c9869494bb177c1f34a158582272a4f3c169160d1f9650a87e48cff03ec016867f14da000a3f2c9e7176a1f9236ac0fb0de21bb436a467f81f61bc437686d50cfd28e600087018a360cbc06c92788cff4684335876d00024474016853f01f6272c950870101d6297433f8a15223603f46d08d6f0c262ccc53c4a158de21bbc3768a39176a19bc5af8b630a86285251cc6ed0f4a29e42a18a390ce2283a53cc6ef0dda2f8c3388b568cff19fc8d086c91ae6337425c87a50b4a455252ec06d14ba29e2380c335064e292438081d304e20a9c07e4a5d8dd603ac4a28a5d19b52a2e02781c894f31bbc3758be5176a2d9253bc5210116120253ac6c91add206e40d835293ef177c4fb4a718206012a21dc37108760eba536c339064e003400781d894d7319c3648c6e94d303ec37886ed0daa2f12533c00906dd03ee07d83e694cb06dc0cc4a35801a4a2a4fdc01f0105260e94f86f490e710c430f465197521bc437786eb260518568f0814c8bdb12cc21645ad89662bea2d4c61b0863201c8bd40fb805a069c37686f1003603ec00781631732166419c8335036606441c08baf06dd08568bc820681f72e1c37686f10b2e0f1407d85e1042903ee37686f10b2e0f145c380fb0bb2085610a857710e635d210ac6ed0de2165c1eb83c50c2a315a07dc6ed0de2165c01681a7078a10c45c382150b520ec43778335064e09c407d85a70b5a17b43288d2b1a1635a412a87c18c962ca2328cb870dda1bc42cb83b1042a03ec2d485ad1629185637686f10b2e2e1c10a85a916cd03ee19a832704e203ea2f6cb151ae510c601681a70862175c2f68abd0ba217542e98215170e1bc437685990b2e0f1407d851b09961bc437685210b4e2f5430a8b2b164219bc2408dad198e11b43c446158b4e1bc419c83350c2a1b246908d73028a12cc51a81b3031917b600d802d173217442eb923e88632e1c10a85a90dda1bc42cb83b1078a2eec6b842158de21bb42cc8597005a006c37786eb042a003c5cc816307ae17b40088ab900da10c495c45ed970e17b432885dd0bc2175c5e646518bda) (q (ReplayFast.packedGroup 6 0x34bc06c80bf12c6082404888ee8247146c33584cb022a15e4035801d0de21bb41b18d7b0b76000c02687a517be2f5414d869f1afe170c125821902450d8e08a8579050300b40358115003645ec89791b123461094216845f06e20f6c42b839a83d316ec6be41dda4061a0207dc3e1175901ae016828100361bc4377800f00d62bf41b1835d0aca27b4688406b8502003c0068c7b0a4a0ce40048083064e049400d86f10dde0cd413b8d2103ba0d8c1ae856501f6344404f806b143a280430981e883bb0a040078d21066a0c9c13b800d18f6045446981dd07ca3462140c2410501151e239825b08090a060168143022a149419c8335064e002400681250106063c3a1835906ba0a046048335064e050c57e82770a8e21f451d4547866a0c9c0a182770a8e21f6606825b1869151e37886ef0a8e2c2450185431615151e0f286ef07ca151c3088da085030cd4193814315fa09dc09286ef06720cbc6438b6b1b1e077412d81e5050218442a347438286045400e8a7500262bf422f8abd1b1235dc43e85731b2612cc21687b7084a1d0c1d04abd828629d457e836313db0ce419a8009031e27b46164a7586720cd40a18009031e14940068083022a0c9c13b8a7506c62af404f806b143a280457c8c9307ca368257cc327024a1bbc12d861303d231d255ec01d06720cd41978327190e36245b58d8f0ae6096c8fa912522fe30b253ac00d003614941fc83688bdf094c1034115805a045400e801b0a4a146c0078c2107021bfc1b683d907f201d45c64115805a29d400685ef037e00746b5801b0de21bbc55e856506da35a41ed8d6f022a013a55ec02d070230822f7c02d034e17ba4fac29b13e917be6b4809f1a1600746b586f10dda146c19a832719562af46b785bb009a2e142f7826f04ee01440098d75099619bc5bf45ef8de22be4129825b1a5617bc6b94abd995635a4685801d1ad61bc43778335064e2af41aa8d6f0b76013457e8d7304ee096c594861116312bf600d86ef0dd60cd4193864124f618f255eca75001a0c9c03381210006037c0ce404f809e499a53acd0b00361bbc37686eb066a0c9c55e8d2b14ea35d4297820510fa174c2ef82c10f2235cc1388d711aca1a5c0df8255095605340f287530ea246d48b4842d0856081c308918e94eb320c55e8d2b0cd6342c28d8335064e32ac137825314ea132c07e829b04161dac892917f1add29d60f2802d002629d46b94abd805a342c19a832700a235d455e80131ae635bc3648cab04ee2bf2570cb59018e2572504c69f14121a0255ec51b00a2132c6ba8c83003a35ac00d86ed064e04946558abd0576334441a810313be1a7c6b88ac58bae14ba55ec51b00a2132c6ba86ed0dd62ae46688835020627844ef867113592ae604380ee95670aec2688446956312d42154059803a15cc02c8d94955f34cc5208bb88e1b494438649ed80360db453689ec955b00740458b908c33003c0b2443188621862555d27100052aa60cd83ad153f0a6c2558680953b0f6c9334a8d820206fc0334a79809a15fc0084a698456112c306477b809a00442dd877a948f46748bf49b588da2bea4b0c04b038614aa4a6c1c3009524c626283ac8f9b19bc4da4767876215162b98b14869736840098d7c828f0f8c5d640d781ae000a06ec4691055030e308834a813f00b40a3809f0186004c6d6801d1b3a03741b98335064e1f3413b87670a891f361b9801b001e0db404f814706e61f320edc573225d030e1b9809f028e35d400d80c307b60db40068c9707ca3692061c373013e051c00d80c306de002461c40c3813e03740a383730e86076c03589310f4e468c6c3851b099635d422f80c30f42337a061c525010e0aec07780ed07f200746ce86f10dde01746d281950b76030c5c94931803a36746ba8573073d1f361ed801d1b3a35d42b9874316291946007836e8bdf006c37786eb1299076e04f81471b0e00746ce8d750ae60dcc00d85ef0496076c0078b990d4e0db22f7cd4522f6468c5f78773040e331c11586ef0dda17bc6d4860d0c0e112c2e8842908da36b22f7c22f1a89151629f801d0de21bbc37685250a360ce419a8b2f165228042c0857f031a291c58081b107b1051e2a2837300360cd419381150bde14bc02885d30bb234ec6cf8da123ea449440186511a3207841388205239a1e440df81468ca3006c292800f06de0db422f83f904ba092c4b445ef8bde151408a8a5d01ba0dcc2928a970ca20fe4006861d8de21bbc2dd801b0a3644bc8fa91db0eae499c2a581bf02d21e440b18205099a332c68684b517b917be2a2811501ba0dcc00d85251ade16ec54b865107f200341b7845f0a5e176489791f51ae6476c3ab880324ce152c30e81bf02d205140b18d0a80d714fc07d806a8a8b0dcc00d8545001e17bc1b646a584ae1f322f7c01d0036149402886a71b2a0fe43988d3702ce016414d92a48a8b03741b9801d00361bbc37686eb066a0c9c68a82050a5e014443e82c10ba6177c3c88d371b322f1c13886970336365c6bd81bf239a2cbc50084ab028e1b0c3a98ac5236a17bc21540dd813e151408a893101ba12ac2a0804d0d4a027c08a8931005a14fc1b98339066a35d4295914f12c203ec0c783db144e0e7a4b0c3731872002495180288d4b006c37686eb0a5e1a5c02885d30bb20a6c16086a5040a) (ReplayFast.packedGroup 6 0x148419a836f17a2275c5ec8bd707020cfc2de850505f6489c5db86cf11c6137424787ca83b704b401681a71b1504b608a80590ae6193c096839f084a04540ed80588c9f01ac04f80e1005e1bc437789e306c600bc016806b00361bc43778521066a0dbc5e88381014e489c47643638036148452e873b0a5d038619380e1024104b6016802f152e0e040d380590b76309a089c12d013f00bc02c8123005a1bc437781a71b26027c1b1811317050d8e0168381024630e2096c02f005a01ac00d86ef0a420cd4193805114ba14bc2ec827309022c041b885c3054d03c68fa875713d5035e48480a5114100be09680d7024600b40358335064e000c01780132516022c1398a5d1b5a337c3098c39144e1d840918d45022a01642b98335065e36a4121822f22da45d40668988805f006c078923301e201ac001802f025a045402c857302461db46c38363010e03ac6a2829b0e8645b46d4436380d6000c091811519be12d41b191bf005a01ac00d86ef0dd60cbc19383710c7a2bf4320821d0d4e2b4a1b1c02d022a01642b981230f6e109414083a081e301ac0168003022a01642b981230036148419a832709020dc41ed80f104e6021c0288cdf1b0e0d8c6d640f1805a01ac00d852109020dc41ed80d7022a01642b981230dda03c46c38dad08da184c58e87890afe2c52078c02d00d6006c290848106e2170c07880d70dda0cd419780510a5e0a9c2e9864f0582090c0cd81b119fa184458e92b3158103c600e801b0a4a148428d83d901e214bc2e985df08ba0d1a327c02d00d6006c290848106e20f6c08a80590ae608146658d0d06c634822e1c06b00361a9c0b340f1803a149428d83d901e116fe4a589bf018e2cea257c8f912ee032c4ba4433885e1332017c02f00d61bb437584330e021a5a219c06b0a360cbc555402f8a420cd405f8123254200b403580f1005e1c2461c4281944e30e20d0c44d15b504b6193812100d603840168123064e04942908335017e30e41c0806b003a149428d912701e104a603a8024822716ec6d240f1824603c401641118582066a087c46d1055038600186ed0dd6038406f869681e31bfc61c40d7864e0044951810f024a048406b82d501e1035e00e85250a36016400c83d9007e01340088581024601ac08a86ed0dd61b8406b80331152000c41a812d092a038406f8089081a1c6c037895f0d2e1bdc3838d87095e145206bc6eb01ae247a078c01d0a4a146c02c801907b2031401f8011009a048c016806b003603c427280f90e822704963883100de1ac42f385e9022200c40298ac30865044637585210a362234945845c821f0074292851b00b200641ec804d0022160409186eb0dc206842e18113117222a445d812905aa139407c80310e8227049058849258e20c40f5840d00de1ac40878111063a193c37a41138b86068400e85250a36016400c83d9009a00442c081230dd61b840968287092a044c140810f02221e9441a82d509ca03e44e0920b063a16fc37a4835923e00c442847a58222125409680590032004402686eb0dc207ac206871b0dee1cfe38786fda58e01ca37bc4e509ba252419f8952850325e4489803105aa139443380f90e3627044de8831067e1ac42f489d08227170c0d0801d0a4a146c02c801907b2013400885810dd6044c4bc891300620b54272886701f201bc963874082271254143812d0a4a146c00e805900320f640268011022a15cc37080a5014e07942198031050207ac206806f0e2e4b1c928811310e6194a089c6ab0d521b74089870e850312541438059002204542b9802d00d61bac447885105aa139400180f90dee1cfc307801324a2194c14085e9105510ce28d8059009a00442c0812300d61bac290891f14b20b5427280f9138220c435885e70bd2295c001843308b9170e292851b003a016400c83d9009a00442c0802d00d61bbc37686eb006600bc4bc88bb10d60294053871b03ca29645268baf06aa0cfc3028a5500c2295c02185e91921068628d832f018a49e402c804d03421d842e186fd0c9630c237ec02d034e048c00d87f31b25170e0168013084601640d3804d1b1e16ec1a541a1818a004428d84cd0b8606842f48281022a016400c8573005a01ac00d86eb0fba12d419f8bbe8b87045402c8573005a01ac00d85210c1e12041b883db05020d8e23687da8343146c06284cd0022048c08a86eb034212d414041a192be23ac143849503410a060168059034e01340f48d7680b3007400d81231b3a01643f98d7a80b300740918d9d022a1bb4375828100b214ac8da87a119ae0b044f84281803a0a046cc846d196d0a06091801d1b3a006c9194123805a069c091401994f20062091c01d050236540168123002600741408d990d922ab40358002850300b4091801308460d8c60282810b861b562dd86fc8b870d8c09187611b3d0d8e34f8123050201ac1b185bb0daa000a1b1c02d02460a0421181150af219ac28d834b0c9645ec3ad85f30be208ac225822f1a76022c2f18ab3044d0a060168123002600746c48d8f06c6363434f828100210d8e3b0812285031b246c54123824635dc08a84b30af20a046bb41238246170c1b18d7c8e87006c37786ed172d170e54c8114824704542bc806b003a1bc43768521066a048c2598bb5106a35ec2dd804d0cde2d7c8bd82bb22d2))) (q (ReplayFast.packedGroup 6 0x3214657825300db07145634019805a0f9c009801b0dda148428d8335065e0c9c0078019033a059c10d82c30006036491f80890ba2090c22e80bf00da036c0728d2f1afe1a7c117854481cb0f9c00c8199033a00b4007801b02ce086c0018327065e0b0c072806d003a0ce40de80db1662058c91f863306de0dcc19a85d1048605a4009886508c211940d08d3b01e234ca06dc01d18c501b6016800f003600640b383e7005e067410d8003064e0cbc16180e500d70f1c1d64019805a003c0018521054e108c1a5848106960814016800f0026007443283e700360cd4193836f06e6006414d821f04e605940b481a725b603c469d886d22c50066016800f00360dbc1b8801906960a9c21181d300260074432802f07ce1bbc376851b066a0c9c0cd806b0bca055425584cf074a036c139816500da2a3c09c860d089646c20aac205054e00bc0cd801903a62924009801d0dda0ce419783ad076a2844956854d01d606f45989207096e03f657089de80d7004421183e700261bb428d85d7010e47bc951821d042e49b45a680fd0c2e337425b843e80330d2c153820507ce004c34f80190bae47bc10f8a771b4e0a0465f401986960a9c211820503a600b40078013003a2194017801b0a42146c19a832700d612ac26780e501b6066c240827306e20dbc0b283a506e605a400c867100da2a3c598815480db149419c89fa80d70d2c1538423040a074c016800f003614942908339066a0c9c2de829b032628e4240827306de05940b4806b0036108c290848106de0dcc193833504e60f9c2f28013003a2194036866f034e055696d80f1003a21946d081551a7516f61f3802f075a0a9c1a584230bca074c016800f0026066c50892ad0a9a29ac036454da3f200ba1a5c2a7040a0f9c52085d106961186009869f0846007443285210a360cd4197846086970f9c2e88a41054e108c1028013003a2194290851b066a0cbc1a584619b3e090c22e8cfb145a11822a2cadb1186024c4944465866a0f9c2e8832f1482090c6cf8013003a219401783ad076233ec230cb31028236340cf8b7c887f2ef4571809911d10ed637886ed0bd90d2e00883e70ba229041538423040a1bc437685210a360cd4197824308ba068469d844d1786339c2dd8b31155d068611785210a36108c22e86ed03410a9e0e98205005a0f9c00986f10dda148428d8335065e0a9c3078a410ba2176c1a58d2f1afe1a7c121845d045e2ba42dd81a7068a0e0472443b38192250a153c3e700261bb419a832f064e0a9c6c185d50bc602241218da71a820b0c66e869f045e0a7c56742a794920f9c00986ed066a0c9c1d98c8d1afa178c04482a7197621b41398cd90d3e040c4cf43b380261b5436480110d3e0a9c1b1c1a71aed0a9e1f38013066a0cbc19385d50bc610fc0448d3d197e09cc161825701f908160e9802d001e0f9c009801d1b2a000c52482051af6176c6cc86c9155908161f38013003a08142ee91ef043e366453b8cb7050311b45a64205884600746ca81bf07ce004c01786ed0dd6148428d8335065e0c9c69b82810536064c16180e506c60ebc1ed82a7040a08243b59137039236642e8824308ba2b6c3378adc854f007411591948503007469b8d9507ce004c0cd828106c6081411782a686c70f9c009801d089a0a9e1538d96840b007469b83e7002646dc10282a78ba236643648b908503004c017801d095612dc1d68cd7255a03aa102c01d1a6e108c00985210a360cd41978bb508561ef43b98cb7017e090c22e8207117e02944c641db94fe2a043378a7c825b46d4400412387b60d3a08ac54d167a162a089c3c716d103860b4813e813f1bbc376842914d2081a009c2411b2600b4017801307620eac1f98c9707b600746ce8da50ade006c2978bef225e1dcc8ed9267037e07140ce8d250536003c0b3824b0436082c6a24013805a004c0d38d92802700746ce802d1b4a15bc009809f14da2df40cf81988027331c00e8d9d005a36942dd801b0a5e1bc43778335064e004c2f185d51b5a35141398da904ae1f0204fc01d1b3a00bc0168da50ade006c6c3912f0a562df48ed91b5033e06640df926707b6014e1d78371095646fa017c123005e014c663406b93f600d202cc44d2361014e017802d00d6006c290851b066a0cbc1938051194a014c9458caf0a5e0d8c3c885d90ba60dc43538273197e117412182a7089a08bc55f4053805e0144016806b00360cd4193820506c632841b8812d04e6170a017c6ef0dda00bc029809f00b20d8c5eb4059813e014c02c8113005e1bc4377857f06c62f4202ac50505f649ca029c113024600b41408059022629e4029861708ca11b4307802d00d6006c22f837107b6140408a83b5076600bc2b981230dde1b8419a832714ba2fd40d387c900a235dc41e80e104e618744ce82fb0d9d014e22f8123005a014c2308055002629746d640559b0e04b46c140538246117c0ed802d00d6006c1b88059022629e42808115076a0ecc01786ef0dda1b8429287c90e1e20f496386d106260bec17c83f9007e01c4029857f156e015444a40538de21bbc4f180531121076e5ff812d17f9044e016811308be01ac00d837107b604542a28058825b006c37786eb24a9044e04f8363025a2fe40ed806b013e044c070802f00b2048c016801b0de21bbc37686eb0dc2) (q (ReplayFast.packedGroup 6 0xd1240ec05306720d12400c347075a0d0c24f84e7082200ba3e0c3ab075e0db431983708b1716ec2c547b3836616723a1c1b10e7a1c043a181408f4b1a7c2fb4789896627f23c0c9830d611dee0df81988ec3066c0cc813d02821c6c16b87608e870b5c3a1476d858203b23b0c2ff0e8707bc016474189ee03fa39dc4f301fd1c6e0a0829102791c2e0c2813c825b04b441b4709830a04fa380c1b10e7a0a440a04409801e102237cc41d0b991bc60ba86f08def1e3c39a89ea8de304f416f813e8ddf05dc09e46ed801e0dc2375c1af03351b8616b81408dab103c1fc42e1835e47fc170814082f7001c0bd815e8d9f14ec5cc46a789661872348c4690fb5195e2618a128c9f067416c81988c67126404f462387ca0e8a30ec3a3244210b22f6cb9f0c4614ba2f2c2af0335171e1e1837d005d170e29d800f033a058c0cc82fd0b7b0a2c2a645a1833a15340cc458d87ca15f61d1870b009515360fa82d90059151691b815e8a37002c28d4525826e04d400385248a5304c409982bb01cd14960ba80228a4304dc098851b83a6017a288c7bd085111c623591c488cb04dc098813511aa211c02188b288c3178c222443f8b32166c17184f50ce510ee20981f30b99102629d836c87cf16741dac59906c710642e6434b883a171a19ec0b306a61c9c3cc4339892e00ba19ac5e1044d038e18080e302410cbe11c8222864f01d40b5803705630b9493c42a783e20662140ca630c4618b429742478936199a122c50b0a1e144433882ef169d090614c8656834b492c0d2421b833a066416c81f70379081617385950ce907a626183ac83cb0f5c1a141e183320bfc0cd41a789d213bc22341a1807600dc0fb808280230044592418b8022220a0aac0111511036e0088a2a81b30044158409f80222202029c01108e1014600891b2809b00443c0402f802214a2016c0110679007612383290489006e2e685c703e600660d68198802700440cc816302ce06b4145833c802300bc00889f7005a00641b1802d005e004443f89f7003234340078d7d003a35ec2b7801b0a5e174c6bf85d91b06004c32591f50eae44dc5bc854902d20dcc0b18a9700990066008801b0a5e174c2ec80191b4e113400d802f002214bc00c85d910fe348400e8d99005a36841208d8f0b7615bc29591b5225e1d648fa8757001e20ac215845f09560dbc1d683730762045467e40198022006c29785d3005a19ac00e80191b2e367c0288691033606740cf81bf00a6069c5d040538ade00bc5be91f5076244dc54e83aa80a3004400d802f0a5e174c6cf801d1b2e15bc1d783ad07b60ec41208d8d16fa47d40cf9137033201360df926680330064016804d00a2069c6994051809a113400c802f002234ec00e8d37003614bc2e989f70de21bbc290851b0b76192c22e8bc0809b113437680110dd6014414d8697095600bc43f801d08561ecc8d18747009a083c68a822f106e36245988cf6809b1bb400886eb00a20a6c34b84ab0856468c00e8d9522f608bc21587bd0ee61ecc3a3820723f617d42be861300990146008801b005e14bc2e9801913ee1bc437585210a360cd4197805108ba090c1178209089a45a456e8ad90b4245ea028c02f002200746ca801b0a5e174c00c89f70de21bb4290851b066a0cbc117820922d245ec22e8243089a2b642be8ada803301440084013803a07a46bd4011805e0f9c19c8327003200b400981d90a3600442f18bcb099e067410f83af24b214842eb91a880270044017802d07e600345f583ae80230064009801d10ca0f9c0088d951a6e345404f85db1af603648fa852b224a46d48bf80531915036600e8253196d027e00e8d990d922982008c02d034e0042029c02d005e006c1f9800d00a5004604f80d908460f9c00885e501b60064009801d10ca00bc37786ed08122ee42dd912f17de14ac3ac92030ee646d40aa86710cde0824534842a813f036421183e70022179419a8019064e09c406d8013003a219437786ed1b42078468c81e522d62fbc29586710ee646d45978611013d004606d801907ce17440088d9f2576004c00e886501cb2fbc3b987fc80230f9c2e880db0032004c00e886500221a7c072877b0ce229bc8b140e580323474009801d005a2194017801b0de21bbc19c83350ace15941c38169031647dc0df81c5033232440d8800d0df1004600d86f10dde06842b3816901ca004400c8013003a21940178d1d225e1d6490191f70b4e05520d0c013003a219401780e51b1a16ec3e7912f0fbe480c0aa40e58032004c00e802d10ca00bc19c83270f9e1f7c072819f0b1a0ec41d683ab09560fcc41d81d905360672072c019005a00bc0098339064e066c0cc829b03b220ec1f9888881b7004c00e802d10ca0f9c017801b0de21bbc69d80db0ba234f434f912f0eb2480c07285651a6616ec0aac5890b0e067c1d88aa881cb0e0460c40db805a34ec00c8013003a350436481a7081103661f3801301b234ec69785d50bb634f450d8d4081b300b400d802f01b20fcc1f3800d0876006468680e51afa004c00e88650de20cd4193826f03ca470c94940d9803200b401783e700361bc43778339066a0cbc19381d9033a0a6c16180db01b2176c12c800324b200242b2818f1039036619c8327003207640ce829b01b103961298cae81b7022406ccd0d1afa) (ReplayFast.packedGroup 6 0x11f440c86a90ca920e629383370b9512363728133026e213c09385270c1e123429f812b10320d943afc1e303d6246c5868958891b183c0ed8d9b0dca04cc09b884f0262049c29383370b9e36444ac81eb0a8215fc1b289470b7e2064246833f12a11abe2ee808b045218e43af44dd85961b9434e81310266242c1768137109e168c0ed85230666049c293833714b61a5c4a28d9b159e173c33386691b22256430785e70b7607ac3578839107e4a7c1b286b104fe13744938ad38c022542567c1db026604c44858ac3986e04dc09a8ac3159e158c0114acf826e04d40124ac3800a32540818cc494b70c9435f869d026204cc48585a303b61884314892f014a1a6466241db864a19ac35081da916b07ac206847c913f04dc098885903d626ba3e5c131026626c40648940876704c409983b28eeb04c40998135113e0324456470d92b6031c4ee466d818e13944ef45a3826204cc09a88b5018e228a243c6e7050e1254386812a83b71474196866b0cea04dc09881330a4e251455f8abd10f6076c24381e303d6296c5868b54890f04cc49e851d065a19ac33a8b5909ca0b5409889ad0a0a0bec09a88d1026e21ec37181270a4e0cdc243831d06ca20fc40c920d0c1e168c5aa85cf0a7e19b45ab855d166a102c249847c8cdb04cc49e851d065a19ac33a8b5909ca19b409889ad0a0a04d4468813710f61b8c0938611092a2d2c3e486550816100c34f8b3501862d041aa8d528b47049c1b287fb026a234409b887b0a460ccc206895308fa14fc24a866716ad121e09889ad0a0a0bec09a88d1026e21ec37185230666049c141827b050e09fc5078af116ae2b3412f8b55081a168c3338a990c1e18bc5a4920d1696121c3e545a38a7e158c4088b350ff2124c3e4425f8a4e0cdc2af85ce83b71474196866b0cea04c40998945157e2af449e8b5909ca26b4282813511a204dc43d86e3024e149c19b85cb16aa169c0f5840d0b4a076c5a0825f07ea0fe401f85a30e931c3c30ad2c700e1168e245849316960d5459a425f8a3a0cb43358675157e2af429383370b962d542d2813710f607ac2d386c9026226b4099893d16b2139416a866d0a0a0bec09a88d10dc6049c19286150bce1d240ec81430b46283c0a78af1014a09ec1b3877504bd168e0f5828306ca168c41985bb0d691d2609b887b0a4e0cdc2e58b5503d604cc49e82d5026a234409889ad024e00fc4e881d30e922b3c2dd8bef23c2053468788f11a3d185628e832d0cd619d455f8abd168204dc43d8527066e172c5aa81eb026226b4099893d16b20b54336850505f604d446886e3024e2b0c1fd803f03a61d24567869f17de185468d4acf9aa6344c62280a719691d26052827b0e920462561c3f315861a7c644810319692b0e647810319792afe09881330cfa19c407e4abd826204cc33783b3876626ca55bc3c710e20eb4469805106851efe14482768b0b15dc14f84b919c61b242c2434d87c20d141a3837307621efc1a64ab391d600ba557c30d03b214e435f4aad83da06f2555c4ed24f10ac627682b09543074c0b1448d891a17a43294a9d80661d0254cc2950c0219a222dc45908b600ba54bc3c5075915f61f281c50af92a3e1b7841106e12a2616f823e9503040c0564a7f8bb21a6a53ec3ad081e0eba53cc5d30d6e1a6253bc67305ba08d44294a7589d20f62537c4130b99299e1c08a6694db0aec0cd4a6b89d20d1420b883494d308e42eb860a94c307540e7802c94bb181414a860a94b3021c11382890451295e1e383a88b7b0bf40a085bd027d29561f091232286338a0d3c40f0bbe069c2ef8a130672111a526c44f068929262b787ce9483174c35b8a3b90921a5251cc2630466088a515c31f056e219c42348e1a3b6499a08bc2ed054a238408b4a278a660dfc2b44a1d88020d0a50dc137026600da508c5750a55280e11c813e94030a6c10449fd8ade2df24fdc131026a22c405489c293ef11a42358cc093e31a7c8fd49ed88d6094c3eb49e3826e04c48f449d7826e04d401149d1826e04c400683f300c126fe1b980248a53021c29449bd8cb2181a4cfc69f1445267616a86b0931b148c29c853b090525e62f082ab0d290a46148828902c91b860c2802d035e1b840cd443389ce10ca07fc0e709da03fa4bbc38700120db24bac0230052107c36c49638052008c24c841f005d257e2bb8b6c92a707ac2068810929b0a1c24a80b925ce01c217bc04105ee04624a4c28b03de053c0c74929850e194a48fc08b0bc6247c9128228923f0c1c08e48ef896e10aa476c3c7068523ae24f849706dd085e10b814091d314641fc41bb837606e401648e3861218e435f48d585c61b6a469c3f3075520761aa881d068613bc1a248c38df22bac2e648bf8a7248ca45dc46b085107de0fb813c9173107c04148a982ca0c141448010914325343f54891800e2244149813e912b06c40cd489180461b2c33f488f861e0472446c6750c1521fe0d5887e8ddf064c3774889833606740d781ab11070744016488182ee0a5409f487f835e14d40bb819302c20bf409f8289005907860d881e090fb06cc2cd486d8a660624004813d03662a820f0c199033607843a1486b8d1e1a0a433c30d06060672432c4a509420d12428c305246d212618686be908f1a5c41dc69b0ba61b02400c801075520d60178499092e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15fc4d28285135220ec19f89a2850b04c4099809311fd04ae098813311fe0cb428e899d13661b0408cc5fd012626a2084c1190a3a0cb43af813702660154064884d107224fc20681eb026204644a286e3021213fc3ba81db024e0ecc34b84d91b36368c2dd8d9115861f2c143849508fa1f2435588170ca9046609980550192149c19b81190b9624fa08cc055019204cc08c8921021204dc42684ff0eea0cb428e83250d7e1a84142860f0bb21f2c24a82a309b2250c36085e7025624a431a8637101a24ec49592b101560bda08cc10900aa13fc064877502660cb428e8337064a1afc350860f0bb20a143e58495054613644a186c10bce04ac4948635155e18dc406893b007e24ac95880ab02310a8e02a8775092a0a1c09b81330192213420686e909fe049c196851d0f92205c32985e70d821a62142c3250d7e04dc09980c9109a10340f586e909fe1dd41998127065a147419b862909ba24ac49d80a504f632d42458cb90b762dac32c86c1197a2bcc1d9412b82660cb428e84d909aa250c49c85fb0d81042609b813300aa0324426877502620c4c17d8109020a0bcc4a2892b107218a449f87cb081a253202ac12b0a4e0cdc15181350256234402a8b57092a0a1c4a38133127a04dc43d8131135a049c0f5840d050a03cc0374285826a234409b887b026226b407ac109020a2532037c06f081a07ac07a847c80df07ac037410d83d60a1c16a828500df0434085831d091201ba142c2d509ca10340f58495050e11f428a81090e0e01ba02ac947025604d44688133127a04dc43d8131135a076c2918333024e0cb428e82cd050a0a0c13d827f141e2bc4566825f0c522d544a2840d0a0a1e04360866504822b843078b3509ca124c02a4781826a2344099893d026226b409385e70c0217fc5a48ae109be123c3c049478256149c19b86e90547172c5aa42858256254c1668285026a2344099893d026226b40ed85230666049c3c186fb253e160c4a38a0f01262d2415186690a7e05ba4a3c12b12a60b3414281db128d254e09889ad02660bec17989450c522bc2166c133025624f409889ad065a147416682d5159a254c5704947826a2344099893d026e21ec09889ad0a46049c18e8783253e143c59a8241054620fe0498b488a1f122441d42a38bce17f457084e50d610a1609b887b03ce07ac507825f16a904ae0ed81370262049c09985a30256031c164885f050a1424287850b091e122c2498495139e274c4dc89dd054613744a285eb0c4e0d940f381eb12de251c4ed46278a4604c4141827f12de264430082408bd7148c1998131107e20cc368860f0cca179c2fe85ea89bb0c9431386be854704c409982eb05de266c3148944850b04c409580c7026e217c16485a3024e04cc151896f03ce13744a2883913b61ba4206883d05d6266c31489dd0a8601cc38b8583050920f614181e7063a1606244807289bb168c14181370262031c42f81e70592049c29383370dc60bbc18e848900e610342c042a3826204ac063813710be168c0ed812702660cb428e84dd05460c4413d828704fe266c4ee899104be276c2068629128a1b34307862f13a61404368883d0f9219b44a9c5ff0d811b360988133018e18a44a2813710be103416485230666049c3ce866714c619b44ef86970a7e179c6d586b1105e20c456487c90d9a254a314c3250c521afa151c12b018e04c409982a305d60bbc4cd894514b62b3e192895c94b70cb428e83250cea1b0435f86372461257635f86a112b7176434c42a38256031c09b813110be149c19b82a303d616062e589da854704ac06384dd026e04c442f82c903b6148c0938365063a20cc244883b137216044c882a313ba09042f385ff0cda17ae35889de854704ac06381310b0226442d1813710be049c26e82c9063a122441d89b9128e276c1b3921306ca20cc196851d05461b043018093139d160609580910b450a8e09582c9018e076c09881330cda277c38e86b10bd616042f38991095e1b0c10082a2928f149c19b85610b9d20ee205807289bb04c437486e713b6097c4ee412b8b4604cc196851d0256257436084dd102b17fc2fe89270132254226ec51d065a04cc095895d0cea1b042e985e70262242c1768137109e168c293833712b60a1c24a84dd0b9e25640f5840d1076251c16382c51236249c2978a5b122e150c32a86fd1029296e1998337027206340a9819c928f04cc09b884f03d6125414386e70bce049c192836510322b3a41dc1330256257428e832d0ebf20ec33a46a98ba61a6a26ec51d065a19d436085d30d36123619288f10d7d04ae098813312160bb409b884f0b46149c16584dd12b60a1c24a848d0d5214fc3af869d0d2e125414386e5024e0c941b2881902551aa634e8287092a123434b86e5026604dc42781270a4e0cdc19285cf12b207ac1b2831d10321224354812b94b604aa354c83302660cdc29385cf12b21a7434b81db026215044a386a9025e1acc2f484e112a20cfc2df46a982660cdc29385cf12b2206409b884f081a125437281311216049c3548515021601ba354c495064a1aa4567c92914b7183c35f448d8dca04cc09b884f0262242c0ed81270a4e0cdc1928d9b091a1a0c4a2850514b614fc2e7895903d616ec5724a5b826204cc48585050dca04dc4278127107225640f5840d06ca) (q (ReplayFast.packedGroup 6 0x26b438381330a4e0cdc192809105f625142e686a10e321afa048c13511a206a43868495021a0244079813710f601540938527066e0a042f4c53f0b990a06373857b0f1a19545ac88190b220d940f18a4a8353043404880f3026e21ec09a870700aa15ec2918333024e254c0d48bfb0cd214fc4a18b550f0a15740158c2e83531c1c4a9810d012203cc09b887b026a234409889ad00aa15ec093813314f20c4c4a286e303522d540f5806f06ca142c247883316921ad42fe8b58835304c4099870700aa29e418988851289043609a88d1050e09fc3868acd021a180441f410d826a2344143870d04f61f34291828081230cb428e85e7021a2d64339813511a2148c1998325012602445a48acd08ba090c04585df152a284c297869b0c761afa086c10d0e1a17a45a487b1026e21ec4ac8a4b03c603cc02a857b067e06a459a850f0ec504362f3813710f6256452581e3021a2d5437280f3026a234438385230666049c33489530f0a15745078b350506143c18e47b1967604dc43d840712b2292c0f187b092b3179c4ac410d8dca04dc43d813511a204c44d6870700aa15ec2918333024e0434206870d0cd214fc2c0c6c50b021fe24acc13511a225640488acc92b30154199832d03660922079c0f30e0d251e35a84071305250e0f5840d156924ee0998137109e24f4383805503c607ac48d859112411ab626c86ac9077163c55e479b881a1e6c36243b9880e1bd43b283b8823304c4383892b0132032408c877481331c1c495877500aa29e42f3857b026204cc1898945107617f42ff89390132249241dc131026623fc17d84ff026e21342918333026a0ecc55e84d90d5a209c417924515921b4430786670a7e1b1441d893e9257015453c85e70e0e15ec2918333026e04c40998135019603344258313128a19f427e82ef12562444165812f104e20bc9228ac90da2183c333853f0d8a20ec486492b826204d409988990bfa17fc483809911f5205609881330e0e015453c8313128a168c40a8abe924304c40998959018e276a423c13102661c1c1928683108e2512466c1310266245c063896e910b2044423c5230666199c09b81351077157c2ae802b186e30cc3648c2a9023149c19b86590b991c36383870d16ad03f63838131026603f2406c52306660cb428e80930122090c22e8aca832f06cc0cb470d826204cc38647cd8e0e04c40998af11326032449547818f9e1d7e3a385f68e0f0154098813301d6272c62146db8a7214ba358c6990d2e176435f46538aea2a2a30fc1370262271444280411525169e2ed92148b4b022c297898d0891160e364861e8aff0f341d6448d8116214c36d844686270c9435042f7826e04cc01a4055826204cc075805519920154098813301d604dc8ff8c42850b19642b2425fa26e16ca0edc4b3229904ae2b8899e821311a4466405b80b619dc33889e080b71f344d64055826204cc02a805b019a032c41c890d026a2264192812b04be042435f863511e218dc48488fd015232e465a85bb1961042612f85e702560424099805500b6033409b81310196212c41c890d081a07ac37481351132076c093832d0a3a251442382ef0cea366c6d189110b76136416586b11b2220c441985350a661f241b28d231ac2122c249828304f6101212fc12b0a5a0424099805500b6033409b81310196212c41c890d081a07ac37481351132076c2918333065a1474360825f12221a644a284d90596366c6d182ef0b760a146c884950a621994487412b821204cc02a805b019a04dc09880cb109620e4486840d03d61ba409a889903b60cb428e812b0d82244426c82cb04be251434b82ef1b3615fc4818285091e124c48382cd867e2402142c131026a04cc44c8523024e1b7c23e924504f60a1c36888fd121e183c531425f8a3a0cb43608ace848b04cc09881351132122c24a890909ba243a095c1090266015402d80cd026e04c4065884b1072243420681eb0dd204d444c81db024e179c095891109b20b2c35888310f92123c2458495120e2424487860109ba23ec4a2827f048904ae28e832d246219d2084c05500b60334099813101960c9427d84fd121204ac4a2405b826e04c429383370212216402d840d0b9626ba02dc527066e172c02a877500b61f2c24a8127026204cc08488ff09b6097c142894509fa0bda142c0550eea016c3e5849504be04c4099810911fe136c09b8859024e149c19b82850a2a172c16642f78a2a04dc42c82cd913e0a8e3838072850b0154098810909f626ac192812b8d7e18d4318852e80b7097c098810900aa04cc142805b025613ec27e89ab09ba251212fc131021204cc19685270a3a0cdc37486e30dca26bc4a289b30b9e1234360405b8262042409988ff00aa1dd40ed8523091e122c24989a91356268c26e894500b62a640b6c0911315016e12f889f026226bc26e8285026e2164196851d066e0c9409a853f0ac625ac14180730e2e12242c187f902da20440a185a70b4a25ec4d381d900b6211c0118c3684bf149c19b825e850b04c409b88590a4e0cdc206840b135e268c12fc55d0b9d04ae02a81310266042447f84db026e21640938527066e1f2428a88310e0e04ac4d785cf04be15744b589a303ce20ea095c055026204cc08488ff09b604dc42c877503b60cb428e81eb0256179c36083b30e3a) (ReplayFast.packedGroup 6 0xa0c09888ff0666148c334853f0af6040c07a893f0d8a4b4c3fd40f5826e04d42ae802b181503ce09b8133109a24540f383330a4619a429f871709121dbc3fc85c5127e157449a80c789260de2048c3330a4600f404c86690a7e1c1c09b8131026604d4066884b113223dc14181e7012224342ae802b120230ac063875d02dd031e09981370262212c20581351132124c29384890efe01c41bb803f06920fa41fd8904812304c40998707007a033409b884b03ce01542bd840d0b010106383803d00de0ccc29180990cd214fc02a857b00820904063813702661dd4426893f012224d2063c3330a4600f404c86690a7e1c1c02a857b026e04c40998135019a212c44c890d1202024620686c5092621da037c13102661f2c066890e808300f42918333026601044a080990f09010601e87070a460ccc0988133019a243c4958784807b1c1c2918333026e04cc01e893d109e01040f381eb122e2484037870d0f0a157c408866680df015401e80410e0e04cc49e8137109e07ac490893b01fa078c48d85931296138420381e7122e077c4918319063604c44858135114615ec1998127064a125403780b9014a029c083892f12aa1f240a786d3106209dc3c38927042218ec297406f807a010449d80fd026604dc42781e312360154383893d03d624842c9894b09c20c5c2bd872b253e01bc35940438206042c96580b8808304c4099803d121604d44518137109e24f43838043012200fc081804112460a040798315058a249c07a870d092a02e402a8133007a010c048803f0262242c09b884f0082248c140893d01e60b1449380f50e1a1c1c163891b0b2224844a2827b0216031c176857b0e521cbc9228ac904fe17142a188cc81e704c40998707007a010c048803f121604dc427804112460a044a286e304f6042c081893d05da04d445185230666049c0d4870d01e60d9c37d92450e061b4405c860f091e19942fe895085030cdc1928aaf09f21a8213fc133066e0c94368861324de24ba13dc133007a04c448580910e0e040c021893d05da04d44518127065a1474335829d0ce60c4c4a286e3102a1c340d4c495050e1cb2097c7030171024602180c7026600f449e87070262242c1768135114604dc4278127065a1474097866b053a19cc18989450dc620543868287012104be02180c7026600f449e813112160bb409b884f00aa148c199812700e2122409781a90e1a1994079879d14f2249c60082c5063906a60998137007a213c0638071091224f4098890b05da04d445185230666049c19286e7050e253418e80a5014e0b144978955124e09cc13b848104221692097c133026e00f442780c700e21c4c9228489127a04c448582ed026a228c383860f025e1c344a680a5014e041c49789550da218e44a2412f808604cc01e893d0262242c176812701e606a418e82c5124e03d4310812e835304cc38381310dc630044a28685025f189429740f3826a04cc01e88a304f609fc49789270c5203d2021c0c7026600f449e87070262242c1768137109e03cc283806f159e251402180710e2604bc922880e825f01bc099803d127a03f416586e50262242c1768135114601542bd85230666049c38a8489253e0c7409782870bce19943864043826204cc38380f3007a03f427085bf121604dc42780550a4e00fc021894f078a0fe2079c0fd01e601be3358325026204cc38380fd007a01bc49e40f3826600f449e82cb0dca031c098890b05da04d4451870700aa15ec2918333024e1acc4138831106649141b2827b050e09fc497870d124e18a44a285050da21f24307848f15a61992063c133007a24f4098890b05da04d44518137109e1c1c02a857b024e0cdc289850d080e103420185bf1242253c2c9858f01fa247406386b310660d941418287122e1c342af8a6e818f1c1c0988133064a19ac037c67100b71a844a2403d8e0e01bc063805b007a03cc098813305de2514175899b034b0c9435086bf0c6e48ca01ec13702621c1c03780c700aa04cc37486e51242277c2c78591007a2fc202dc13702621c1c03780c710be0154099832503c607ac25789210b22257409b81310e0e01bc063885f03d6248402a813303c612bc2c880fd0d2e016c4e58c7081e704c4383806f018e0b242d1812702660cb428e80f30a12142c245848f092a124c4e989cf0e1a26e426e8627128a0d942f5866b157e17f433940f382621c1c03780c70b4601542bd813301e609ec143827f13361c344c88629128a03d407e866d0d2e2afc38e8831104e49140d2850113a618bc42386cd1241069609b81310e0e01bc063885f024e1f2420686d11242183c42340f58a460cb428e879d0bfe29fc33940f3826e04c4383806f018e217c16485a3024e04cc36e8783063a2b2428789b901e620f407a81a508fa138c26f85bf067e273a0d2c70700de031c098896f137201542bd8527066e06942e089210ac217320d2c03f02621c1c03780c70266149c19283eb138a0fec1aa835713a614044a286a10d7e1764086c4f90d3103d6093806f05921e0c079813702621c1c063809110bd03ce09b81310e0e01bc063885f059201542bd8133080e10342df89210b26069425740918c2a1b72037c13511a206a438684950dce0434079813710f604c44d68707024e02445aa81eb081a03d403740918262))) (q (ReplayFast.packedGroup 6 0x1b9c0658137109604d444c8287018612bc02d8945092a01542bd8333066e0c9404c891100e21c3c5648591121a07ac3cd80f308fa14fc47b82c50d421afc47d8685027214bc29c818c81870b1c0f1836481330104383803d0086032c09881350266033444c8287092a04dc42586e700aa15ec09382cb0d660d9441881eb03c61f2448684af080e164c481405b80821c1c01e8043019604c409a8133019a22641438495026e212c37380550af6049c33e84fd05de016c48884d905961acc41888330f920d94203840d03c6240c4868593095d016e02182ef007a010438380cb026204d409980cd11320a1c09b884b0dce01542bd812700b6135c26a8903120e163c2ca890d095e0b1c048c9430a820b3202dc0550e0e00f402180cb019a01c417784fd0cfa1b1c0208131026a04cc44c84950dce0ccc093832d064a1b7c92286d10c1e184c30888fd1212016c291848080e304cc09b81311096101c20689030b1e243202dc2730bc61a6c246404380821b9c01e870700aa15ec09b8131024e04cc3ba849500b6179c53c80430192136c42c8313128a13f4048840b018e01c43e4831703c620c435a84af0b220eca048c03d026204cc383805500b629e402180c90626251427e813710b2136c2f380410eea1254373857b024e268c048840707721f2425c84b5072e0e6440b8d85134e24a42ea80c30a5e0d5c6b04091807a1c1c02180c9026204cc02a805b14f20c4c4a284fd09b6179c0208775050e1254373857b0a4e0cdc4d280710b1e0ecc2f4878c80e304c409b8859024e26bc44f8098808704c4099870700aa016c53c8313128a00f447f84ff026e21342f380410eea0a1c24a86e70af6049c0388091127e010c18b81e31232164c2c88937128e0eca021c133024e1dd409b884d026223fc27f8091127e0bec021840701ea20ec49b409183d61034021407182661c1c02d803d0eea136426a83b31272180c04a892480b70154383803d01fa0244064813309ae24dc26a8939026e213402d893f081a07ac0208775050e12542bd8071020602e437e872e80e304dc099884d081a07ac03884890ff21b142a0833f126903f609b8133007a1c1c04880c9109a016c49f840d03d613fc0208775050e125437381270085016e099803d0e0e024406484ff00821dd424a86e700aa15ec0988127064a041c07e870f0f921ddc41883bb126e163c082805b07650416083857b0266164c2c7891d0d660eca07ec03d0e0e0244064813301fa245409b884d081624d42b0806e81fb0154383803d0192041c09b8133109a13fc0208775050e12543738131024e0c9407e8407126e163c1d9810500b719ac337805a820b03240998137109a049c3ba84ff020e03f420389370b1e0ecc2c9891d03ce15ec07a86b3020a04bc41641078266136426b83b30b1e24da07ec1e70087010c3a440f5826e04cc426857b024e143420389370b26163c48e83b306ca20cc35940918e0e00f402a8137026204cc42c8091128a041c07e8407081a26944d7858f0d2e0f5c6384091826202444b5813710b2010401e870700aa0c9407a8407081a26944d786bf0d42163c4ad40f58eea04c409b885903ce04cc47f84db092a1b9c2bd8127065a147419282a310661fec28a84b10e3a0ecc339868501e626bc037852f0a621afa079c5430d890246098813710b21c1c02a81330a4e0cdc048889f03c612bc2c989a5080e041c07985cc812300f4098813311fe136c09b885900821c1c3ba8287092a1b9c02a857b024e02444a284fd018e268c07a80fd020e101c2068403134a26bc4d385930b1e10ec25783b312f60b4435982f9168d041e383803d026204cc4a280fd09fa23fc26d80410eea125437380550af6049c196851d0f9220c438e83b30ce61a6c2f085df101903f6196851d0cd619cc55e40f5826204dc42c81270a7e158407a40c788161cfa048c03d026204cc47f84db026e216402087070eea125437380550af6049c04880c70a7e03cc07ac79b135d03ce19285550d7e48cc35040c7826204dc42c8527066e031c2e689ae818f049c04cc40d0e7d0246098803d064a13ec4d586bf0d4218c431a810c80df149c19b85cc808300f438380550af6148c19981370262010406480cb10b226c4048806f048219a43c289a30a7e26bc44f86c50a1e1fe2037c091007a1c1c02080c90262032c4d88527066e01bc44f80938abe1732037c5e700821c1c01e80cb019204c44d8811907660b5426d80550af61ad44178ac9104e49140998a790626251455e84fd012204dc42c85230666024c18886d10c1e199c29f855f00de17144d740938bce0104383803d0196032409889b102320ecc16a84db00aa15ec35a8833106204cc53c8313128a1b8c048812706ca024c17a87cc812704c409b88590a460ccc28789a30ac6199c31685ec812300f43838041019204c406589b1026a22b44b58091012626a4300816c81231c1c01e8041019604c4064813710b2079c4d880550af6148c199866900de01cc098813710b20ccc291866900de14fc09a88ad03ce1c5c244876f0ff217144d7855d018e268a037c40d081626bc2ae89a2808300f438380550af6148c1998137026601bc04c8669008202443ba884d01ea03cc206840b127e157449a40f3826e04cc426891503ce03cc03840f5826e04cc426891503ce) (q (ReplayFast.packedGroup 6 0x1ce60e2804a8e5f0b5c121472d8da607142b788e10e9d1bb653286ed13951cae08183e50df51ca62b792668e3b00bc06d8455088119c62b986708e2f0fc401746278c4e082a083c107004d1c4e2bb870f87ca4552386c5770a551c1e26483ac86372124264831a8df7071437d47038d3a21a237dc56f0df51bf603a80368df72284933435f86be1fb237bc1990ddb0a6c97c46e988da095c479825c8dcf46d440446e58c9611b435246e3833e27f236fd19d0da51b761f989d10f811b4e129917e8da305a407841e7875e079c1d546cd8c860c2435041e7874a102431981e68d8b095c2c1447988f20dba120c24101d51b0e7c1808b1ef90d2e2e4834b03fe07f401346b588d62bea359c0c501190a3e14786688d5b0f8c4b8879e8d1f3e0c0448f6e8d1b3f1404490488d1307144be468788d61e82342c3730fa919c62b790928cdb47ac27b4319a3c21dcc18c46118206184232ac56f1df119463288e8701163a2a328c089010e3afa31dc4f7238222ea172c2e5033518e62b88a088ab715bc52491b122da1d1c2ad463184a618b63a98771063118a68c382068c4f035439c87708253127c25181288c43130c1d7461588e6095c19e45ef845e17ba309c2532315184623980b28bfb06fc90890508bdb13241d745eb88a211022adc29b0956156c2fb45e98ae214aa2f3c1bf0f210e1e1ed83868b8f06fc36385b68b8b094c2e240478aba02cc023814c8b8b02cc39192430f2a1ed41bc45c380ea008a2e0c26502cd16fe3cc87bd06f116960b18167051606422d1c5a30ade15d483045a3a0ba15c483345918dee0d3a2c7c25724c9041603a80010209160615e819a8afb11ac25a91c4820b04a40828026817b02f4011456384d625a22afc1bf22c915762358352870f11ac1c3455388d6472c45d4283836a0af4908828314c1151618581208a2b113441544f788d60d4205ec0bd017e129c0134035806a00e427b92788a2700b4291847e8a1f0dcc22f81a88a1b0ebc285c3ab09d2133a284c0350fee00ea283c2950cd114062bb897289ff0b5c09744fb8eb617da27cc69f0ae21e0226fc26b02c1137625989f089b70b7c16b819a89b3007412482bd051204ba26ac08b003912c68c08428895f0c140084493a46a09721e0c2fd00590bee1e082fa891f001c541448d85b649e2245c68b05ba19ca244c2570429121e53e802e8903001c0b2447d9582262405388bc88c3001c945443b8876263c05288c0851b0a3405f443b815602a4455443187c21612205c30b0249100e2b7852a87ff0c3435043b781160eda1f5c19f0536066a1e5c37303510eee25a83a0877333c405843b784d608921d9c08b04490e6615e89ca872f139c27783ac870f12ac8e2437986a60dde1ed8967075d0d9e15e811886cb067c3bd41a7898607a40d383ae869b488c214432f80120e1c1b7431d85761f0a18dc2c10d350c66189820a862f0c5c2bc85711ec10c5e7b285731ed50c56259857923610c4e0a6829b07bd0c4633b85f6836b06d42f242fb879600ba17cc29f096e46da17ac633075d0bbe2bb834c809f15bc02742ed8aea10c2061c28b01850bae2bb857c81e315bc07842d382ea2242168c5e314ed0b3e17f8742859b0dec2e340cb881e032a165c1d10a890b262e186ce858f0ffc1db42858a620a12162c00b15410a8e2f18744853b0e34526429783661d82141c5d714710a062eb832e84ff0aec55c427b801249fa122c303008509061728a9c840b128454c41e78a761bb20f1c53312ed077e1878682835314ec32841a5811611820b7c30310d505b627a8204825f178c54a41198bc6214a086c1b30281042e0b2816702e605c44414107804a041614b80be81fb105404040f585ce13c433a40f3878a1bfa065c411068503261f481c51889031e1548a6081870c1413b409988e60d42048c1c522fe15bc2db8071a3b61d3a037c4eb0ce5016e16e86890ce501561de834308220eaa021c68f0d41010609981370262212c01e890b008220e4486840d026a226409383250d421afc34686870c1e244426c852f0c4a18d431b890f121223f427d80a91972121c2dd8cb4808304c4099813710960c94020840d08162434480806f0aa614bc34686a0808304c409983250d421a1c48884d90dca1a34122812700861fe43e484fb00822422021c13102660c94350868712221364372868d0cd61afc2bd8245024e010448484fb0f9220c435986ad05a60b3c2f388f911f6010c48688e500dd010e09981370262212c2918333024e0cdc3cd853f0cd2243c07988f70d8604e4106818d0a72190a020c0710a5d00f60988133064a1c1c02d894512ba04c4099870700b6251401e8043019a032c02a804109f6242403884f9062501c619286350d7d0156335831280831c1c01e80430196033409881330082016c4a282eb034a23f2020c13102661c1c020803d0086032c09a80cd11320a1c24a813710961b9c02a857b024e026406184af058e01c426c84d709aa244448189070b1e02444864071906615ec09881270266145435980711221030e09981370262212c09380c30a2a101c20689030b262432061c1310266031a04cc0410e0e00f402180cb026204d409980cd11320a1c09b884b0dce015409380c3095e0264063c4d909ae24442ca890281331c1c0998131007a010c06681270082) (ReplayFast.packedGroup 6 0xd0a07dc57701f512c62b784b093870dfc1a2418f826e04d401180250722063a4dfc46b08e63602232c52707ee04c44ef8465160a02944e145479a4e151c69f440584a6096c69f418f866604dc19b813502d2063c4df840493bf27c46a389df1aad27c61f183e91ad921be09889fb1329187e09b813110de187a4efc3e107ca31fa4eec13702620f6c1f28061180d276e09881330a3a03a407382c10995274e29b91fc939f04dc0988527001626f61fa80609373017c032800d07e926ce2ee8224936307d40c749af8bae2b424d6c6c90b6126ae277845c8c8b05cc118813e89ff219433341f7830207dc01544f1934a02fa1dbc26b09fe0eda26fc53909bd12f632286c1097a13c44ae49a982ca07bc0b349a785260eca4d2c49d094611124d1c4a30519267e7a38f4b07c23d124cec30505fe0c8418f8249047e175c114433585c619ca155c2ab066922464ce8feb1122435a4cec99b21c212e47f6499b896a12cc7f94991836206524c7c1ab030204f22dec5d7047216f24c6c4f308b90f0614483c0895f0a242c084af2421262e53c84e709990be622682f8930714cc297447d887611f24becf2b1ebe12e47b3497b92ee3f3c7e184b31f8125de92084b9096e40ea4b9d0671f9212e4820496f8fc211ac81b496b95660fea4b3c2b32475206640c90a31fae12e48464819903212dc2598fd4903320647ee495d8bc6022c2234487872e121a4adc4131735256627483a509a1142e28584d292ab164c58649538bba09ac29c86468f7f04bc3df811892a33f1c34f8fca85cb0b94073494f9f9a1b247e4494d89ce133a4a5d269099d251e0438120928b13a41d54943825e08a42f084d2928306bc11a8140927305c449c493f8242017a1d9c5e30765057e005815e823b021c08e493d89e649e249dc32b24f124e60d5813c8b7b16f411349378baa00044918444926b1754223492f840e1dac89a80989257166c2cb82e709e219ca494c5d508ae1112493c52d075a111c22484ef090f125c243433989ce0ce2491c9230689249653e928687771e8491083ba8c6718cc1e18053075d248e1a38633088d246e0f6891a924314dc926475f8d3e1d7a38ec5df0e391b860c086e08a93001c2a442178a5a085a061c15b0185209e1ca88268f3b001c3ce42d386620b4a48eca6b068d158e29c8562876f176c1db432f8a660cba48dc0ef0616076248cc4ab01dd15f61f1857c922f003c29d879c922b094c487c1b3109b0504426813c857325a4162873103ae0bf415c477784a61f222e0c00f0eed148635b869283af14e400581d30a4217040eb490d9daa15bc769448183c240220bfc53502fe12020ebc2c503a6075c2d049018366066c2cd85990792016a19dc3f306751b7600686dc8de317444de45b58b6a1bc247fc6b70b39205e40b8f9091f7499c518834e91f306cc35b8598913f15dc44f48f787b6206a429c7950f3245a48f08a0a81c311a407046f1a26a44941a788530291161e234831984aa0c642df45498de214940ba8b23035623da258c5bb0b0e1522101cd5d206e1e6c87140e1896210a43da87bd224a1dcc58b822b04060382258c469096245f20ebc26d03ae059a47bc2cb005923ce1b984f691c315ac468c1fd0b95233623484288ff711a412a87fa91833db42bb8f64917b15bc78646b5896e1ad23cdc5350f3522b62e886590c091d8e22585d10d0345a441182090ec61a02455c5d10db522a66b390ff052e40f2451c5dd11c914462368510914311ac25983e12389227e23483e10fb522661f080c0912312dc86e488590ce1afa441d0230aea40a218dc31b0f2121ee23685b890ef411c2ba9040904f209c2bc8ffe906711b4419410f8aee043a435c5770af24352134c269050120ce12d883290d333c4214485f8a5a1adc34a83e706461afa42cc19f0def1bdc0cd485382d22dda427c1b7139615fc1e6868b0b392136115816923090c4e189917c908f0c3c35f483f9482067241ec57526351fde12b846d172916e62ba87f68b6b16e42da483b8d6e182a41cc25522fd20ce25985830dce10b2418c29f11de46048be41c7852e06cc1968333038d035608180d4905f20bc2bc8577222d20be8828575220120b625a89f90775209e2bb85751fe9206625a909885f308bc17c477b8ef615e42ba8fac8ef73ec42bb8fb88b0f1dec2c34817810e3dc240ac56f2211204612a91108edf095c3b7480f84a6095c850480d9fae021c83945c38002170a404c53b21251b36366863c869b25b4236834c822b15bc08a47fb885246d431647f9a0f6021c7ed47e78c921f9a3fbd17b0fdb201c2c147d5858600f23cec5250f3904562dd81148f9b174432c860885eb27441f982f511a51f2e0d881408f932fbc8b187c3a3c20c4a303c4b9074103d630480f50c0d1ec62b882468f3b1bc45d281751646059409f81ed060a0a44016479b95ce05dc09f88a902791e3611787a481c303840a54787852200423c2c25301c9091e8ce82468f070c0c35f41e183c21e060d882f68eff06bc11e81408ef71a7454d47778a42074c164424784a608544f3814a843b182c3028295048d085e000821d042e06bc0854775853e45aa3b7cf7904a63f6a3b1c69d0ec51da65b886088ec708ac305475d853e4a3a3a4d04f01123f323a2c53724651d0e3b48747106d1cfe7b780871ef9)))) (q (q (ReplayFast.packedGroup 6 0xf8c3568253014f029c46240b781ae04cc09b804123f2019401f8527026a02743d683f700e602da06bc073026604dc02091f919d9033e0398cc8816f0d5c0988ce119d233941f18253132902be0398133026e01048fc8333065a0cdc1928ced199212e467f40a580e60ccc09b8337026a008c4e8818c813b01cc6084065808204cc09b91f90a3a025c17b8065013a064c01e82a109a1027609b81310a4e26e204bcc7900e71e04020c0411412300c09b8135072206240154041826e04d40208c530f5a300a021c44b0c75010662e804114120d5c1998527066e0c9409a8c030a4a312c021846b014e02ac62c85cd18ca01cc63085bb119609bc2948c430206022c89d8c3a80e7277443e81690a8e0ec40a58c550ea6453c4af40439412300c2928c4b015e0d2419b8333064a0cb450480410086144c6018525189631741ab8523026e04cc2938135049602941298c4f076608e433485cd18ca025c4528841114e150c20681eb0b76226c03981390e2a227492581a2812f149c19b8a09180614941ab8c4b04a6313c2e6834906660c9419680410086144c12583b3047231a42918669025e093417980a518ba2fc409b81270a3a04d404e8097085e0b4412288dd108a236c46f88d905aa139432685051169025e04e8a09180614941ab8c4b04a6313c1a4833706660c9419680410086144c12583b3047231a4115812f014a0af46388c5d17e201042938337026a1734632857522f647d43ad91350bea17dc1a884910a820b541ba878b11cd010e6018525012e312c1ab8523026204cc28e8325026a02dc12580d7014a094c04e809b189e235c21d8239040a117432082a3008604ba05bcc030a4a312c057c18f000a30ec0648c64812f312c1a483570a460ccc0998325026a09dc636848308e6096c496808f118d01065048137026a010460187ad0a4a00940028c3b1896314c0988527066e0c9463283fb03b20fa434440419412010404b833f012e2fc422f8357026e04c40938133065a147409a8c030f5a1494629846b08de118c62c845718d202bc04580b718e219cc127884b1206244420384e1019d093e09b8131024e04d404788af108622dc20384e3019f1a7c96286f4816f04d409b8c030f5a314c09881330a4e195c62a83f518ca0f84482808f116102be6348357066604c41968325026a313c1378243045e11f204bc45f06ae0ccc09b813102660c9409a8c030f5a14946298c4b08d631640d28c4f04de094c47e809d132d0106504881317e20dcc1ab8523026e04c409381330a4e04d460187ad0a4a11fc2418c531896176c1a887930f2a48f439180b3015e092c129808f016e025c627884b120e022c114833f085e0a6c48180411216033c203891309fa135c62186f5049e44ec3b283f9058e2412409c131026604d4484808f11651a9e0988133095612cc07480891a590a8609881330a3a00f415080e68d1715e435346438d922c7a318c3b11431093e044824e8c27204c577424f826204cc1274357987e1e0464d42d18d160b42127c4c501d105262ec864280cb04dc09a8065000a278c127814906ae00920a4c13702620194002805f0a4e0cdc4fb85cd037e278c1ed851b066604d44eb89bd02d2063401283730c2605242a38d791a26354c65a91d30ab9151e0d983c50b3505262a381490ea61d2c8f58735069e355c4f58d4e8c2727dc0328137000a04d4098851b06660cdc4eb818d004a0dcc89d89bd00be06fc4f183db03d2130c04583c5007a0a6c0c981410456184c6938d311a72101469a46138c62344c3098cb48c630ccc1968337064a18c46538cb9080a2daa318c6130a8f341c68b8d0f080b15bc47d424f8fe604dc03281350f5a151c09b813100ca001402f8527066e27dc2e681bf13c60f6c28d833313ae26f4919818d246214bc480824f1a2e343c0278d12849f019409b8005026a04c428d802506e626f4100805f037e278c1ed88c9080a18c41298193236a2d4c01e824f1ab9151e0328005026e04c428d8135246627e44eb8169004a0dcc8c88ca30a8e340a4fcc065026e04d43d649f780ca00144e844058402101446449d1826e04d41c880249193329c4e888c91889101610084050ded27760d9813c93b7178415e822893a3330464f8255194526fe15e812e919327dc4df8cac849f12ac65384c316de352a032c1370262146c60988c900ca0af4908808b007a290425584c3183e093c4e88c1a80cb302c09888c9026e146c6098527182e094c03284ab0986307c1278c1b13f2274609b81310a36304c0df814d18561d4c2bb83e122a126f609b81310a4e26f2127c13702620034030805f18560f6c0df8577049e0532032cc0b026e04c428d8c13182e094c464803d0536082c3b59135224a019460d800d25f2017a032c137026205340df805f00ca00041ed8be71425232660581370262146c6098333064a04d461189db007a0a6c15e82c104de305c607825304161dcc4648c1f13a2306c23585be9193082c3b891b5096a1e8431380a71191276e09b81310a36304c60584ab146214a42648c17183e276c0008c2b13ba15dc8a886309463147451884cc9483302c125825b04a630cc93a8c16946328c46014a398ae620ba518c137026647e2507c3e5141715dc21a4a0986660cb419b8325188d27ee1fd83ae93f30fd403249f1878a) (q (ReplayFast.packedGroup 6 0x102a210cf8b045e3df20fec1fd0b9907fe21081ff0b9522ee45d822491b7147c23f48d980a60d0a46bc3e123d6453c465c95f07622872464c3bd005d20ee2e9883a918f04bc1228640918b071402745218ba6148245dc8b7025d22e622b89348c7f0bcc1f789cc860718fc18186a0916f26a40b382910c3d22d622388b388a600ba069ca17106d026e14f84b907461e9c39b916901a6026c10442b1806e0ac401c48af882e0f62453c52d0c1122961bd802e913b104420f8060850b0d14142841905e5226e20183e92591223e12d926291130fbc1d5446f86de0db4237818a90ff017420548758832062a437c4f706e621d445d445b8af2116a434c46d10d2266242ac41b0dfd212e2bc83e308b52116296884382ca04fc0b181590279210612b892e82c314e40b9826502c10b861708034807b022c01e48358c3e050240ec3e5009d204e118801090030f8c5b383468fff47ac8a787f08fab2e3c26784d300ba2512311c5770c4516362bb858c8f8317843c0479b82be0492187c30f111d0d5e16b83568f17103c01744d78356219c0164497894a1992197c1ef06620c8c13b41e3865e272437f81e3092e13bc237802e86d30dfc299847b0bb60dbc1b480011386135c224426f85fa050409f828b04dd1e1e1c880288e8708bc3a18b1689e31fd401740cf8722033c4e4428d89e2128c14689a68f030af4108c227042208a23b8c15710aa2cb23b6c5db088e111425d8477005d1d961de83c30b1d15fe26280030afe0cfc1ae84428aff0ef41e1858f06890f362bf8ba7079a27c40658347093e49a4017454f8c96153a108c289033a066c4288010841b08341088a868b7b00a4587834482b305640ad85bc8c3314ec30c476182821c6c0f7861e854f10240d4840f054d1c760cf8aa88e2b066c0cc82b5055a1c5238bc4c90ed91c560e6802c8beb285c2fa46f58546101c4ae46e182ae11cc3ca88070d891b3e043822714b20042353c5e125360dd418e41f183e222e2344c28b0059024e0fe80928cc70b0c17f819885bb0b74016403d807a26ba16cc2d90caf0adc016456183fa158437c464d871a0d1231dc663005d18ce20b802e8c3f0b5c17f802c8c27003c29d81630c3204fc09e85bd860a10322d0c9cd152e01444f8459380aa163e227802e8a9b132416086b08a8f24e401682b5059d150e10c81af1272259c322802c86b30d6420883928a8301441d64529878e063a293c25b08e602c21e0c45707811496195831f03b20652291c05d033a193c161451d8b1e2cb2289cf931f3e11a47ca4505845e3f2a27ec22f2085139625f83ac89c725b4270c1032439135e273844f05f600bc0289276861f0c3c0eb86be85cb0ab417244af8aea291a248c76b0f6a1ffa12fc5bb04be47d2247c4690ed61dc489a91b50c25121e62d8871089623da23ecdfb045e3822237c40f07120d0a232c5d508ae10ba231c34307a2062a22dc4b322a910f61f1868a885f10bc222443b8002018a01ec03d0b7910be01e8922881b00f43c34407807a121a1fbc03d12490f0601e8936873f00f44934375807a12ba19cc03d06710d5e01e83c0866f00f43194333807a25aa10bc03d042d0cb601e879a83cf00f40f34325807a1c7217dc03d0e2d069e01e81a685ef00f417d4283807a0a0a179c03d08b5042e01e810a85ab00f455b40c7807a031a168c03d0dc10b3e01e8888837700f40dd4297807a0a5a166c03d12c50b2601e8a60858f00f448e42a7807a2072150c03d10fd09de01e85a084df00f42a6424f807a20d2126c03d059d086601e876083d700f416641b9807a1f020d1c03d0591063e01e8800802700f40094011807a00420c5c03d0315055601e815481b700f406d40d9807a036204fc03d013d014e01e805280a300f4028417f807a4a1a026c03d009900be01e802e805b00f4016413786f60ef41a14135807a00341b58339075d04ce1e28001139a49641a14131878a0d1a093c1f90df103a61f989cc81af2664546896c819f05fc4d1848e816f27cc34d40af827a04fc1a183450b2615a42b685310942180414a8664814f06e40fe813c814b020436c82a6813b14e48fe40978a664802039c5df088101961f08ce2808310dc1a3403d808204cc09b91f91436019404e8007026a149c1eb80730046053c3d680d7064a00f4199827304960ec428e89cf012e22fc1fb89df14720e7c3d39169014a118415084cb0536187c10586a71a85029601e8133026e01048fc832d0a3a0c9426887d480e7027409b80650262010409991f900e6146c04b803d0a460ccc1968337064a04d43d680a50a26120c21e8461117e1f52052c9df0a4e0fe41ab813510de119405580a680e701cc032403d80ca04cc09b804123f204c42938529014a00f428d82bd05ee025c0c980b70d9e0fdc05740b78a52029401e8065043201ca052c065008204cc09b91f90a3a1334045807390ba0272032c133026e01048fc83330a3a0cdc1928065007e01cc1378529016e00f426881d9242101ce04e80a5000204cc09b804123f201cc29480b7128600f205bc529026604dc02091f900ca00fc2938135013a1eb41fb82f70a3a064c15e84d1015f02bc30f407381ae02740528001026604dc02091f900ca00fc29381350f5a0fdc0398a1b07ae0d5c09880b70206033c07484ab19ea33846748ce50ae6) (ReplayFast.packedGroup 6 0x143c3e940b9850e02e2471c34513560d0a168c28b129207bc18282d103192216159802c90df1e4c3db886e90d30954316482f8116069a416c4690f3d20562b785731dc5187e3c5882f0ae22052008c1cf03aa004430f819a80ef00b4164800500ee24fa3dfc1cd055200b23c3c6c904bd089e11382290f7e0a2418f82488ed712ec2c781a48e930aa400c802c8d8b15d478045a9837e1e544fa819c8b2b040c19e44bd8bc208a447186968557022c25e82e3055503061f180c081a3071406840b3820611ac0594307860e089216ec2ff05b900c60188aa48b270b9c2ca8aac863321c41f7831888ff126423f44ed8646251206ac29b09560352130c64b0b51048e130802c81cf077c07380ef09da132a04cc05506323a6c04c83911b69026604c895f068a27c422581230b263a543628e9b0a623a8a362c46910360fa474f468d820621a22c9cf331e723cec2988f3d0b263d02091c3450896048a2c9c56f01b9048e091809912be3a6c2988e951d46000423485bf10361c9c8f083db01ae39aa04cc0990a0a022c293c05506323a4a282c0551d320c6662d88ed072e127c017409981320c64824853520150c66248809902473a6c29a8e908133257c04c902d013f124474a40998132095404f862d23d63a64476887106e6048a04fc0550b260d1c1a28c5b078600bc1c68e9a8133026482784911d45026604f8099018a257c298904920aa01547c282530da6053479c81bf033a3a6c62d88ed105a113c1c9409f8ea245a404f83190a62412474d849198b60f1c21b83ac8633413c7c682531d461ff462d845720d1027e4af82550c1e050c29e875122d21d4c8f587fd06320dcc1c6834f07b60ebc04f83aa863323b41a28e9908ae3a8204cc95f06321a3c34688850a6214d404580891f921d247dd8fbd1f7e096c24887530ea247ac8b48099040e0dcc52785048923096c239831312da1dac89a880316a2055a18cc95f00020c647df8fc50a6214d47e68fbb08d216fc247872723c20c4c39f8527227a02d40b487871bd90c4e12a83128633257c18c902f1f0a11ac2438e9a8633021c4af80010a6214d418c9037202a3e34813846b04a616fc39391e10162052c05a84911c150c6629a808712be00043f0831920323df4802825b0b7e1c9c8f08527029602d46fd849182d21e1a18cc95f0fc214d429883192066401c7bf82550a5a0c6c31690390e4a1b14058880309210c664af87e10a6a0c642438e908633257c3f08318910b14b44af868f0d1a40b47e188e50a6a021c242904d0e92402c13a847304b60c6c82886c9110a2c7a4b5c45108ee11024b1c0e30e620f6c14d877092c31244058495f90be0b5474d495986fa11d41b7495584a6095c80a494583f624fa23cc37d08f1097e2b7825e89c3138486884b9217d138625a84b721950f561ea834081a31384369408f811e0342314c22f0da6094c314494387ca283c47ac8f50e5124de25a8712926b27948cd48df891a146404147c384aa45ac3e18bee905b000403a88df0602017a132c3b11059042e132810a925b040c4b0492790ce1a82071c3af0fa2038c39848e191c21592492c331065206f4491c663033522de25d802e860f22dc1144121860e048248ec4e909a1173e1ec85cf09de2722489c22704de26ca488c00f0a76299c1c0890b8316242606589808b27114c2c9483b9316024a3b7c76f1075015e26380568d9f15dc36744d7835e135a146c5e305192276226874283b715e40ed413587e604d23c4c5790f1115862b081408aff02242bf4221810e088213ec08704f91e2e1ca8a388b3f13a43c5448b89d6122a2b0c13d068e0d0c46a85610b3d21f643e834290bf0004205c53308150a16142834280c300040338061113a217c5b9489d800222745ba43a589d20e94265808912b101fe03f8024883f08bc83142cd8932107c017407f805e1274040807f03f60b3247fce7f04a63b2242fc41b0685144e289885f211211ac850485f88da11cc83f483b9ee209547bc463b87160f3c1a142fd81b6284a138c30d05fe1a52106c20d150e0bf41384551811a44ea0fcc1f90b99024e2e986b71076181414a809305be06b401682b70d2a0674186801083fb18ec2e6416f8b3210640fe40938ba614bc35b85990ba618142a880930d321a54312816e81270af441d85d30d6e181416b8295047e23fc2e986b70c0a166420c8093027905be0b7885e897f12fc1f6802e8b1715bc2c548c7871e1abe1a284a30049093e0c783bd0786093a122c2450d5d1b3e1f0897122451abe1d985e30546069446386470a6208121bac9bf06ea0d9a136c2bb17961b3c0cd426584da09940164237846608dc0164309898e2dec3e282bf2536180c34b83090d5e1afa271c1c509c5241e1e2926b13e12416000818b06dd240e29b8754920310644aa46f38ade29242dd86f28893176c22443338dba04cc09b8a97139a04c4273833291fb00ac1498b0e849b272c1268a6491f7015447bc2f3068d239e04385dd05760842326c4a10c99088615d822091bf001403a893e90fb27742b0887c91bb107c1a146b9801e14ec0b140af83120e4405745cb8a660dfc2b284a11385165e35b86b907b11516239825b019111be0cd869709ea1f62205c37f08dd049e35b834311fe049c2cb406380c21514031405785821e4400180ef00ae))) (q (ReplayFast.packedGroup 6 0x95c23687d694af46447de416b87ae05aa526c46b0b59292e22f84ab0d9d206e7e483e11036112c1774a41819e37b219fc00f06d20cfa51fc7f11e4d28e644c8fc89337266c4da4a0d941a14aa513c4730b7125164a2874293f3003c20547bf88d610f2330c9f91f91004e00581d312d2193c428801289bf11a4280412d845604b21dbc08b04d60edc09782290566198401687bf02f2137a224d15508be12ac2244a1f98d62a424f5c9eb236112c639a87df08960d141a38373076212c2507c4b3062a27ae2259161068d104646d841113d6289c2118fcb1f9e25ec50749eba49a27aa342c42311b63efc7e7897b1f920c5450f868513d1116e1f0845a94633f8c2dd8fe4945f0bcc30246cb9f7e1b2c7e5496b868a1164082425d84ba11122d3c5db0a2e13444b54411945e27aa1b7c47b0bb6169c5ce8444867f1d0c23d85db12b20dbc5478371051e036c19f8a3f082128be3aa8fc2944f48cc4f54a2580ea0d14002849f893e041a2c8c3e10b212876792913b1bd92826006840a91170f8433c430386e6222a114c5dd060608a24fcc8a11edd26ee8d189bb0d0116d68fa91370b6927ae7dd89eb1f99076e0ed8857062927d604589f893d727d446d8fcf141215e450d89eb1f7d286e4858dec941f15e402c45cb944e46642e58a2e941327d47e788db0af23f0c3888fbd04aa278c1ee8fc293f3115c49488b9134e13424fbc4690d7105564c5815493eb3f344fa87f31f863f149188fcb232222747de47438e86167a4facfcd0fe63f0c8c88fbd04aa27d47df846923223ef491887d71f9527d60f18dec93e7112c18a49eb88d216b24f2c5790ae63ff24f1c0e51f95256e985874e85f7003417d836e91b73f040f08e888fdb112c04942a7854e0d0a23fc8db08fe062a35cc3d7104115ae3f6879483fb003c4bf837f0a761ae4513856b03e6256c20981fd05e60f4c1a0466d8cda100a44bc5dd04d60c1a30cc1690d7218640df824b112d277e095869f07622d0a4dcc53712170e04004890a934714dc000890b92160dba429c51f07b1038642980e110f321e4577474980220672063c0c705661d22122c2a3048a04ba1b3c5db11c90836106836692930f048f6449384ae124a497c53b0e21167e1e089ab143225642cf83708e8711ec23a8457134e262c017436d88961d0a17dc2fb06d922ee2f188ba8f77003c1964769876609bc08c46cb8d9615dc7e446cba2f6468c53d846b1edd191e23487d286a315cc8bd42c7871e252212ec9c90c8e3f1422f8fcd068a0b1c1b9895d06a23ef43ca82550d96201c2ea825d1f951b2e12a842308be10bc1a282c70d1e0dcc13c8493125e1e547e5822b100e1da2323c47713463a0a07dc45714320d141d8837301f5127e251849f00490fde2ef83d908ae113c1fb8a8487933abc75583c91d6d02fe28f80be888f03fc07742fb88ea0bea203c5db088e101c224463d88da000489a9243224a0d4c1ed80d681e327f43dd80f081fb06cc0cd407d80fa1b2c07e89b88ac306cc2b0428f8c7a0a3c32349d78656076220ec41d13e1237614f820880df465c54b806f0b35236622989d711b226bc46e82b091b3114c46c49d7898a236615188d914ad1046208817e911b0fbc017406f85ce01ba26cc88d09b117264f885c893a3127c24c81a4939f15041d549bf916e0eb2446c44f06fa0d0226cc13709b110de21b8344867f176c29b840f0b4e110419f89048b1f13bc2c7407381b601ca194c52d05c6199c194829511190b8e29688a705c618124dec5e3011608424dcc00906d526be22788b689d305b4274867485c70b8c33a49ab88ae1754220464d8c9a257a397c1410e361cba13bc2770332193c19181bc935311d41d389a906f60d0a4d4c475074e13621cfc089073d0b360068063059a0db24d3c5d5043a13d450c49a3946e25241a2463388ae286451b86330689265e1e8834287ab114c1ea446386fe118a4cac5190a3e11744c5c37b068925c6542878314490bd609b800d17c20fcc17a8135099221c44c287fc92bf14cc1bf88e092930e2c017494586fe293a464caad033922be50c88af149d0cde50c8337149d1ff6031808516e60c8c59344bf8a6648c21d3c3c311910d561d584bf07590ce609883c5026e0ce41d3835513e113a6171814089b328fc017449389261ff226ac8d309d22f821e4ce91079215cc14b8eb087933a441e48ead09aa3a9c75a86e51cd9135674883c91d5a3ad426c8eb90af2135226cce9107923ab475a8eb309b21a9c74244d9896a15dc02c412d825a2d1226ac4b300b10f2675a84d91d4e0e5426a8eb90af20f240b4854f06e60d14225822f01a50f2609f813d079206cc75844d59d6a1364753839509aa04fc1178169128a034c43c854e89b3022c2f1842f08961364069857906ea3ae24a2c3950af215cc75c8eb109aa0434748408f8206023c540483788ae024a26cc22b076604641378e90841b00742ef84d9137e0ca4171820c89ab3ad475588371d620f2426a4837852e13562ef8eb5045613544a287cf0e8e20dc225842e928b15dc75943c984563aac2b9912f0f9e1d6439a8747106e112c1a2834706e60ec408a8eb2870714cc547838306dd0e7e262839e844b08a416b8224877f0f241df802e87070e0c017463f82e205cc016450f878a241c54b834724d218fc22e42878a9e) (q (ReplayFast.packedGroup 6 0x1d40128373094e1b4401140eb8a82017607b8e988067132438385ed0a9a0b043c8811100ba00cc07545c58e0e1c5c019811081ef03dc18c85c480a3014447645c58a8203da2a5c6c70a961924320404784a616fc316872723c247ac02340f78a9a03dc741455185ce100a2a6c707078a0f0c26487070f22044451585930a9903de2e283190846171406280f7040215446da4829894211722e2c5411cbe20bc41480f70b4217142ec88e51d3e3e1c3cb8f84905f20a407b85871d4520a62a081431d2a04dc05280271b6a0df40f1800900490bde0048f7e81ef0bdc18c8e9305ee0c6407b481b8a560b9e8da91eb08d20de207bc2f701ee206c2f08349028614bc173853c81ef0bdc07b82f5203103de17b831902863a5407b86dc904f14cc36e481b8a7e178427287c085ef150417b46fb87d21bea342c3db0cf1139604c852e85ef050c3428e928343068417b83aa8343223417b84e48107068449d808285cf48cc417850f05cd195632a8ef68fa715bc3f747c7952e273425583db238d1efe43491eb236a0fda2e2c46b020617123cbc3e911891e063de879907ef21e44664355877a13bc1e284c307ed063612d8610817714cc28f83330c99009e1d38354804b009401380bb065e063217ac3f311a6003417a81eb06d51b2e1e386ca8d0b17843424711858e0d0a365c8890d950b9e29682bd0b02232426d82e712f218de31b82228d9713941a1838d005d1a1615e8581242207b40ec831f0642214413888c904461adc12445eb88da1c422a0c8ed078e150443840f78a6e14b415e858124220d840f688d303b203dc18f88511192088c41f824880ef01dc164923886c30af42c092110b2628ea192c52d098617ac1d78a7d06c20c922f5c4750bd50cde19b89aa8c631b2c1a4863100261a12365c63111b6004c7e78fbf1bda261c18a4631844a3f0a11bc52d02b6074411b822288233f3429c8fba809b18c47f8853b1fb5004e7e4804d11b615dc11280131f863eec29d85391f7e1fbc7e6412787c2232a026c225009a236c7e18fc508223efc1f086cb024e3f1c02789e9037e0dcc0cc83430eab067c1d889fc824f049c1eb8e82882308947e184111f7a236c2bb80130a5a14dc7e68ded130a112c8b591b1053612ac0ce88490d35104646d8fc908223efc11285771f86222c7b744118822004c29d8fba8cc30f5c09344118822236c11286610ea91c4612d896d0e221d423aac2011f863efc39f846b10351d262bb888a8e2314b48d189568cc3004c29b820111b63f347e4857708221cfc90881bf12c910462088012844b004c11285391f76198446d8013044a14dc7df8fc90e223ef2330c22501161d2446d8013104e14dc7df852b0ffe28722f8c29b0e6108963a4801311b63f3c7e682251f7a19847df8fc907c209763708f6e844b1d247e78fcd11b615e43aa804d002614b404587811f7e09747dd8fc9129e0f844fa8fcb04c2194c1258ded037e0ecc112817b049109763c08fbf01161d247e78fcd11b615e43aa804d002614b44fa8fcb0c961f3c3a38ded04ba112c229844f0be2254431d802e8f03236c3a48fcf0af23f343aa804d002614ec7dd894f13ea3f2c130825b1edd1d560268fc48e93236c009842306ea3ef43308fbf0e923eec29c8fcd1f9215dc1f0870d23d61ffc0ab8f250d1e233a3a4c3751f7a19847df8fc90e2315dc211870d13d21ffc1b98f251bda001452780031f961e1434746618a6e14ec7e68fbb1f9209542bb8ded040a278a318c5390a6e3f4a102c457130901360098531040a236c29685350a660132208c52d0f0101367dd8fcd1f863efc7e4804d08d2448c3ca91692346201c2088fbd04aa1f1c8be441184020af43c0873f04b61e5a162c1c5039104660b68922818f031c3a48118840b081400985330a62236c7e78fcd1f7e3f2450891eb15223dba102c013040a236a145c929149622e2114c3e10aee2182102c5310a663efc7e485771f9a14ac1f08577084647ac8a78a9122461a3c22f89ef142503060d28a4b12b9007e13589b3045208141a28347082e12941c94013803e004c3eb828b11b5007e3eb80130822007c06082c511b5004e3aa80128b4b0a3c474817e85173f3c7e186611f7d004e20887d7003e004c46d828b058b25ec79287131f910a2e060804d91763f32009c01f002608043eb841111b601341398fcf1f9a3efc7928f6f0af2095c23987110c6220a2139c2c512d20a2c4288272809b007c00987d711b625147e78fcd1f8a3f2c2bc8f6f04ae253c130401f94821042009c7d70822236c0268a1b003e3fa47f38fdf1fc215e48fa912f226a44dc2128a3f0af2004c7f28a3107c226b200fca1b009a1f5c20888db0fa6007c2d28ff120063de47fb87bf1e59169641391f5225e44d42128a570fe23dd44cd8fec803f002c162801312d2074c13384ed127e169400f807500f20d0c576834491773f3c7df8a391f851f4e20887d71436236c413808b009a27d46f680071176092c388cfcd1f7e3dbc7e28fcb08e61f4a060c00f058a074c48584ed0b49013620889f9019e01346f887d711b61c447e78fcd1f7e3c940608fc2809b10443eb89f911b60b144b481d302fa05e47e78fcd1f7a3f247df8267113200b47e182a9023201340ca4a579e561fbc79447d7882222fc7e68a5724623f2c3f98fc31ede) (ReplayFast.packedGroup 6 0xbb47c4409182ce02448119029204e0f940e2895b12d902463d780910dbe419a048c253072a2164318928b0012382c1298db51c0e1bb41f286c9012238120b3c3950e2621ac80290232052409c29d842707ca1f1480f8653204a06fc0b34713872a1ebc389901720da14ec12b87c510eb03948354713872a21d48329015001e4a2c38984b9044921d61ca825710b208949458861801e28f242cc103053e12e4313428784ae0a1a42bc0e51e3d11062ea8a1908ae1f1421484e9170208742209269065120ee0d8884c905f0e542bc8317122a3d5a40fca1908ae1f141a28b81082e1fee1ad80728fd704fc4d8814082df06cc43e816f13b91f8e12a8f128fc3487c8bf473987ca1ce23edc5e304d91e0e1ca87828f8b10a43a147af8aee15e483347838af22302326c5730af23eda209c5570b96193420980968e5315cc2bc91188e4b039479f4413882613da1c1c51708ea0e0a07fc2bb04fe250407f4619879e0d020b3c00f0a76059c0b1824b02d20a1a1e5c5730aee3da2176d12f23b6192c36482ed0c32117c1e58b1a80b724e4007853b036614bc46185990b3613d402d86eb0ce51be61b981690a9d1b8e22789be8b9f10642e745579352155a11bc1cd046d0ede29a83b68d33273c1a1464d8a3e1932336c457134d01be1e2806e89db07bc27646658bba244a04dc5790135055642f8154867f14ec19f45cb8a66172a168c3bd068d053e0a782d08cc3113c45945c98df21722274c4f509d10a36045828c8557021c15546078a72225a24ac3c50b3902e624a80b88bcf0f0c1a344798a6e11e22e1c5790c0d15fe2bf89308aaf0da429984290aa6172a214c3c10851154e1bf8875145113de29985cb12be2814198866489e315e42bb90ae8493092416f852484db09f41368305179512f68a78a1088cf092c13e4427801e14ec213442992fe115c4c583f8884f25fc36a83f9082628642e5434d8a7641e208bc095022e08b60e08e00822f40b404a8117203a41342bb8e0122763cdc3ff913b1e6e1d4c3698f82822f1f0404ac53f0046025408b902b20820d34213904504aa37fc74b86ff045a1bdc1d886e3207d109e0118095022e1d14815434d804640ec80d8f81010e004c6ff8e97130a26e41c0844b208a04143468f34845b19841eb81e5068e0e3c4c681b70075045e04a802320763e0474b8023208211ac29f87a1004619840f2904306e6113440f40b18bce0d3204ac0b1012a045c29f822d04aa22741418f891bba39ac7c587830cc23c547c383b987ca2312141c46d05dd08b605880950e8a41947c68ea31c1615dc1298985070204145238f40822f02c404a8e011d3226e437f904f07620f5c12a904d209621644fe4095812a3dfc1148f88815b0a6c34c4095850602c4100808d018a094c33582ef08d6119c74a90330aee2854818840322c60854392822d012a02b4523811685df1ebc5ca8429012a0ee2141cf83205a02c41008253011a413446b84bc81d70fc44c040b1816203ac39f86c30cda3772075c0b101d6008c1418013010e408c6fd8e93130a26e41c0844b204e04141a681c51e610a0e25a82830aee016402e82830aee12d46da8e09171226d470589a306f60bcc27842839d3e381c4c289b90702112c83281050d1a3cf2075c0b1004640740438013209a380474c898507020794082904b0e563cda058c0230f8a02c4075873f096a37747c4857709860f8446b80590f461f8c3f59135069e0dcc1a1834507620a0c74981e520421ca41b2858a8507031415e92111cd63e2c082883b037e3c544a18f8681d71f14058846b01d60a0c1f082ef0896154a141c0230026021c81140eb88d6031425a808d0d9e381c23586cf1d3e03ac2b9839920b903ae0758f3d08d60164831896b06e613dc3c98795084a468c1d08857084d02c629f80231efe406474a80871bfa004c25a80b1206e40cc2bb8059206a1984818872b05063cca058c4b50fc2096c2ab842d02d21ed492189990162040c05a85c31e651f1680e902d1d3241341f088d70fd648441cc81bf0e52412a3d0d03f0ade04a23c1c001137226141c08f8d113a3e2c22c810700f20bca082c00102091c8e3ca91350e462582336cf890aee017232ec8d70fc6162a304c65d0c11015e04480568aaf11b489e92230f410c0e25a89ea82d706dc0b5412988d60c0c33641058252041206bc46d0f421f6c3da83db2486449406b44a7894e1fec115844b114e155c1a247178aee15cc72a46d1801a14cc1bf85cb16b62404475834082130f8408446cb8aee15cc87246b78a661ada35dce410ade38fa35bc37f0fb9014e4e4805316d114860e283e90b6912f63a985e702990406080891886130b043c8891b022109c635b85d305821e4434a82710d7d0afe53c87830a4109c62e986b704e10aae59f84c706121f1494d82bf097a0a2412486bb05551b063ff875289d712d428144c387c2282a253c48f162d072e1f281ca82ab14cc1b4815508ae113c2e588b3083228a2189d1e10ee60c4a03dc07b07a20ac21aac3e501a109961f284e2834315cc4f54017836e0f5c0f28017007103de081861481d70f8c238406b8d2a13ac360405d8dfe2614029c44b04c9008e01184c300d6008c012c5df098607a41d78355078611040298344804703dc0a1805d01d61b2c700884f209a41240d0904b000a))))) (q (q (q (ReplayFast.packedGroup 6 0x16c0098f4d0302183c78d825706e20a3c7a38261048d0a3e147842686e3004c02d81811e36095c2ef81e124520f547a3428f80b6004c0c087bb08523d1c329884c84c3243c18b41678a6e48cc0b3405b80b6060400981e11ce5016e009805b0116070413089d31c8909860c0805b0116178c2178769038208d4147844b04562524009837111aa104c0b7861f04c22fbc12d91e122fe3902209c5e313050dc61ba805a84c34254069908e80b7104c0b381810026016c8869107219215d412390970a761e74722405b8826059c0c08013083e11ec02d825b06e2432c86290c704c243021b8c371048d016e0b3847b083e004c0c0844120e2431c8608613054e016c37c444182ce11ec12b844088f7060414b82ec8883107c00984272132424c84a8261211d109e20f81810026003c02d9163041a0a7c94588da883f059c0c082970881104e00981810bbe1fcc0f092290a6e104c84b90c904a60f52209ceab04b63af41eac90f048e205477043d19f6215c47d5437d9dd215c47704371921e187a106c0e52215016e02d861e83030604106833f1b9d08360098f350303060410684d912060a8c01183c7078a168c1b88f8d20ca1b7c813437180460df47be8f8f06e23e221bec0230b46096c5238e9e841b004c10690450a6e11ec5338dfe841b004c10681e31bfd08360c08013041a411c82082651f0108361e880130c1e06040a1837d04190f460098181203609541e89047095e41021e8c181002640f47c0837d2086192c80d8255028641040488751224a201c8fa80570c3608942d584e286fb08146ff433f89b204dc1c0858f06890ca63a18457125219b423a835b005e1864194418180260604151892f20110a8e09b89a90ed60a8a0c0c181067e26a426c89030352405219fc0132012411419f8166830306044d484d9078e06a47484181802640240078181081640f429d87432086411c80d8f8104ae4104130c6c90aea09820f5c74308ae293c1be8328835307ac0d443cb937a0f2c37a43cf898a1bd21e5c29b09564a3a05bc29b016d0dc612a84ae86df15d43bb435d88be110a183c4970acd099612d84ae834b094c2574091a036402436990408027004c4a481a50116178c1ca82650ed208d40e08daf1b6202440b389831b920a3c1e4825b1b8a0f948bf81c50e9e476c0e48dca851f14ec00783070c26099c31f4265834a0dbc6da41a580261f6c1ca8013012209941518b9d0349089e04585e3044d099623a80130116000c1ae83d5132e00ba0bfc37b132d055608184b905d502461ba80138122004c29b87f280270a3c009836f1b71004e147809100263df40bf8de0802702442ef8155051e004c9148dfb079609347138e251c1e374c714872b1be1004e048828f072a0024488817f2516004c8028f31204e0994811428f851e0dc41b78db086e307841478ddd01220a3c0aa8381122205fc0f28f151f123e147c383b91ef50a3e04885df072a0554147836f245236bc40f837101122dec2638453089e22d41bd8343079e25c21b8c395079236cc1aa8dc486df00241c08985089e041c42a833181020cc40fd8b0f04f50a3e0f0828e82ff28dc2ef8009040a0e044c286ff03ca113c1e8810700620504397817f14e50a3e048828f06de373c1ca83710797177c0448b7b098e2cfc945844f116a0d744cb43718026381c1aa8df886df02441478275072a00241028381251600740f2811f002625541b783cb0e490dbe081898906d20d5420f4369845e404a147c0910303177c9144091872a02440b3c5db08f614dc1b4859f02ce0dbc0008479151e16941b841678a6e11ec2cf83690bb60224222844f051e1a8436683210cd1025e93189e70429024604881671e323c8c7908579012e060448b8f1704aa081442b4181812237340b3c287012e02440b38dd3105e091a0b3c167146e109c0488dd082cf025c0488dd11bb20a9c1b9861302d214ec3dd87430aae15e40b3409781220e5404b8009040a4a2c11287831e623d0c3518f3e812f373c048c091012e06040f08e6e830302440f08091082600240c04413812e0244209854f1bd2095441d454f8826025c0488395049a0bb42208de9049a19346ef8613054e05a41b98de50a9e379a209cdb1012f02440f08097001202440c0c2050702261437f844f020e106c040803103022ce204bc0971c5e025c04884130e2638b42bc825b24c605a439e4713812e36e2209c579012e024470787bb0c260a9c0b483731c4a38b429d87430a9e38aa04bc091012e104c00482530702261437f844f020e00c44264413812e02442098dcb04a620ea209c09708260242329ca291202172a209c579048d025e04b828780120e044c286ff08a6113c083841b005d025e04880970aae09341768e210a76184c3a181690826397472982871cb5155e710853b0f76184c153874302d20dcc20981671cb9104e2b9857700b6445a04bc091012e28dc20984278a76003c15389591149104e70f857904ae21646f7928b0782039470e42ed88160f0420940978af2025c29d87bb0c260a9c3a1816906e637240b3cdc10a9e371a04bce1f04ae21646f7808900060f041ca83c9072a155c51486d5012d02460488f7d072a059c7c78f8d0af23774004928b0eea08920b3cf7b1f1e3e3429d800f0af2102c7c287431f1645ec3e788070e6a) (q (ReplayFast.packedGroup 6 0xec456b432987b20b3628f841b020d0afe009891105473ab40f0900a816f0954141407f812a000a03ec2c9033901e65ad851f093a145c03f4021804201e480d81e11d7900860f1838100f2031405b801300fa0084031913b068a26e42259045207a20c404a9046804326e4010416f92f62bea010c1e307020a8c1a2802104ca187c08688d502dd008603c82a30042441c822856f052e440a010c079016e03141c0807d12160d1437f84ef0a5a0afc0108297002613344b842bf88963cd43468f8085470a8c05b402183c61bfc4c7836303c20e041a284ef001223e41ec80cb08360dac3f287ad030a0082151c381068a112c37f80091056117c36a836a80fb01e4062807d00c60a1e488900880fb01f41c08079064a19c484881e51d5501f64dc8079016e0c94804890b03c2078c1c08343131e0d8c1a284ef0896002400982871056117c1b5807d081e231c22e88f907b10a1e06280130a76202484b88190eba426205bc079002642fc4dc891121fa423412a90fb016e15bc87c890f207502de0098911211a26e487e8255012e40ea03cc0b700f201742bb82ed052e408a05bc079096a0e040628009050e26e4485834500ba1bfc296844b0aee15cc1d8842b0f6a1edc3de8803084a1dcc1ce83db06d6117c21980b70c76062a05bc61f222a095405b917c850f244425a81e30702031400489b9068a017437f844b0aee13c407483b10856429485687b7084a0e741ed836b08660afc7cd86e9215501e61c080c5002601e48678577050e0d0c1d8806314be3d3a143c1e3002601e4867857712221bfc83983b1022e13848a64079818a0cfc143806387020d141a184ef00120a5c0f083d907e201e4031428780260cfc1c082a713720a1c1a183b1018a0a8c522832922250a1e16682868547004c1c082a713720d0c1d8835b06da0a8c04b436d921614b41c08343076226e4004917b229a2c54123880709560f6c1f28f2106d609548b5845f016d0d6e7a4909f07ca2eea19fc9110702004c19f834307622914828433f83c6004c19dd00b022f045c8244329a25e10940e5897d22990c961c0840901960fe217dc57711ea10d2176c5770ae6434a170c5790aee444a166c577213e243c151c811213d0a1e2bb8573221d09861f28584841b12ac31342059c8215d472340e98aee15cc85340139206004c00691ed01d1059e12d85b881d3059c00985c1001a03a4205828704c236e20b3c0e9050e37ea074c0e902ce081410682871bd1098694581b1027a09840a0428f836201d4170420d84a620ec1438dc8840b03a41438e0a82cf03a400985c1050e387a074c16701d107ae8488577214d03a610280e9041a07ac581828f002507ae1068013040a07ac147c2a30ef508360748255041a1bb419286f684cb1ebc43b420d81d2081410682ed048d08360098205059a07ae0748255040a0a1c0f580e51c1103a60098265040a03a410682971ef508367cd8fa11f2e3e645248747041a07ac7ce420d8d3e08bc2f940e9841a0a5c074421d84ae08543f386a481d3083400985c104ae081414781eb043a03a48498575213109ce75789fd1d65099629d8272841b095c0098205051e0bb40f58a3504ca236c8b1829f04190bb600982cd8c3e0a8e1f9825904c90a3e12b820500260a3c2e084f103d60a5c10e428f872a0814009861f051e07ac1ca85c105990a3e10282570026170410e81eb83d60224194421d86d20852102c20505da087417d8fa905461fcc7d7836d051d0bee12a82fb050e243c6ee42fb84aa0bec2b987c285f73ecc2bb82a301ca3ed2176c2550dee0c4c17682fb0dda0c960d982871b690bee17d89ff043a1bdc82081b107a90bee10e903f10760f52176c2550f8615dc17686ed050e3712176c5730aee4174143883b1b89081600985c1043a08147bd82a3059b07841e442058026170410e8205050e384a102c0130b8208141438e1a840b095c2bb80130b82177c8b1912f042a0a6c3ac822b033606740cf81bf040a385c1668e19021a20dc1b442058026066c11585c10702081489d834306d210dc086870909ae11ba166c5bb04be1c0c2c441678a662514009800d070614cc075837f12fe19841a0816705f50a8e22b8743051f0d145c0837b0ff50996009800d07e604dc19f82d50ff907ae3a181eb149e0d6c4d5926909a109862768ade843b004c1f9862083d707ac009800d07e62f8426a83ab064a018c20d88b708ea11441b58385094a1ff45d382e283d7175400983f306760b3425d8455075213d410e41df84a6460a0b3c3d309ed03ae00680ea8027059c151801282cf059c00984d9067e0f1c6d741818d9214720b3c013030215fc4d484d9078e0f140d4802503be059c7ec8fff1fca3ddc3d88ffa82cf077c009890309b226a40d4857f02ce07ac7f38fd104ca3dca0f5c16703be004c48189a909b206a419f857f0ede12bc6f741df80260cfc26c83c71b8a004c0c0833f043206bc0cf8903135213641e38025078a0bb41e181eb03520ec42bf816703be07146dc829f158e095447f41df84ea372413081df1c1d09867ce812b1f31077e08186c903be095c91282c310ce26820efc29f0206095c364899303be2bda0b3c013067e13641e380251b95016e0cc819b05fe275c33140138026016c0b3808b0382375a0b3c05b002609840b38f6284c3) (ReplayFast.packedGroup 6 0x255423585bf23c21dcc105829b033a06fc0a68429202910ce2199051209e1b844b183e91e6d10ce4678429086311ac83687b91e8110a63e3841385ce168c29541099ef604247c0440f8826103a20fcf8d113e3e02209c4131f063e3426f8f808827008c20f901520161544209441f8006002c7c18f8d0b420b9c2018f86875317142a642f185e20ea2207c41f084e103c7c1442790ba377220fcf831f1a3e3c44c8f8087530ea479a441b88063f1a209c7c705ce21a4807440f9f1a161c7bd4409804622fc80543f1896a1b3a1eacf8108623e320c0c47303010f4e38c9054855311cc3dc4071907201c415443cf9e2a3d0c79886e11e810f2e0d29008879311cc94143bf800e181a1c1ce01070638321d9c09520a90ea644c8f42873b1d247be4399a43647643c987a30fe10e1681e9045149212c406e43839bfe226470541e9878a07a20fcca9700de130420e85c903f20cac339849486f745b47c543718112131445c436d889a1e32021c8ed18b60dcc021436b90ba36d2162c7ef1d450aa61f482c4803f14e400f41ad8a1e1682028c3c51431006600c901b035a01420f9c9f71d2d06b682082650ade40fc1cc8e9680330064028417d8496088200cc019202215d42b79017201e213c74840198046220c2d1817d0bae006413683c5152e133c1cb834682fb008c1ae85a2803326f415482b30116178c297853d02fa00b400c81ad03e6166c1df89d108a2269432d847709510d76037841d00350d6601f85a102df05bc82f4353896e01620b7c469090e1f1c74e40ef898a096449883db0eca0d741a9405181de0354028902b203641041b5903d084637fc1ac8f3522763e0404a846b02dd0dae0438dff22763cd41accf81054f0fa433c405181aa03bc02882a7205e008c82d8fc50d6a3e12153c05101de035415390330046419c7e486b51f110a9e07782a706b20d6e18c8e9486b33ccc2d081c52062013c1ed88711d290b867c7812920c10a9e077805101aa108c153850f06323a740948e6a857f067410d82b3127d0a9e01185a1054e0afc1ed83e910e2397a15fc2bf0f2e19e478a42bf9f0e3f1c25b847080a303bc06a80512032408c80f84231efa0afc287812920410afe79885a10f2e4082028c051205e008c82d905511ce29b482c8bcb04da067c0f68469037e175c2e4928320ae01bc1ed905307560ec4095405180a240cc473906504da175c8318a430c8d0aae0438a6d179607b40ec8851133a0882028c0870046014489d88e714da2f2c13681ed037e175c2e4806f1c1a382c3c38e0480a3008c5368bcb04da07b42eb81d90b920c7c185806f155a09fc028887081ab03bc06a82e1057e406c82082ab1e6a0d36044833fa27637fa155c2ab208e178c23384ae857f035407782e1079e406481182bf1e62022489d8dfa865317a470242e1a05a407481d9049209a0b8479b85a10f2e412a170c087025f44ec70040d581de0354815901b208240ec46d812f1e6a3e040bcc1c507d224b2097cdff011644ea06ac0ef02f24064819902d1f7e0b84799802320723dfc89784af247a092c09780d50de90ba601183cb20710b8604582cda27637f2119c3c711b2316a0eec45705a21db20bcc0ef02f23f0c826904903ba3cdc2d0904b04663e0a0eece011d320f1c62d832709e61bf20bcc0ef02f2408c0ee8f31057f407c6fd8797204207f61e2863b0dc60d1a0eece93078e0eb444489af068d05e604581790005070e44683bf075505e601183c102f216840e1906720c6077482e41c3804607f47e2905b1e72414c1f481c50bd2070c5388f8483fb008c0fe82a79e863f3c7c790610467040c37d41fd83fa3c543cb8f8683fb08cc1f481c50f2e07f47e342339e7e3cec0eec69f137a1bd4897829b095607720bcc0051c0e001411983c1004605e482d905720a6083c34f8823137a2a7c37a4179800a08cc1e080231c1a38240bc8e0484672734483835913e107f64de86f5053612ac399417d84c608cc1d940efa00a4024803901101de021c1e780032016294c79783e903f903be0778a5301de4044803900523da402c2878f7b0252403a077d011200e3cbc1f480ef02fa402c0fec6791ef505f6000900d034e405c2d083c1201e404c0bcc5bb0d3e1bcc8bd912f0762208c3ac871d0b1103be80390111e5e0fa47dd900523da402c7bd846b0aba1e4c3ca921b234629c402281bf2422405a06cc85f03fa05f40bc80d901da03bc17488470d2d0a1e17987f481d3004c1ca80e91c01078e1568194831700240c582872036043e004818b050e078c80f8013050e00840e0901d07020d1422583430762002404a886b15ad00861c082870042004c0e0834513722444485844b1f221fe4406810f06990a1e004828703170e041a2834309de062a143c0e9050e004c81d83810012000c7c083451346112c82283130a210a1e07482868397072c41c40e981d20e041a2834309de00240c541cba43e072a0c5c29703c20ca2074c18b01d20cfc004857712161ebc009807f241d062e074801303c6045c170800907021bfc16683b1162a0f6c0c5836a81d30afc1ad838106860ec41a2844b054e002456b829701d10cfe1c0800906860d14225833e86630e040048459020e106c198407987020024009807914cd0d6e15f89111d220e041a2844b068600240f280e9067f))) (q (ReplayFast.packedGroup 6 0x3e1c3c482fb24323e3a073c0e70d320f1c73540e7863239aa064d01d0a4e039a048c01d012203243e0901c8193007404887c1003a024406480e7873a406a064c023200a21746fd40918122414480e8575019240ec7c1812f1e6e039c805854502aa413c31885dd04fa092c360917e81cf0d2409783fd013a3e0c81d83e120a20d24827848508e61b2452a8ba30c620aec07340d588e6096c2b58156819302448288575203a0d241ca80c902ce3cdc0f980d520161514451904e83e7259c04e8f3707d241441a4904f090a1a0c23986c9079206fc0ce8bcb244a3f0c08189d882cf03241ca809120a215d480e8349119e035480588a3209e0426239816681933e0c048c09104ca081c23582710212086c2ee826b086615743c9842503e6228426190171e8618c423380c884d7081c89d845b0122081c138821b0bba04241a488e50031086e048820704e2086c89d83828213024410382710212158c2ee826b086609f44bd847084e340a4450901a8213081c0488109119e086e1a48485083611ac3a483fd08660bc482384ab12f61b2413f88471745081e048842683e70d2400c84552011042681490271132406a048c349072a0244235810903e6006447888a31106145481241f39156075c22c4109812211ac2df91e103e204242438429204e41b480a817d1f9a12dc705847122760fa47a0417d979629b40df8aad029a136c0be41f1952e0e1c4e641098122104c467843081bf1cc40e9800b05760afa048c3950692024406f80190a6247f47be40df812202747be409181220f341e28349072a037c00c8b691b69037e04883cd06d502462d1881b1f19017e3d387630f110076048805f003a08a481d40cd917e1c6419d401d819a00743a480df0af607cc8228257091e081c105829b107e13f200ec0cd01be07c400e88bf0e323dec04a8f84803b15dc1f0801d098612d434887a7234624d421587ed20d1007610083490c623e34160879104e211a40df8485084200740848ad50e620ff20f8c0df0af607c40f9c8bf0e32402404a88a883e307cc82240df81be21bc2358821084a476c1d887a107c215dc261839b0c6212ac1608791037e16dc363816f8d5211ba06fc0df09d640fc0b788bf0e32402404a903c82df15bc82284690a2a410c2e99231070a14d4253900881bf18c47c38f810f2215cc1f081bf009e3e1438c8f8d08d2042428a853524623e2a066c0cd2076099443140cd819a11ac06f86b90e923a5a06fc0cd0e9209940668129207d033613280cd0d1e40ec4bb9152819b09947c78a0f1f01017e048805f019a008c45f85291d2103360b78699078e3a6406681ad02de168c23582e102521ee479d40cd82de1a641e38e9902de1a641e381ad1d3a05bc34c83b1035a168c02f80cd0ba213948bd85bb0de627f48fa819f226e06640cd81bf05363e3c06f85b282df0c6474c832b00be06b42d18319035a3a7406683190ba213948bd85bb23ea44dc47d83b10de627f40cf8199033606fc14d85b31d4a037e33789ba819b3e3c7c5820f0eb60db202fc1ad019a017c0198699078e3a6406681ad01be017a090c2570c21037e06f856f02dd037e0198699078e0b12019c3190065017e01181ad201640543e9900e806700cc00081d30e62066410d864f00be0adc0de832f02421e6a066c1ad01be03340f8904f20a23cdc1f486e083e3168c0f84275833a2ab40cd41f1854e06963f78f40819b0d2406f8485035a080418c80cd12aa1144100827512aa11ac2df91e10ee6082c14d819d037e07540a68683202a190c80b40df8a0a06b42d187ef1f19033600081d30e62086c02f843b01be0c042914091888202440668f3703ca40ea066c441012207c406684091e6e414418481a520150c2642e8e00812311040f880cd04020ea4219855d08e21e543cc84ab2346478420788bf061218c434380911e69103e21982650cf10ea61d48023117e3cbc1f4840f0ab90ea622e83a907b60fa44e68f2f0b461dda22ec8ab08b30ea41f5c3db07d20eac1d789cd1e863cfc1d884ab07d63cea220c1f1019a11742ec81d711ca110480581178046045c81d44418bb2075c89d844108b215742388dff0f2612ac25a857723b618c416087910b8e1a6a220c0230881117622e90510aea075c3bb900a88bb44ec1958dff08b72284706445987c20cfa195c32b07b60ea623884ab152e168c33c432b88d60ebc4e684ab0b462bea0f8c32b07523c547c081e58aee1ffc386403987ae07940db8a6503e200e222ac5310a423cd21dccdf91b9e37fc70283b91c05109e7c7845b1f010cae066832b004622fc7bd440fa3d61684201900e8657033421383a91f1e3c547bd857507d207142d08f870f2e3e1429885b480df2734037841d07f50c7e18f832b03b2193a1f5c63907d604aa1d4d13b1bb904062e8865b145d033620783a9019a413c81d8577143d033606687492089033606683e1067e10ca066c4710c2a1dc4066829b020218c2219c3e107d23cd2080c4710202185220dd06d114241121d4c40f0866008c1d4841b209e402c7e189631e6e0fa407b441b8752008c23585bf0e4e106c4aa90151f7618447978441a27637e220dc85d1c16217423585bf0e4e095c3e382e712c6106c3088dce88370ea420d4433881e10cc4aa844108a34144827900b08e6160c189880a8883) (q (ReplayFast.packedGroup 6 0x1a8c7e4409180f600740ef906320ce408c0e185a322da024414f8fc881230dc40f890631f122554072407b803a031403d82290002015c0d3863120363e0474b8dff146e039c81f80911e6a10cc07b80d1208a22fc80440918ade06d40d38f8100ae01d403b8327006a0c841d8819f127e06fc0e9900904a603940a690430e96115c3ef89c90b1640f203dc07b012237ec89d812e812302442bb8465020e2174084917b03ca45a479785ef1e7d024689d80031bba002c6fc8253012203bc2398e0a80f7069c02b81531e6a01ec81f80e71d2d01ee0d385df00ae226c22f8a13088a113c17e8e9700f637fa0a9c1a7067d031611480c4825f0794798410983ca3c52083c1e51b9d03be2bb83e10892024201cc0391b69039e51b83d7036e272c246803a818b007406285db01ce03bc823901b08663cd408386311f02034436d9008820f37fc23083cb1f0103be00e85db0c1e0d240f881bd00de23941f585a30a5647ac1a783730106041c42e801901de086a083c00109220d1402a844f014a041a077c5db10ba101c10584ab053e07cc1b7837a81cf00740738265208e087c80d8631053e37fc74b8a3722da410c1638a4e81cf00742ed8423069207c40de81c311ca075c2d1801922f6081c8b4820b01ce0a7c46e916306f6094c1b440e78d1e1ddc7dd40c581ce0314823901b208a10cc3708f80818b00741a481df00de0fac2d181a5079e03148138f7d204211cc44d40c583be0fac077812f0002124434c8083124a0ef405280bd04ee054c062810882a7054c297852b087247ac2008344825f077c1f5816701062174084c2591ef5020e6da83c710e20eb415884150976020a077cfbd1f9e09747e640e781ce03bc823901b208a0a7c0c08f8081df039c00e81c30b4604bc0629029204e04247be40c5818a059a073c01d01ce0894823882503224022073c01d0386168c09780e72052409c0c68fbc81cf039c077876f0f91069e0d38491004906f622b8051066e14bc2f382d103ba06f421b41df80a2077a105c20b10e9096680b86e12029087e1a6801c84373c947b78fc51f8e0fa439684110a5d082e80b82531f1d081e2ed803f03e2101c89d84ab1c1a287414f81f303ba081c90b8f86840f18e490b8f8a83e7403c31c917b2026115c34041f181121314203406f80a201ba0e1c051152e0f141ae84bb0386113c1c6834083bf115c2ea85e7068a0b4429781bd805e129417141a5898a096453e83fa8323406c8228255144e3e020c6c2591efa0f6c06a417d8002115c50c83370bce0d1416883a5058e1ff20b3c7c320da3f340ef8f8c82af115c2ea89290bce14bc241849b05c503be0448c6b01dd04be00e812f2036039c802412f803a04bc82390452012055c112829f03020f520abc825003904be0739017202a04bc7dd829f03023dea097c2591ef60f6c37040e780161cc40e982b90332193c1cf853505860c8419182cb060206440de80750a350336424816e81230f8489185a91889011e2b59122803b0074826804701ce021c7c48fc901223cf4066857d20810246023801d01ce021c7e4904d0122410425a8e9f1c0e05ac0d0905c81cf011c00e904d2046039c8208f8908d604bc79e843d20ce055c235825705dd04be00e90231f12039c826804702ce40440be9065025e41041328a4d20cd05f6129846b0c7a1ed439183f682cf00748268f8908d6039c8208167117e09942d6906682cf3e24811906504ae123c2f8820a82af419438c88bf20aa0254808412f812a0f4a073c01d0122033634c83c71d3d024600e83191d3d011e00e904d008e02448208f8908d6018479e83e30d16419c4ed86a7049616547e44091808e080400e904d06920e540488f3d1f1211ac06690110032150445181f10b7e419439391e1031a05f47e440cd8f8210a404e90648123007482680470f82419c1ca820106923e244678019114607c40489064808f00748269023008e41047c4846b00c23cf421e9067019a419445f901104a61c8c3cf40cd88d6095c391882c80c344ec7034047803a413481180611e7a3e2423580c9008e4042064c85d1c0d024617385e920b9018600e9023209a3e24030901100460caa030cf8912c6075c832401d803a02441a480c9010e039c0308631019a0ff4219812f20763cdc2bb8399020629c439c81bf201648444bb84d30d5a271422f8473061e254c827412f886611ac2ae83f10f261e5479a921b234629c402281bf2422411a066c0c9010e018431880e7025e40ec1f0857711ae1d4c0ab900b02ce413c0d280cd12ed06961d187a3226a3a64700834f06e628920b3c0d50bfa25b20abd03b03a6158c908904f12ee11cc367412f8192021c030863101ce0d24235812f07e2006445180870c6211ac1f8812f02ae0af49089191037e40242f5904482af11ac4bb841b238e10b41f087b50c7a4022097c46b0c620d240e985632422106c242897709a62a8c8e385af02530f6c5e7830f0fa1018628281ad072a039c064834900c21a641e38129063e006429f84e5043e09d2094c699078e027409485e106c104a604e85a3034a04a41ac4061835a0e54043800106920c6406f82bf003214fc04c91910b461a1418c83af129a1f544e4806081cf0324361873f01ce3e0420f83e1098617743d1913511ca0d3c7c283731cd60d141a183d70896) (ReplayFast.packedGroup 6 0xd2c7df809d020625bc2dd848513a900ce18c81ad01bd009e0138013002e00cc799901900b600e480380232056015c7df83551efd00e60138013002e00cc799805b034e40ac01c88bf206d00e61f28577002640647bf82570106004c41b8a190ece40c2019c0270026005c02d8033200e008c81585770072406489d87f31efe094c024853d0106014e2ef845714320d141c5838f01b601cc31a86330b2e1a4a024c01313920e440244033804e004c00b805b2032004c00b8033205615dc39881d7053640dc5288f7e8073005c062802680670c64012402780b600e4019818b00120e04025813705aa009c05286ae8067005c80c902d0072016c019902b00a63ccc1f2806f200e01fc8178095118a40c40498fbf06aa0bdc0014093942a3a52037c06f126e3efa037c0cf205e15dc3c881bf1efe2074037903080a715dc816913b0126401c04a902f00a6272438c8fbf1efe112c0589036812744ec39882c1011901fe5b487190762072c81b406f8c7622fc81b86e5206a0bcc0494049820a3a52019c039002e016c0119007000e000c0d68033014100e66fd807700de0e54024805b00fe027c01c83b8813f12fc4ca837f0072270c47184a112bd01fe03b806f01d215dc02d80490a7601fc9188e0308fa382422685f501ca20ac06986490496117c0a48e0a812349b41a3407f801e14ec0748577072a0dfc4db897f0d6e117c23183db0c62154c1fc861d0aca2654255865901b1012600b805b00ee01242e080910aee027c0068df900fe380a04fc395001a14cc25f89830d6e17643eb86d10221012617a804881230244011900a80b7005c02d8013203240e406380d11f7e0a7c0608f33013e401c03682531efd027e00b80131e66005c0098fbf2072001c0098003013e0324815409f8026027a060c01700b6004c80c903901a23efc063857501aa401c00b801320723efc14f80c120563dfc04d825307b62b1c2af8e9481ab005c009901920720a7c2ba9163049625a429c903704ae3dfa068c0c7002e016c009901901a23ccc23090070112004c23290350c523dfa068c05b011244ec063c01700b603160098dfc8183005c00990391f7e0a7c0e1916d206a115c2ea81bd18b605f40ab408381ca40d202fc0c70371016e02f80c10316020c06280d1063e016c0c581370b420b544928aad014a09dc3f240d183ce031e1f6853b0702241442e40c58096062a060c0c500be020c063897b0122005c01c80c1009103261f2809a818f017c16a8db4818b017c04180a90122020c02f80a91c1a076c6ff40c183423812054c3f30a162f82048c0e92075017e0418017203240e48168fbf00ee024479982f9206a12dc2ba829f014240ac130862307ca017c81b40a18d320f1c74a40919f7e40b425b835b2056023e0d0903102d63a52041c083011e00a60c5804b0051023e0418017203240e48168e95011e40ac25980911e660f9431187890f4e453c050916904120a6c20189cb206102460b581a12061023e1e383ad09821c42041c06f00ee36d407480611c1901ee6ee88331c1501864f9806080ef005c6fe406f802e0124034c5291b6901861a28b810fea2292025c381130a04dc09a4049a056062c6ff40379b6a0b546fe4029801204dc1c082d5068a0d0c24f83310102238c0fd84a304f5007617981f8802f007401b808b0f82007c0148f3d006e00744a4808b0bc63a7c1198e0723da410442e8017009241744b98c508053007c00e80370116018200fc01d006e0dd400e801f006e022c145834900960e541fe80c107c2178c14680690092247c112806f00ca12e452a87a30f4e453c22f91352486449439b8823069e0dcc03a8077048a092c03d808302aa052c0b485e900523cec00b8e5e8107023c797407b9e2a45fc7bd40778972089c14d883d1e823e340aa901480eb373c6fc81551bb901be1f08f431f1e405c08181c50e7222c4109921b01521e4c8914069803a007c01b808b00962174083401f803a00dc04587c10096007401b85e304020d244a4801f00320a74024806904ca40247c08f3502f20892034c3a70d31007e01b801d0096022c1a48083003e411c7c08f3505524112025c01d006e012c1ca87db044a0f8404588cf22761f046fc8ddd1c1a03540328a55229e117c705824504c6031c194404b803a00dc045913b1bfe08cc6da404985760c7452c8248803f022c1db83bf003d00de00e834900f6408c03790410122015c2ef8fc9018a00047c48e9f036a039c51b8e0720ba49e42b980751e7a0ff41f1810307321ffc07b804900961d4c8328069037e22fc4728037033a404482a834b0762489412989c70e9a051a03ac07b00de410400e80c50122015c74f80e720ba15cc7038a37036a177c7c4800120460c9c03a807707620c8449f81bf03a6404412980e5029a418c3a9845723d6453c42d8278818b01ec811801d019201bc8208f3d07c60314808809100ae3f247c482530206084c19e81bf08be0674509829b0419032603d8060818b01ec064409180f601bc8209023003a419c04880891d3e3f247c4829f0136381c1ed83e31e7a45940df81d3251a4042048c07b003a0324808806f04ca408c23290630f0a3e22037c01d034e01ec8339023003a0d240ef9063012201bc041c85d119e0694041409180f600742488e9e80df024403781a50b46)))) (q (q (ReplayFast.packedGroup 6 0xf140c7411b940a281c1d5407780ee395c2ba8e54822f19f421641139dea15c477640e981d23b3a073c72901cd043e0d59257027904260d782ad0a49041e21f85cd06c6146419a87b281a706740698198820b44ec6e341038c4a1a5207fc2471ce101f616c807c81ef176415b86d700d701ac34d40f385b2067205dc253017503be2e187a911b9037e06f85730af243aa075c1ab03062ce2074ceef1dd63bb43cb8e6280e33c140388f06802300440cc40e7a21a15c488140dfa1b215c486e40db8a82399205dc62d08d602ea06cd0c1022a431206bc189072200142de40d5827e04f4115819f13bd034e0d582b500590066298801881a3176c0de40638096018a067c08701fd032612b828280430e5401040c785a602a2041c0a92015017e1ca810e80bb114c2f3401d803a02ac022401d81520074024c00d2021007600b804901560174011801d0189017602e800d00be020c74f405d80ba003482082d51d3d017600687af00be002402e87051f910076006801d07661f02062c18b00bd03060069062817746d48f5837880770f5c4e581b7068e00ec2ce84f305b619ca058c579013102ae00980568153005c02f8911009102960068f88814319341e8405180a20f141a3892b083a1b8a04fc53b0a72437a03cc0790d8a3c1a04ec2ed218615bc862409987c6283495b9154812b140495b85028127069c0ef408f87c6338a041c2d5031501fe12b887a80f715d42bb8e4680f315c445e40778ae215bc72c4075878a1c1a037c53507b901a6006902280c30034820405f801a381a02dc7170d75015e00b8048807311ac295882b23d600e2024c00d20650116006904c8073112c4798344806f11a42358e7e806711ac8bd867923460dda017c3070ad1009e005811a8033147c32f838d11c10036013800d06ea006200fc93d12b9006600f800d0026009c81c802f1e6600cc80380371f7e016c009801f200e40ac00c82e9206d00de01780330556009a019c00d0026007c013808b10ba37f200cc0130402228c00c402f801a009c045913b001a004c00f8dfc801b009c019800d005e402c01b801d022d00de006802f2016414401b903b00723f0c0228f3702aa3e0a022c00d0066380489d8381068a041474c4039801a01ba01bc00d005e402c0199051004e00dc0548f37038a01848248e01001203cc1c0904b0006268c3c3904e806f020c155402f8066009c29d9191001a009c01985c11e6e4144017903b07ca015c7e184bd19c500be00680270066170479b800f0a7601fc0d181b9013a3f0c7c181bf07b6413c0e4835f14e100762f08982801b009c019800d0bc2260c0138033001a00742f082bd0f8206743a28095037e14bc82c85eb1f09007600e800d004e1784019802f0aee48a4804402f805e003401380330d4e00743188037096a00e4192870f1e5d00e6013800d0bc200cc9148df8806f402429d9190805f009c00686a7003a18c415e80330e6240242bb8048803b0034019802305ea0112006c039003a00dc3188265005e0034019805d028601d47064039803a00dc318802f001a00cc8238dff00be411401c8f80806f00340198137006e00241c082d5014a127c1a24037803e00da030c1370a66228c5628333017613dc286402f805e0e54006803300c20c940ed901680c300bc00680271c1a37e46e78ddd013a0f94345846d1c15017e1c080090a6e24243bc402f801a00740198027005e017c31884d312f63cd4804809d208a19ec3648f81023e040c4f0405f80660034022c02705aa3a4429d809d00f201a2017d017208e14ec007805f1c19003603b801d006602a4318897b04ca0034022802f00f614dc3ee838100c236d203dc05d00f500be0068f8f01ae41b429b847901d600bc02c906b050e3a92022c0a90c62411c7c08039208a26e46ff403984b611b401c804480ef007401980a90c6209942e09009009301746fc401d804e023c03b80330092242c706801d0966373c6ee83e505d6188c34580ab0fc1007601980770092009c0198143003a023c4858dfe811f14b413640838576021c108852d0db901fe007853b010e068c4b38a6d03720734206887f04420b940914077804e00cc03b901700fe3cbc00e900907ca1e2422589851bf1007615d831f003a29b40ce82d5155901fe043914a80ef009c043922b006501be019802700af021c116401d826e04cc19c813111260072024c00d0e0a009a01cc6e70b0500ce0138017205a00cc01c902b0aee012480386a71f7e12d402b8f3305d6040c7bf40578d4e3efc2f0902d0f82000404a8f7f0a5e40bc06b8531206d012600b8039205600cc8168027057a1a9c3988fbf1efe3ccc25a81032432163201cc0270066178400b902d0046401c8c882bd0f8214e47bf9211013240dc11b815b206a088c226812c8067005c81690390066401c01c80491f7e015c799805b82aa3dfa02bc4b3011e37f2024c4b3002e401c0248f3307ca0bac311868b0f4644947bf80ab22fd01260138017010e0b3201cc017004e00cc1008019205637f40898e948067005c8169039004e00cc81584b300723ccc1f2878908960d1c0d0903107ae3a5201cd02d207240ac2598563206e1b2401c84d31efe25bc24281290d1500e60e98bca8067005c816802712ce00cc7998077000e033c42e85a10e0a40bc7bf811d2062) (q (ReplayFast.packedGroup 6 0x2c403580051d7e01c438c8eed1de60c4c4ff8eee80e3007c06b821880d7007c002806b019e00941b3818f04320ec40cf8ed3121a037a035c01f00d600941b3818f0432017414e83b1077a067c45b83af111a01e405180df00e2036a06fc12b0fc60392058c0b101be3baa073cef709f23bfa06fc01f023a007c012801f031e08641d8819f1dee04ac77f40b181be02c414b8005003e039c776856f048e39d206bc19f01ae03a61d8818e81cf063c10c811d0762067c4fe90cc81bf0a5c058806b003e0094117801f00f21ddc8bd916904120a6c0cd819f031e0ec44fe8e78816302c477740d79dda04ac77a40cf831e0864012811d0762067c85e812b216d02c600f811d031e086401283b1033e028e786812b1e01020604484c50eca110a035c01f000a0a5c761818f043200941d8819f02563b2a02fcec90e323b0200fc1e100be3b9405180cf045e020402f806b1dba3b3422680b1003e3b7c44e87451dcd033e04080b9800a029a040c06b00be0204051c005038d02060028ebd045e3b74770844d01c2007c7738ee30bb2156a02fc0810146001476b805f1b8d028e040806b000a071c7788f030ae600e473e4081800a071c05c806b0102001406780a31da6017c6e140a38ae6091c05140cf9d9e017c6df40b9800a0204053cdb903163aea040c005038e02041a4806b014e27b405180b39e020f8409640a3889a0c54117857300b20d44072916d060617d4256871f0eb609442fb86ab054a1df496c89c1017203e405140a79dda02862b980ce810301ac0028ebf038e0bb401c8e6e80d7078400281c7010201ac770809d902a091c739408183c201ac0098005038e02043658247002639c2040c005038e01ac04085770ae63c02040c52b048e47ac8a781271cf501ae0f08005038e01ac00280131d7501ae002809d1d7a00144318ec480cb3b14032865080cf00146dc401980320dfc4714005800a019c15e80fc80cf001415e894100ce0a049088305021e1a245014067800a17844a082bd00d6020435f800500ce4642040c30d2421019e15e85e112821604908806b01ee204c31b406384721bc43e685310bf500f60b480f0800b050c00285d7047214bc08680378472175c01b8a030282156407a4037807a08e42eb8a03006e050201ec2390bae04344c78155028206bc07a802d01020acc1348666806f1fac14c80f4802b035c09a4005852e00f4002898f02aa250401682b30336067c0f080ed10ce214416481bf002a093c004813500c6078403c81e101d214ac8da87cf0e8e47d4892818f077a07848fb814d02d204fc1158067085a00dc050896d0c2e3e8c7d2825f1f4d028687490f313be43da033c4ab13f5018e2ee80a0800b078401e8005026a018c00a80b3014e00144c7806681670e0437f898511c613bc4294067802a050c23f80670bba07641ff82b3060a028632081570445019e08980670142039c18b80df0f02096c39380b313ca236a033c067112227ac76640678a5646d48fa913500cd044e0898ece80cf0fdc01c8e7e80c705544c78941005a0acc0ce400582aa250416480a700c6032c00280672275033e897842523ea44d476e81271ddd019e033894706020672053c98f0576033c4a08bcb03360c2c4098709005900f601e80a702b503b64a08199033a06ac44240a79282078410c81ab014e228c0a9802d056606740df811b0b9601e48fa9125029a37243f7825b1bc5029e05381e100f1029e05381bf049e07840a180ed0642214443387eb02ae19048fa9125029a372412d8db081db06fc10c8813146604fa053c1e100f2093c10c81ab12820674159802d046204fc14c826f014e05a40f0814b02ce37143648dc8814f249c320403d82b6078400a816b0282187c0538235007a03b40bc40cb81960fd20bccdb30606390c1a98e4682d7005405381af007a03b46d9805b060636f20b3cdc91b62096c236887281db0aec04380ec82b700540f08dbe82273b740898aff1cc50246048834282af219428340818a2e128433a8a688013002409b83810096261447188c7094607dc040415584621c220a9c231030e04fa0a5cdeb111e3972058c53314120dfc4e18a2911c61b545c540a7a4d2132a01ec73b0e820d1a00fcee109f23ba200ac375003e1da4115803d002a004c0538ed7002602c42f1808b085e112c06f814a820b041476d414b8f9e1d1c2fb8edb0d3e3b4a082c4f91da502c62f1808b016210ba00fc3750bc6022c217801f01631bd402a89ae803f00f400a801f1e22178c0458ee501620414733401f814e1da41158015003e022c77480a71e0e15cc6e5913b15fe39a2053c769007a178c0d9852f0ac2277421f80a70aaa0d8a00fc5e3011610bc225801f1dc20df40a9401f8bc6022c217844b0af2052c00f913b15fe399200fc7cf0e8e1e946e140158bc6005415d89410e0209f44c8810f060a00b200ac08b0ed208d4118801f03621cf400191ff002a07ec0168509056607544c841538ebe1f3a00fcaab003d052e34f84fb06a105261a38345071e0e9a09ac189257a2bd41c88b69139200c447e41338112119208ac373022904be41b812e826315c450b836c825f174c22b8a19068a009420b8a7507b2165c4d585170c0a120c32c8392825b39e47768ed30253094c23587230ab9048e27492b4823f126426889aa823b) (ReplayFast.packedGroup 6 0x6640cd85e505fe18fc09e4023809e008c02f807b016615c484c800504c902ce03d805f017e013c05e909080f7008c05f878a809f017c054807b03662c8c027407b80be008c30f407783c202a202fc05f03c201ea02fc05f00ee02f46db405f816602f402f8077804602a40608077018f05d42a4813f018e0a240e9815e818324e40d9819903361bbc06082dd02e604ec11d8106818306cc1da87b280ef008c03b40bf852e01ea05ec00500f502ee1cb882880f701ec05bc00d0a523a7a03dc02304c9013e011807b040a15e472c4023804602a401180b902e6277402780230e0202e2027c023009e001c6e1856f1b89013e01180b7009d02e649c805a816f24e410c80ad05b20b3a056c003117e150c0d38173108a0c6c04640a782ea02b42a4813f03a60a240bd4023809e008c053852900bd008e0028022814f013c05380b38b4207f428740a7852e37e2027c01d009e029a02dc0b3059d013e00e804f015a02dc0b989dd00b502de00e804f015a24e405980b7032e016a05bc93903a21bac01640b3855e195a056c54903c2031a027c01d015a24e40e98731033206cc027805b02f60d5c38440ad803a029e00282970ce207aa018c0310179028e05e8975017e1b62050c805037604f40a0823d0c7d012e16a804a813b064c3b0813c81030784754407d8a5646d48448f930a26095c35286e5168a085432487e9210d01e60f08eac80e306740f683c707860f14515816f0d6221243ec859300fa0762036c707099217b41608791022221fc12040678a5239b2032ce6d03c23dea029c0532461017e759856f1d61009600280c0802b015c002c1e1052e0012004c13700e1001600a80050012012c6e18015000a00240c7804b026e08640cf83b100e201e2002c015031e08640cf83bd076200240128067000a017c0328dbb00120054012806c80bf020402f87bf0145019e00480150ba2063c10c819f0762239404e818f077a019a04ec0791b8501f60c783bd00fa13a408083a680971bfc4c2804b066101c64c189c30bf2257a002c005001200540c78071077a01946dc40979ea23d544fe8f5280fb17440c783bd05e6004411d860880e3005410c819f031e0ec40028ec11d8627f4762406785e60522012c02503bd00560f08071002a00140c58067002636fc6e480b71b6101c600a89210011019e0f08005002a0d240534065a57a062457a89c907222c34033401583c20a5c03280151dc1019614b8065002a3b4a032c29700ca00540388423016501c60028ec280cb0a5c00a8ed3052e002477680fb1e01005603280151d99019603280150ae603fa033c6010ad9005603280150139004600881ab065e04f2008c011009f06bc03e40118022050200ac06700ca15ec004804f1576005403680090ba20a1438c86590712048c47b404f815a02840278ef907c201c2027c57323ea091c04b91350eae44dc1258e7b22460f842dd845f009e16c40a2854a8163061455340ad8ae602b407082471cfd02b65818ef280e304a473b406d9b7e03846e4406780ca15ec00484650baa286422b8089068a105c53a83d9135609e428b84f50f261e54241860b0c0a10948b4822b0c5648c403388db11ba3ba2033c57b0c3e28641d88465011203ec1d08e8d09723c32032c0b900ca15ec0048067131e01b40c48af516d227241c886010b9e15b2036c0051d7a15cc75f8ec11d8a01b45078eca80db001475e807106e60d0c1d8806c80e30f84004898f0b2210140b481bf154e03cc09e406d8b760f8449983650cb901962bd8009000a175450c8457068a105c53a83d91356145c27a84830c0a22b43159231014e00242bd8a1908ae0d1420b8a7506e60ec423285d50846001413c878f0f261cd43ef842501b2019476540198362093439e817f0282234459b801915bd01764c7819903361c2c41a402b83122bd41c88015052a0a4c2b681ff0055007e1de858f029100260f0801f000a050c02e8009036606640cd806d039e2f84413848b07cd002602e800900e221b46e34071819e002602e8009003e0014075811b003101b60cc819b05fe07640f78b38801301b402e801f031e08641d8819f001208bc22680710e8a02b40588ef7113a3c12058c56f13fa039412a8efc815b3be444e8f0a80f337144fe8dc08013007c02e80130012019a00cc0130032172a036c05d0026007c0048dbe80bf3bac77689fd1ddd017614b805f1dae0174226805f00da001475d822f020a1c6476c87f71ce1017e02f801f000a017476380bb1cf9017e036805d089a007c02f89ed1cf2007c226805f0f7e27b403c87191cfd01e609889ed1d01017e10c819f031e0ec4002853f1d8604ac765805f01ba15bc762406d803e01b408e80b080db0a5c002801f00ba01b40c782190762067c04087bf00f2028e7858efd13fa3c1203cc01f031e0f0c10c87d9089a08bc1d8819f00e2176403c40819da23b544fe8ed280f327b473c844d045e01c403c8655236245b425580ac80f327b44fe8e7a80e3039c03c80a323622fbc8bd89fd0ee61d6c7838311041101b67608ec31d8a063c035c7550431017603580d71de2007c012807106ce3c44787824f031e017412a829d01020ef445b8e8f075e0a7c784888d00da399a06bc29700d6033e00f80b19df63c0c0c782190762067c4fe8f0880e30014763406b852e))) (q (q (ReplayFast.packedGroup 6 0x1cc46ed408980ee3722018c045008e015c054809f00ca022406180c5027e08ac05a8031014e02a205ac00101520cb40328ff908e621040678373016a19fc6f940c5800202a4196808902ea37cc054817500ca0224018cdf70062006c6fa40c380ae01ce03180a880cf00044214057813e01140098057008e019c07281e101b2235c759406780ce14a46db40678186069c0398066817f067c0d880be816f0ec405b40679d72006c03340c3811237bc0448e8500e7006c039409f808a009403890051c1e009400d8ea700e70224012828f0f961c04039824280e302a4053802500ee36e2023c0470026401c0098080808f004c02b8013014e01dc6dd4045808a01c402380cb016626e470a404580e2031404f8045000a427c03880052136030c1158141027e067c0b480f1052e4272062c0470189032e816800520fd031603880b310be41fa04fc071004a41cc002901c808f011c022408d82760192023c071000a0094023907280e302a4053808d018a016401290b301520194000813d027e08ac038813b013d031602c80a902ea38c2046c0a9028600940238e2280c70004031405981520094046861302e601aa023c00100f2011c0628141027e05c429c8058818b14e40008025011a0a4438a8071827205940ac8162808f01e4053807900e203140328e4d04ae11cc7258e4f008e38f2062c025011a014c000805b117e02e416082910642201429686bf14e501c603c8025011a01c4012808d00da06b42948025011a03e43ad8eed1de23bd4035817301a9030e032880f020902fe07480b784e63ac2052c8050171016e0a0813f03ea05cc02d4065814a001403281e1014e36c2045c1af03c5009e012808d0196009a043c053004a006c0464071900a01ae10c81af0a8d018e29c806280cf03ac14f80f480c724e410c8059835e042a01bc18f1f363e640358f96804b01c40028025010e00dc03380e4806f01c40028025010e0a5c0318201102e12d402c80eb0bae00da038c0250149018e0128087011608047ca80050d850096045802500c600140224063804a022c0418025010e022c03c40258166021c02480250bae021c14b803780c600dc29740639406464490882bd0502053c03180c280c307846db404d90be40340f08eae804b01340128071000a04b405b800500c101c60388087011604b407281ad01f2468c2268059168a23bc25590b1075a484415e80cc80e300e405f808713a603e4096844d00b2468c07288ef0956422c1d68581057a01c205fc00513a6015a012c087004a03aa043c001015224e43228217128200b4159826703a20b2c92f8222809b021c02680bf13a600e47f740bf809a021c800846d007203f47f7844b130a37d2026c039009a1134043820101fa11b405f87f9000a3f3205fc543015101364e980870bba183c2978015009902ae0bb8535017e24e405c88810236159a01fc03f017205cc09f822b0a8622fc0f080c700df37246dc813b1b61015629a81770ace0a8444082ce807f01540c7824f035200fc017894b13f500be08e81e1018e24e40d3801b023600bc0f08dc50432067c0c783b1023a07846e189fd020e394434f8e52805f14d403781770ace0d9c440802e8137112c080409383c2401a048c00b024a111a03ac0a90091014e14b80750d4e031402b404181220d1c2738a20806311cc249401f828a039200dc01f0cd6115c049801b125226ac1a380891239006e00d8499149d006e00d80130905006e099836708ae007c33580d10b4e1754009801b0082117c31980530c0a182c315862f045628641d8803112d2015c4a4801f08ae004c00280e501ba41bc0778fd28063004c00f866b01a2293c2d38a19082e0e4c1d885d508ae006c31980530c1629741b98949078200c4039823f000a039406b80df01f641bc04d8fd280e70b7c16b852480a7286427a88ae8083007c33580d1125201044d5401b803e19ac4a485d508ae0d1c14b801b00a629743058a890b31014e35e8118803f1194029801f0baa115c1e08013068a286403980a9082e0cb440283930f3a2c8c29c816d09fe1812039c457068a0224049801f0a2e047a029c149003e38840a4801f08ae014c75c403181522c8c0ba88050061007e0558457068a0e2c1c780730026007c24140ab825e0784055412f802604ba0a4c01300290106044891d0081014e1a2838f0c65007e00f805281bb0d141b980dc8037106400d41479eba3d644fe8f5a80a307a4028407d828a02f2011c02300f905160118afe8133008c04c413b80461222098c02310e504b601183028253008c10e412780462942091c0231001045601183ba8227008c21a410d80461b9202cc02300b1041e0118a22820b008c10a4101804646c207fc0230d4903f6011882a81f7008c0a340f9804645ea07bc023225d03d6011916c81e7008c2c440ed8046458a019c023006503ae80981e11d69039e011881a8073008c01c40af80462fba015c0af005503962408eaa81c30d1c1a283b10229037e06f907d07ca421206fc3e907c6424a00bc017200d0376011888681b7008c06e40d9804614aa06bc005017a20142a4401d803a399a067c2570e41028e0518b22817f05dc4ee401d83c2007200fc01f143102f600e81e11cc102ce002801c80f70a5c05440358362225428488df0069017e19680a8809f) (ReplayFast.packedGroup 6 0x7a00ac00b0026000c072801d109602f2005c00b05450046008800b0106004400580788023004c1a4800301ca005c00881b1003200746ef87491d650046075801500260d2400b800301ca004403e4019803202f200fc1130f4e468c558844b0245006600c8012802300447ec80130006007c07240118026000c072801d02820a5c38d822b1bbe00443a4800d214e3e6c26e846b089628b408a401f8e923dc200ac0eb0026002c00180e5089a007c74880151d62036c75b8027001a044416087190bb201040cf80b6804f1134259869f09ba46f411580271d4d007e009834903c2005a00ac29700a600ec7484013803e00144308015003d002e009800b003f024c754400b8026005c0f08eb3001607842ed800301ca140473684731d6d0066001801e8017000c072800b003a00a405e400b9c36000c01580e48007000c00580310026005c019805d033e078400e8003001600640c78135016d00ce01981e10006002c02440338006002c6db40318006002c2948eac80030004048402f8002111a015c001012900a60008098804f0004332401d800244ea00cc003052e0144041400b801600bc054400b815201dc0638dbe801300044674003801200040548077018e150c10c81af0006002c01f806b064205cc048813f013a08ac0b0806e8017000405488cf1272002c060811b043201540cf818f076200640a38027115600740198f2302563c72013c0010152002c06088cf0032063c1d889390236086402a819f004e051a005c0a900ee031c00c8543117e002c15c806d007e3754013c0e700663c82005c0a9017205cc05588bf00ee031c49c85430a5a0c6c01f807b0016013c057819f0ee6063c09f80ad076208ac0ae809714020672005c3210016074c071893f07de021200cc0012455005600081e1038236da004c4230032047400a81371386257c00480ba802b012400a80808033012414b8049017e086200ac001009200cc00c913b026a005200cc0610091005608e8036801b0004710800d0026422c013801901c90036006802701ca428c0a280150179009e2948eb8801b003484540258116034a011c0df133d008616780a88033051489d80bc802b00048a5908b00723e82006c00103823882002c0030003008c0008025005200344dc80150032008c0028db6802b00140118048801b00340118005202a008c002800d004e00ac0108297215242b400a820f045645a4104829b021e00c456f813900b900c60118005001a1cf475b4029801a008c00280291c3e2484000400d8046009c0028031004201942368257021a03ac07f800d0086041407e86490536174c115844b0c1a066c0b6834680530004012804b0315009e0138023804602a2013c001000a0132011c0010a76019c0b981a3013a0b3a000c02100ca008c02c8031005600148408001004e0324101402780b2008c0158005210202a429c879d1c65008e0028059006200842118065007a183c0868027005202a407585d3004500a6010803100ca00f408680590052011414b90e6808b00a4013800500b2021c052908280870194018846d004203f422581288053009c010803100ca00f4086825708da016407f80fd020a1924225822b002a1eac8764027807a00a400280590042019484590f10152009c8758015045604ea013c059005201940188423000a422c0548021007a043487a8805000206b412680a1004e38ec0ba80a2807b00f402c8029000a422c05490f70a721e7471d403d800a016401e908521de02a429c879d1c6d00f601e800500b202a4803403d800a016401e80450086011c84185390f3a38d2023c00500b222fc0298fd2808b0164018842321d206b402990db025a3fc201ec02101f245a40028059002a08ac104829b007a4224022879d1c7101162bd852d008e29cc34a869d0c0628b4379403d804203e48b480150456082414d8105049600ac919803d008a011e36383df04bd0116018842308fe190201ec5d902ae17fc0814029806200a405480590042019403180d9236a00f4877846d04ae04c408b800c807b00a401880210152018c053805900ca01fc71c402980b200148428021002e0a5c84180f922d2005411582090052067c10c4029806229243ef85bb0b1603cc1d8867701360d1a00ac141027e067c01e400d8042049c0324005802a00140068e07004a00c421180288087009401884230d6500ae0158001081602cc0228e11008a02cc021802b1c35010e018806501660114021874901c9010e01580b3008a010a015c03100ca00e40158001081602cc0229006808736dc018804300c90116000805e804300c403280390042000420580470089008601080310846009402b8059005242d202bc021004a3892023c065006201c400280250002008483a840b00ad00860188065004a008402380a900c60a5c02c90b9217642dc524846d0e6a1f7c07e844b01c1011e0108047006201940128057807241ba010c0470062108c0128021035a0a5c0c580a91c1d0086023802500ae401402b8025008e41dc02d80570041016e0728219031e1d5483c405980ca00e401840578062108c02c4021808e00940108e0e808f00140128068808b009480c4031806205240224031808a011c04f8057006202a40538073015201940448257015e0234076872704560a6c14f812100b6)) (q (ReplayFast.packedGroup 3 0x2a009c0750016001400381e10536004c0c98017004a005200bc1730c8a04fc11580af0ee608246dc40158012002c0028075000e07840078003017200360068dba8027004c00580751272050438d82d7005a0acc121401380160014003800900ea24e44028013002e00b415a80350036005200bc77f00e90056002800b000e003c6dd8dbf007236c2009c00b00ea20140104011800a01d4005813d02a20652004c0090015003607b84251b6636f46e5808f1b5d002e02481e11b6e0044005898f0162005400e800d02120b043c8802d061600ba005c04903c23a1402481e10016004c1a4800301ca36dc00e80bd0046) (ReplayFast.packedGroup 1 0x166000c005807500120014007800703c2004c00881af002a0c840b98645000204fc115800d117e01ba00ac0130042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44234 : (runProg 6 (evenMask 217) (s44234,get4 s44234 0) p44234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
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
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h57 h69 h74 h75 h85 h98 h111 h114 h117 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u10 (R u2 (R u1 Z37 1) 2) 10)
  have u6 := (R u10 (R u2 (R u1 Z40 1) 2) 10)
  have u18 := (R u10 (R u2 (R u1 Z43 1) 2) 10)
  have u34 := (R u10 (R u2 (R u1 Z44 1) 2) 10)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s44234 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z3848,Z7486,(R u65 Z25 65)⟩,⟨Z1254,Z5353,Z1254,Z1254⟩,⟨(R u48 Z2038 48),Z5951,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2988,(R (R Z6799 u4 4) u18 18),Z2988,Z2988⟩⟩,⟨⟨Z403,Z4875,Z7599,Z403⟩,⟨(R u32 Z1426 32),Z5541,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2238 u75 75) u111 111),Z6136,(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,⟨(R Z3130 u57 57),(R (R Z6931 u6 6) u75 75),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z724,Z5063,(R Z7808 u119 119),Z724⟩,⟨(R u96 Z1601 96),Z5677,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2407 48),(R Z6400 u18 18),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3333,(R (R Z7027 u6 6) u119 119),Z3333,Z3333⟩⟩,⟨⟨Z1027,Z5230,Z1027,Z1027⟩,⟨(R u98 Z1848 98),Z5782,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2749,Z6646,Z2749,Z2749⟩,⟨Z3614,(R (R Z7312 u18 18) u75 75),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z187,Z3869,(R Z7517 u18 18),Z187⟩,⟨(R Z1301 u81 81),Z5391,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u112 Z2076 112),(R Z6000 u4 4),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3026,(R Z6817 u4 4),Z3026,Z3026⟩⟩,⟨⟨(R u10 (R u2 Z479 2) 10),Z4915,Z7616,(R u10 (R u2 Z479 2) 10)⟩,⟨(R Z1487 u21 21),Z5571,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2280 112),(R Z6244 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3164,(R (R Z6956 u6 6) u18 18),Z3164,Z3164⟩⟩,⟨⟨(R (R Z773 u75 75) u111 111),Z5104,(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨(R u96 Z1644 96),Z5698,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2482 112),Z6444,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3424,(R Z7066 u75 75),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z1116 u6 6) u18 18) u21 21),Z5257,(R (R (R Z1116 u6 6) u18 18) u21 21),(R (R (R Z1116 u6 6) u18 18) u21 21)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5826,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2789,(R Z6696 u119 119),Z2789,Z2789⟩,⟨Z3660,(R Z7331 u75 75),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z308,Z4733,(R (R Z7542 u18 18) u119 119),Z308⟩,⟨Z1355,Z5414,Z1355,Z1355⟩,⟨(R Z2130 u97 97),(R (R Z6040 u6 6) u75 75),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3048,(R (R Z6859 u4 4) u119 119),Z3048,Z3048⟩⟩,⟨⟨(R Z616 u75 75),Z4985,Z7706,(R Z616 u75 75)⟩,⟨(R u85 Z1512 85),Z5592,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2330,(R Z6286 u75 75),Z2330,Z2330⟩,⟨Z3207,(R Z6986 u6 6),Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5145,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5727,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨Z2645,Z6528,Z2645,Z2645⟩,⟨Z3455,(R Z7093 u18 18),Z3455,Z3455⟩⟩,⟨⟨Z1154,Z5284,Z1154,Z1154⟩,⟨Z1954,Z5847,Z1954,Z1954⟩,⟨Z2864,(R (R Z6725 u4 4) u6 6),Z2864,Z2864⟩,⟨Z3758,(R Z7403 u18 18),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z348 u69 69),Z4780,(R Z7560 u18 18),(R Z348 u69 69)⟩,⟨Z1388,Z5508,Z1388,Z1388⟩,⟨Z2193,(R Z6082 u6 6),Z2193,Z2193⟩,⟨Z3087,(R Z6888 u6 6),Z3087,Z3087⟩⟩,⟨⟨Z657,Z5042,Z7781,Z657⟩,⟨(R u96 Z1557 96),Z5643,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2362 48),(R Z6350 u18 18),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3264,(R Z7011 u6 6),Z3264,Z3264⟩⟩,⟨⟨(R Z984 u81 81),Z5187,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1808,Z5749,Z1808,Z1808⟩,⟨Z2673,Z6598,Z2673,Z2673⟩,⟨Z3528,Z7147,Z3528,Z3528⟩⟩,⟨⟨(R u32 Z1210 32),Z5306,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1989,Z5865,Z1989,Z1989⟩,⟨(R u113 Z2937 113),(R (R Z6768 u4 4) u75 75),(R u113 Z2937 113),(R u113 Z2937 113)⟩,⟨Z3813,Z7438,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3856,(R Z7493 u18 18),(R u65 Z118 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5360,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2047 48),(R Z5960 u4 4),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2996 u114 114),(R (R Z6803 u4 4) u18 18),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u65 Z450 65),Z4880,Z7603,(R u65 Z450 65)⟩,⟨(R u96 Z1440 96),Z5548,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),Z6150,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3138,(R Z6938 u6 6),Z3138,Z3138⟩⟩,⟨⟨Z738,Z5067,(R Z7814 u119 119),Z738⟩,⟨(R u96 Z1605 96),Z5683,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2457 48),Z6416,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3341,(R (R Z7031 u6 6) u119 119),Z3341,Z3341⟩⟩,⟨⟨Z1031,Z5235,Z1031,Z1031⟩,⟨(R u98 Z1856 98),Z5787,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R Z2756 u50 50),Z6656,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3618,(R (R (R Z7316 u18 18) u75 75) u119 119),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3874,(R Z7521 u18 18),(R Z191 u66 66)⟩,⟨(R Z1306 u81 81),Z5396,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6012 u4 4),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3032,(R (R Z6835 u4 4) u119 119),Z3032,Z3032⟩⟩,⟨⟨Z522,Z4920,Z7625,Z522⟩,⟨(R u85 Z1497 85),Z5576,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2292,(R Z6260 u75 75),Z2292,Z2292⟩,⟨Z3175,(R Z6962 u6 6),Z3175,Z3175⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5125,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),Z5702,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 (R Z2487 u111 111) 112),Z6500,(R u112 (R Z2487 u111 111) 112),(R u112 (R Z2487 u111 111) 112)⟩,⟨Z3432,Z7073,Z3432,Z3432⟩⟩,⟨⟨(R (R Z1121 u6 6) u18 18),Z5261,(R (R Z1121 u6 6) u18 18),(R (R Z1121 u6 6) u18 18)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5830,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2797,Z6708,Z2797,Z2797⟩,⟨Z3668,(R Z7371 u75 75),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4750,(R Z7546 u18 18),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1359 u74 74),Z5453,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2135 u97 97),(R (R Z6048 u6 6) u18 18),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3052,(R Z6863 u4 4),Z3052,Z3052⟩⟩,⟨⟨Z622,Z4997,Z7710,Z622⟩,⟨(R u32 Z1522 32),Z5597,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2341,(R Z6294 u18 18),Z2341,Z2341⟩,⟨Z3222,(R Z6990 u6 6),Z3222,Z3222⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5156,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1765,Z5733,Z1765,Z1765⟩,⟨(R (R Z2649 u50 50) u51 51),Z6572,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3465,Z7100,Z3465,Z3465⟩⟩,⟨⟨(R Z1169 u21 21),Z5289,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1958,Z5853,Z1958,Z1958⟩,⟨(R Z2888 u119 119),(R (R Z6729 u4 4) u6 6),(R Z2888 u119 119),(R Z2888 u119 119)⟩,⟨Z3762,(R (R Z7407 u18 18) u119 119),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z353,Z4796,(R Z7564 u18 18),Z353⟩,⟨Z1399,Z5519,Z1399,Z1399⟩,⟨Z2203,(R Z6090 u6 6),Z2203,Z2203⟩,⟨Z3104,(R Z6900 u6 6),Z3104,Z3104⟩⟩,⟨⟨(R Z666 u69 69),Z5049,Z7789,(R Z666 u69 69)⟩,⟨(R u96 Z1561 96),Z5648,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2376 112),(R Z6366 u18 18),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7015 u6 6),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z989,Z5192,Z989,Z989⟩,⟨(R Z1812 u97 97),Z5760,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2677 u114 114),Z6608,(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3553,(R Z7163 u119 119),Z3553,Z3553⟩⟩,⟨⟨(R u32 Z1219 32),Z5312,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1996,Z5869,Z1996,Z1996⟩,⟨Z2958,(R (R Z6777 u4 4) u75 75),Z2958,Z2958⟩,⟨Z3823,Z7443,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z3860,(R (R Z7497 u18 18) u119 119),(R Z139 u75 75)⟩,⟨Z1284,Z5369,Z1284,Z1284⟩,⟨(R u112 Z2061 112),(R (R Z5974 u4 4) u18 18),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3005,(R Z6809 u4 4),Z3005,Z3005⟩⟩,⟨⟨(R u10 Z471 10),Z4898,Z7607,(R u10 Z471 10)⟩,⟨(R u96 Z1450 96),Z5560,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),Z6160,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3150,(R (R Z6946 u6 6) u18 18),Z3150,Z3150⟩⟩,⟨⟨Z742,Z5071,(R Z7828 u119 119),Z742⟩,⟨(R u32 Z1628 32),Z5687,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2467 48),Z6428,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3390,(R Z7035 u6 6),Z3390,Z3390⟩⟩,⟨⟨Z1041,Z5242,Z1041,Z1041⟩,⟨(R u98 Z1860 98),Z5810,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2775,Z6670,Z2775,Z2775⟩,⟨Z3644,(R Z7321 u75 75),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z289,Z3878,(R Z7534 u18 18),Z289⟩,⟨Z1335,Z5406,Z1335,Z1335⟩,⟨Z2112,(R Z6020 u4 4),Z2112,Z2112⟩,⟨Z3037,(R Z6849 u4 4),Z3037,Z3037⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4929,Z7632,(R (R Z536 u3 3) u9 9)⟩,⟨Z1502,Z5581,Z1502,Z1502⟩,⟨Z2311,(R Z6270 u75 75),Z2311,Z2311⟩,⟨Z3181,(R Z6966 u6 6),Z3181,Z3181⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5135,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),Z5706,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2603 113),Z6510,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3437,(R Z7084 u18 18),Z3437,Z3437⟩⟩,⟨⟨(R u85 Z1127 85),Z5265,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1924,Z5834,Z1924,Z1924⟩,⟨(R Z2808 u51 51),(R (R (R Z6715 u4 4) u6 6) u75 75),(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3677,(R Z7376 u75 75),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z333,Z4767,(R Z7551 u18 18),Z333⟩,⟨Z1371,Z5482,Z1371,Z1371⟩,⟨Z2165,(R Z6060 u6 6),Z2165,Z2165⟩,⟨Z3074,(R Z6871 u4 4),Z3074,Z3074⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5007,Z7717,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1533 32),Z5615,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2345 u111 111),Z6320,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3234,(R Z7003 u6 6),Z3234,Z3234⟩⟩,⟨⟨Z968,Z5173,Z968,Z968⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5741,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2659,Z6580,Z2659,Z2659⟩,⟨Z3503,Z7122,Z3503,Z3503⟩⟩,⟨⟨(R u85 Z1185 85),Z5297,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u98 Z1963 98),Z5857,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2921 113),(R Z6735 u4 4),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3767,Z7412,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4822,Z7580,(R Z378 u4 4)⟩,⟨Z1408,Z5525,Z1408,Z1408⟩,⟨Z2208,(R Z6098 u6 6),Z2208,Z2208⟩,⟨Z3109,(R (R Z6923 u6 6) u75 75),Z3109,Z3109⟩⟩,⟨⟨Z671,Z5053,(R Z7793 u119 119),Z671⟩,⟨(R u32 Z1577 32),Z5658,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2386 112),(R Z6376 u18 18),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7019 u6 6),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1016,Z5204,Z1016,Z1016⟩,⟨(R Z1817 u97 97),Z5766,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2686 49),Z6620,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3560,(R Z7294 u75 75),Z3560,Z3560⟩⟩,⟨⟨(R u96 Z1235 96),Z5334,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2010,(R Z5879 u6 6),Z2010,Z2010⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6782 u4 4),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3827,Z7459,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨Z175,Z3864,(R Z7513 u18 18),Z175⟩,⟨Z1292,Z5374,Z1292,Z1292⟩,⟨(R u112 Z2070 112),(R Z5988 u4 4),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6813 u4 4),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u10 Z475 10),Z4904,Z7611,(R u10 Z475 10)⟩,⟨(R u96 Z1457 96),Z5564,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2273 112),(R Z6236 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3156 u117 117),(R (R Z6952 u6 6) u18 18),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z749,Z5091,Z7848,Z749⟩,⟨(R u32 Z1636 32),Z5694,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2478 112),(R Z6436 u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3395,(R Z7057 u75 75),Z3395,Z3395⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5252,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1879,Z5816,Z1879,Z1879⟩,⟨(R (R Z2782 u114 114) u117 117),Z6684,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3651,(R Z7327 u75 75),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3882,(R Z7538 u18 18),(R (R Z296 u66 66) u69 69)⟩,⟨Z1342,Z5410,Z1342,Z1342⟩,⟨Z2119,(R Z6028 u4 4),Z2119,Z2119⟩,⟨Z3044,(R Z6854 u4 4),Z3044,Z3044⟩⟩,⟨⟨(R Z590 u4 4),Z4936,(R Z7701 u119 119),(R Z590 u4 4)⟩,⟨Z1508,Z5585,Z1508,Z1508⟩,⟨Z2315,(R (R Z6278 u75 75) u119 119),Z2315,Z2315⟩,⟨Z3190,(R Z6970 u6 6),Z3190,Z3190⟩⟩,⟨⟨Z920,Z5141,Z920,Z920⟩,⟨(R u96 Z1656 96),Z5714,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2616 113),(R Z6518 u119 119),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3447,(R Z7089 u18 18),Z3447,Z3447⟩⟩,⟨⟨Z1134,Z5272,Z1134,Z1134⟩,⟨(R Z1948 u6 6),Z5842,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2840,(R (R Z6720 u4 4) u6 6),Z2840,Z2840⟩,⟨Z3703,(R (R Z7394 u75 75) u119 119),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z344,Z4773,(R Z7555 u18 18),Z344⟩,⟨Z1378,Z5498,Z1378,Z1378⟩,⟨(R u98 Z2176 98),(R Z6074 u6 6),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3080,(R (R Z6880 u4 4) u119 119),Z3080,Z3080⟩⟩,⟨⟨Z650,Z5038,Z7771,Z650⟩,⟨(R u96 Z1547 96),Z5634,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),(R Z6336 u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R (R Z3258 u111 111) u119 119),(R Z7007 u6 6),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨Z979,Z5183,Z979,Z979⟩,⟨Z1798,Z5745,Z1798,Z1798⟩,⟨Z2663,(R Z6588 u119 119),Z2663,Z2663⟩,⟨Z3510,Z7139,Z3510,Z3510⟩⟩,⟨⟨(R Z1199 u119 119),Z5302,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1974,Z5861,Z1974,Z1974⟩,⟨(R u113 Z2930 113),(R Z6746 u4 4),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3774,(R Z7419 u119 119),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z386,Z4853,(R Z7584 u119 119),Z386⟩,⟨(R Z1412 u75 75),Z5530,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2223,(R Z6114 u18 18),Z2223,Z2223⟩,⟨Z3119,(R (R Z6927 u6 6) u75 75),Z3119,Z3119⟩⟩,⟨⟨(R Z695 u6 6),Z5058,Z7798,(R Z695 u6 6)⟩,⟨(R u32 Z1581 32),Z5668,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2390 112),(R (R Z6388 u18 18) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3324,(R (R Z7023 u6 6) u119 119),Z3324,Z3324⟩⟩,⟨⟨Z1022,Z5221,Z1022,Z1022⟩,⟨(R (R Z1844 u4 4) u34 34),Z5776,(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,⟨(R u49 Z2698 49),Z6634,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3589,(R Z7305 u75 75),Z3589,Z3589⟩⟩,⟨⟨(R u96 Z1242 96),Z5338,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z5938 u119 119),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨Z2975,(R (R Z6793 u4 4) u18 18),Z2975,Z2975⟩,⟨Z3831,Z7477,Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z3852,Z7488,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨Z1255,Z5355,Z1255,Z1255⟩,⟨(R u48 Z2039 48),(R (R Z5954 u4 4) u6 6),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2991,(R (R Z6800 u4 4) u18 18),Z2991,Z2991⟩⟩,⟨⟨Z404,Z4877,Z7600,Z404⟩,⟨(R u32 Z1430 32),Z5543,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2240 u75 75) u111 111),Z6140,(R (R Z2240 u75 75) u111 111),(R (R Z2240 u75 75) u111 111)⟩,⟨(R Z3131 u57 57),(R (R Z6932 u6 6) u18 18),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z735,Z5064,Z7810,Z735⟩,⟨(R u96 Z1602 96),Z5679,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2410 48),Z6406,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3335,(R Z7028 u6 6),Z3335,Z3335⟩⟩,⟨⟨Z1028,Z5231,Z1028,Z1028⟩,⟨Z1852,Z5783,Z1852,Z1852⟩,⟨Z2750,Z6648,Z2750,Z2750⟩,⟨Z3615,(R (R Z7313 u18 18) u75 75),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3870,(R (R Z7518 u18 18) u119 119),(R Z188 u66 66)⟩,⟨(R Z1302 u81 81),Z5393,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2083,(R Z6002 u4 4),Z2083,Z2083⟩,⟨Z3029,(R Z6832 u4 4),Z3029,Z3029⟩⟩,⟨⟨(R u10 (R Z482 u9 9) 10),Z4916,Z7617,(R u10 (R Z482 u9 9) 10)⟩,⟨(R Z1488 u21 21),Z5572,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2281 112),(R Z6250 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3165,(R (R Z6957 u6 6) u18 18),Z3165,Z3165⟩⟩,⟨⟨(R Z774 u111 111),Z5110,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u96 Z1645 96),Z5699,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2483 112),Z6446,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3427,(R Z7067 u75 75),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z1118 u6 6) u18 18) u21 21),Z5258,(R (R (R Z1118 u6 6) u18 18) u21 21),(R (R (R Z1118 u6 6) u18 18) u21 21)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5827,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2790,(R Z6698 u119 119),Z2790,Z2790⟩,⟨Z3663,(R Z7364 u75 75),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z309,Z4734,(R Z7543 u18 18),Z309⟩,⟨(R Z1356 u74 74),Z5416,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2131 u97 97),(R Z6042 u6 6),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3049,(R Z6860 u4 4),Z3049,Z3049⟩⟩,⟨⟨(R Z617 u74 74),Z4989,Z7707,(R Z617 u74 74)⟩,⟨Z1515,Z5594,Z1515,Z1515⟩,⟨Z2338,(R Z6288 u75 75),Z2338,Z2338⟩,⟨Z3208,(R Z6987 u6 6),Z3208,Z3208⟩⟩,⟨⟨Z936,Z5146,Z936,Z936⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5728,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨Z2646,Z6530,Z2646,Z2646⟩,⟨Z3456,(R Z7094 u18 18),Z3456,Z3456⟩⟩,⟨⟨Z1165,Z5286,Z1165,Z1165⟩,⟨(R u98 Z1955 98),Z5848,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2865,(R (R Z6726 u4 4) u6 6),Z2865,Z2865⟩,⟨Z3759,(R Z7404 u18 18),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4781,(R (R Z7561 u18 18) u119 119),(R Z349 u69 69)⟩,⟨Z1390,Z5513,Z1390,Z1390⟩,⟨Z2198,(R Z6084 u6 6),Z2198,Z2198⟩,⟨Z3092,(R Z6894 u6 6),Z3092,Z3092⟩⟩,⟨⟨Z660,Z5044,Z7785,Z660⟩,⟨(R u96 Z1558 96),Z5645,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2363 48),(R Z6352 u18 18),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7012 u6 6) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z985 u81 81),Z5188,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1809,Z5750,Z1809,Z1809⟩,⟨Z2674,Z6600,Z2674,Z2674⟩,⟨Z3533,Z7150,Z3533,Z3533⟩⟩,⟨⟨(R u32 Z1215 32),Z5307,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1990,Z5866,Z1990,Z1990⟩,⟨(R u113 Z2939 113),(R (R Z6770 u4 4) u75 75),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3816,Z7439,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3857,(R Z7494 u18 18),(R u65 Z126 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5362,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),(R (R Z5966 u4 4) u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2997 u114 114),(R (R Z6804 u4 4) u18 18),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u65 Z452 65),Z4882,Z7604,(R u65 Z452 65)⟩,⟨(R u96 Z1444 96),Z5549,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2249 48),Z6152,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3141,(R Z6939 u6 6),Z3141,Z3141⟩⟩,⟨⟨Z739,Z5068,Z7816,Z739⟩,⟨(R u96 Z1606 96),Z5684,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2461 48),Z6420,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3384,(R (R Z7032 u6 6) u119 119),Z3384,Z3384⟩⟩,⟨⟨Z1036,Z5236,Z1036,Z1036⟩,⟨(R u98 Z1857 98),Z5788,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2757 u50 50),(R Z6660 u119 119),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3619,(R (R Z7317 u18 18) u75 75),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3875,(R Z7531 u18 18),(R Z193 u66 66)⟩,⟨Z1307,Z5403,Z1307,Z1307⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6014 u4 4) u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3033,(R Z6836 u4 4),Z3033,Z3033⟩⟩,⟨⟨Z531,Z4924,(R Z7627 u119 119),Z531⟩,⟨Z1499,Z5577,Z1499,Z1499⟩,⟨Z2295,(R Z6264 u75 75),Z2295,Z2295⟩,⟨Z3176,(R Z6963 u6 6),Z3176,Z3176⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5127,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),Z5703,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6504,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3433,Z7075,Z3433,Z3433⟩⟩,⟨⟨(R u85 Z1122 85),Z5262,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5831,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2801,Z6710,Z2801,Z2801⟩,⟨Z3670,(R Z7372 u75 75),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4751,(R Z7547 u18 18),(R (R Z326 u3 3) u5 5)⟩,⟨Z1360,Z5459,Z1360,Z1360⟩,⟨Z2136,(R Z6050 u6 6),Z2136,Z2136⟩,⟨Z3054,(R (R Z6865 u4 4) u119 119),Z3054,Z3054⟩⟩,⟨⟨Z628,Z4998,Z7711,Z628⟩,⟨(R u32 Z1523 32),Z5601,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2342 u111 111),Z6300,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3224,(R Z6991 u6 6),Z3224,Z3224⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5160,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5738,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6574,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3498,(R Z7103 u119 119),Z3498,Z3498⟩⟩,⟨⟨(R Z1172 u21 21),Z5291,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1959,Z5854,Z1959,Z1959⟩,⟨(R Z2890 u119 119),(R (R Z6730 u4 4) u6 6),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3763,(R Z7408 u18 18),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z374 u4 4) u6 6),Z4812,(R Z7565 u18 18),(R (R Z374 u4 4) u6 6)⟩,⟨Z1401,Z5520,Z1401,Z1401⟩,⟨Z2204,(R Z6092 u6 6),Z2204,Z2204⟩,⟨Z3105,(R (R (R Z6918 u6 6) u18 18) u75 75),Z3105,Z3105⟩⟩,⟨⟨(R Z668 u69 69),Z5050,Z7790,(R Z668 u69 69)⟩,⟨(R u32 Z1573 32),Z5649,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2377 112),(R Z6368 u18 18),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7016 u6 6),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z996,Z5197,Z996,Z996⟩,⟨(R Z1813 u97 97),Z5763,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R Z2678 u114 114),Z6612,(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3555,Z7166,Z3555,Z3555⟩⟩,⟨⟨(R u32 Z1221 32),Z5327,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1997,Z5870,Z1997,Z1997⟩,⟨Z2959,(R (R Z6778 u4 4) u75 75),Z2959,Z2959⟩,⟨Z3824,Z7453,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨Z172,Z3861,(R Z7498 u18 18),Z172⟩,⟨Z1286,Z5370,Z1286,Z1286⟩,⟨(R u112 Z2064 112),(R Z5978 u4 4),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3006,(R Z6810 u4 4),Z3006,Z3006⟩⟩,⟨⟨(R u10 Z472 10),Z4900,(R Z7608 u119 119),(R u10 Z472 10)⟩,⟨(R u96 Z1451 96),Z5561,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2260 48),Z6164,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3152 u117 117),(R (R Z6948 u6 6) u18 18),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z743,Z5072,(R Z7829 u119 119),Z743⟩,⟨(R u32 Z1629 32),Z5689,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2468 48),Z6430,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3392,(R Z7036 u6 6),Z3392,Z3392⟩⟩,⟨⟨(R u85 Z1070 85),Z5247,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1869,Z5811,Z1869,Z1869⟩,⟨Z2776,Z6672,Z2776,Z2776⟩,⟨Z3645,(R Z7323 u75 75),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z293,Z3879,(R (R Z7535 u18 18) u119 119),Z293⟩,⟨Z1337,Z5407,Z1337,Z1337⟩,⟨Z2113,(R Z6022 u4 4),Z2113,Z2113⟩,⟨Z3041,(R Z6850 u4 4),Z3041,Z3041⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4931,Z7698,(R (R Z538 u3 3) u9 9)⟩,⟨(R u85 Z1503 85),Z5582,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2312,(R Z6272 u75 75),Z2312,Z2312⟩,⟨Z3182,(R (R Z6967 u6 6) u119 119),Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5137,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),Z5707,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2604 113),Z6512,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3443,(R Z7086 u18 18),Z3443,Z3443⟩⟩,⟨⟨(R u85 Z1128 85),Z5266,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1927,Z5836,Z1927,Z1927⟩,⟨(R Z2809 u51 51),(R (R Z6716 u4 4) u6 6),(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3697,(R (R Z7388 u75 75) u119 119),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z335,Z4768,(R Z7552 u18 18),Z335⟩,⟨Z1374,Z5483,Z1374,Z1374⟩,⟨(R u98 Z2167 98),(R Z6066 u6 6),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3075,(R Z6873 u4 4),Z3075,Z3075⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5028,(R Z7723 u119 119),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),Z5624,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2347 u111 111),Z6324,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3235,(R Z7004 u6 6),Z3235,Z3235⟩⟩,⟨⟨Z969,Z5177,Z969,Z969⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5742,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2660,Z6582,Z2660,Z2660⟩,⟨Z3505,Z7123,Z3505,Z3505⟩⟩,⟨⟨(R u85 Z1186 85),Z5298,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u98 Z1967 98),Z5858,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u113 Z2924 113),(R Z6737 u4 4),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3769,Z7414,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u6 6),Z4843,Z7581,(R (R Z379 u4 4) u6 6)⟩,⟨(R Z1409 u75 75),Z5526,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2209,(R Z6100 u6 6),Z2209,Z2209⟩,⟨Z3113,(R (R Z6924 u6 6) u75 75),Z3113,Z3113⟩⟩,⟨⟨(R u10 Z677 10),Z5055,Z7794,(R u10 Z677 10)⟩,⟨(R u32 Z1578 32),Z5659,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2387 112),(R Z6380 u18 18),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3318,(R Z7020 u6 6),Z3318,Z3318⟩⟩,⟨⟨Z1017,Z5205,Z1017,Z1017⟩,⟨Z1818,Z5767,Z1818,Z1818⟩,⟨(R u49 Z2687 49),Z6624,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3561,(R Z7296 u75 75),Z3561,Z3561⟩⟩,⟨⟨(R u96 Z1236 96),Z5335,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2016,Z5918,Z2016,Z2016⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6787 u4 4),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3828,Z7460,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨Z177,Z3866,(R Z7514 u18 18),Z177⟩,⟨Z1293,Z5376,Z1293,Z1293⟩,⟨(R u112 Z2071 112),(R Z5994 u4 4),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6814 u4 4) u119 119),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u10 (R u2 Z476 2) 10),Z4905,Z7612,(R u10 (R u2 Z476 2) 10)⟩,⟨Z1466,Z5565,Z1466,Z1466⟩,⟨(R u112 Z2274 112),(R (R Z6238 u18 18) u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3157 u117 117),(R (R Z6953 u6 6) u18 18),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z764,Z5097,Z764,Z764⟩,⟨(R u32 Z1640 32),Z5695,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2479 112),Z6438,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3397,(R Z7060 u75 75),Z3397,Z3397⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5253,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1892 u33 33),Z5823,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R (R Z2783 u114 114) u117 117),Z6686,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3654,(R (R Z7328 u75 75) u119 119),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3884,(R Z7539 u18 18),(R (R Z298 u66 66) u69 69)⟩,⟨Z1348,Z5411,Z1348,Z1348⟩,⟨Z2121,(R Z6030 u6 6),Z2121,Z2121⟩,⟨Z3045,(R Z6855 u4 4),Z3045,Z3045⟩⟩,⟨⟨Z611,Z4965,Z7703,Z611⟩,⟨(R u85 Z1509 85),Z5586,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2326,(R (R Z6280 u75 75) u119 119),Z2326,Z2326⟩,⟨Z3193,(R Z6983 u6 6),Z3193,Z3193⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5142,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1657 96),Z5720,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2617 113),(R Z6520 u119 119),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3451,(R Z7090 u18 18),Z3451,Z3451⟩⟩,⟨⟨Z1139,Z5274,Z1139,Z1139⟩,⟨(R (R Z1950 u6 6) u34 34),Z5844,(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,⟨Z2841,(R (R Z6722 u4 4) u6 6),Z2841,Z2841⟩,⟨Z3704,(R Z7398 u18 18),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z345,Z4774,(R Z7556 u18 18),Z345⟩,⟨Z1380,Z5501,Z1380,Z1380⟩,⟨(R u98 Z2179 98),(R Z6076 u6 6),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3081,(R Z6882 u4 4),Z3081,Z3081⟩⟩,⟨⟨Z651,Z5039,Z7774,Z651⟩,⟨(R u96 Z1548 96),Z5636,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),Z6340,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3259 u119 119),(R Z7008 u6 6),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z980,Z5184,Z980,Z980⟩,⟨Z1799,Z5746,Z1799,Z1799⟩,⟨Z2664,Z6592,Z2664,Z2664⟩,⟨Z3512,Z7140,Z3512,Z3512⟩⟩,⟨⟨(R u32 Z1203 32),Z5303,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1977,Z5862,Z1977,Z1977⟩,⟨(R u113 Z2933 113),(R Z6747 u4 4),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3793,Z7421,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z392,Z4854,Z7586,Z392⟩,⟨(R u32 Z1419 32),Z5531,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2229,Z6120,Z2229,Z2229⟩,⟨Z3120,(R (R (R Z6928 u6 6) u75 75) u119 119),Z3120,Z3120⟩⟩,⟨⟨(R Z720 u74 74),Z5060,(R Z7799 u119 119),(R Z720 u74 74)⟩,⟨(R u32 Z1582 32),Z5669,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),(R Z6392 u18 18),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3326,(R Z7024 u6 6),Z3326,Z3326⟩⟩,⟨⟨Z1023,Z5224,Z1023,Z1023⟩,⟨(R u98 Z1845 98),Z5777,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2734,Z6636,Z2734,Z2734⟩,⟨Z3591,(R (R Z7307 u18 18) u75 75),Z3591,Z3591⟩⟩,⟨⟨(R u96 Z1244 96),Z5339,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2028 u111 111) u119 119),Z5943,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨Z2978,(R (R Z6795 u4 4) u18 18),Z2978,Z2978⟩,⟨Z3832,(R Z7479 u119 119),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z3854,(R Z7490 u18 18),(R u65 Z115 65)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5357,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2044 48),(R (R Z5956 u4 4) u6 6),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2993 u114 114),(R (R Z6801 u4 4) u18 18),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z405,Z4878,(R Z7601 u119 119),Z405⟩,⟨(R u32 Z1431 32),Z5545,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2241 u75 75) u111 111),Z6144,(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨Z3132,(R Z6933 u6 6),Z3132,Z3132⟩⟩,⟨⟨Z736,Z5065,Z7811,Z736⟩,⟨(R u96 Z1603 96),Z5681,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2411 48),Z6408,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3337,(R Z7029 u6 6),Z3337,Z3337⟩⟩,⟨⟨Z1029,Z5233,Z1029,Z1029⟩,⟨Z1853,Z5784,Z1853,Z1853⟩,⟨Z2754,Z6650,Z2754,Z2754⟩,⟨Z3616,(R (R Z7314 u18 18) u75 75),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3871,(R Z7519 u18 18),(R Z189 u66 66)⟩,⟨(R Z1304 u81 81),Z5394,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2084,(R Z6004 u4 4),Z2084,Z2084⟩,⟨Z3030,(R Z6833 u4 4),Z3030,Z3030⟩⟩,⟨⟨Z518,Z4917,(R Z7619 u119 119),Z518⟩,⟨(R Z1490 u21 21),Z5573,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2285 112),(R Z6252 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3166,(R (R Z6958 u6 6) u18 18),Z3166,Z3166⟩⟩,⟨⟨(R (R Z775 u75 75) u111 111),Z5116,(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,⟨(R u96 Z1646 96),Z5700,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2484 112),Z6448,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3428,(R Z7068 u18 18),Z3428,Z3428⟩⟩,⟨⟨(R (R Z1119 u6 6) u21 21),Z5259,(R (R Z1119 u6 6) u21 21),(R (R Z1119 u6 6) u21 21)⟩,⟨Z1899,Z5828,Z1899,Z1899⟩,⟨Z2795,(R Z6700 u119 119),Z2795,Z2795⟩,⟨Z3665,(R Z7365 u75 75),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z310,Z4744,(R Z7544 u18 18),Z310⟩,⟨(R Z1357 u74 74),Z5417,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2133 u97 97),(R Z6044 u6 6),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3050,(R Z6861 u4 4),Z3050,Z3050⟩⟩,⟨⟨Z618,Z4994,(R Z7708 u119 119),Z618⟩,⟨(R u32 Z1520 32),Z5595,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2339,(R Z6290 u75 75),Z2339,Z2339⟩,⟨Z3210,(R (R Z6988 u6 6) u119 119),Z3210,Z3210⟩⟩,⟨⟨Z941,Z5147,Z941,Z941⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5730,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨Z2647,Z6532,Z2647,Z2647⟩,⟨Z3460,Z7098,Z3460,Z3460⟩⟩,⟨⟨Z1167,Z5287,Z1167,Z1167⟩,⟨(R u98 Z1956 98),Z5849,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2866,(R (R (R Z6727 u4 4) u6 6) u119 119),Z2866,Z2866⟩,⟨Z3760,(R Z7405 u18 18),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4782,(R (R Z7562 u18 18) u119 119),(R Z350 u69 69)⟩,⟨Z1395,Z5514,Z1395,Z1395⟩,⟨Z2199,(R (R Z6086 u6 6) u119 119),Z2199,Z2199⟩,⟨Z3101,(R Z6896 u6 6),Z3101,Z3101⟩⟩,⟨⟨Z663,Z5046,(R Z7787 u119 119),Z663⟩,⟨(R u96 Z1559 96),Z5646,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),(R Z6358 u18 18),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7013 u6 6),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z986 u81 81),Z5189,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1810,Z5751,Z1810,Z1810⟩,⟨(R Z2675 u114 114),Z6604,(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3536,Z7151,Z3536,Z3536⟩⟩,⟨⟨(R u32 Z1216 32),Z5308,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1993,Z5867,Z1993,Z1993⟩,⟨Z2942,(R (R Z6773 u4 4) u75 75),Z2942,Z2942⟩,⟨Z3820,(R Z7440 u119 119),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3858,(R Z7495 u18 18),(R u65 Z127 65)⟩,⟨Z1281,Z5363,Z1281,Z1281⟩,⟨(R u48 Z2050 48),(R (R Z5968 u4 4) u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2998 u114 114),(R (R Z6805 u4 4) u18 18),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4888,Z7605,(R (R Z455 u74 74) u75 75)⟩,⟨(R u96 Z1445 96),Z5550,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),(R Z6156 u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3144,(R (R Z6942 u6 6) u119 119),Z3144,Z3144⟩⟩,⟨⟨Z740,Z5069,Z7817,Z740⟩,⟨(R u96 Z1607 96),Z5685,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2462 48),Z6424,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3385,(R (R Z7033 u6 6) u119 119),Z3385,Z3385⟩⟩,⟨⟨Z1037,Z5240,Z1037,Z1037⟩,⟨(R u98 Z1858 98),Z5801,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R Z2759 u50 50),Z6664,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3620,(R (R Z7318 u18 18) u75 75),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z287,Z3876,(R Z7532 u18 18),Z287⟩,⟨(R u10 Z1313 10),Z5404,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6016 u4 4) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3034,(R Z6837 u4 4),Z3034,Z3034⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4926,(R Z7628 u119 119),(R (R Z533 u3 3) u9 9)⟩,⟨(R u85 Z1500 85),Z5578,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2300,(R Z6266 u75 75),Z2300,Z2300⟩,⟨Z3179,(R Z6964 u6 6),Z3179,Z3179⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5132,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),Z5704,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2512 113),Z6506,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3434,Z7080,Z3434,Z3434⟩⟩,⟨⟨(R u85 Z1125 85),Z5263,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5832,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2802,Z6712,Z2802,Z2802⟩,⟨Z3672,(R (R Z7373 u75 75) u119 119),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z331,Z4757,(R (R Z7548 u18 18) u119 119),Z331⟩,⟨Z1368,Z5472,Z1368,Z1368⟩,⟨(R u10 Z2146 10),(R Z6052 u6 6),(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3066,(R Z6867 u4 4),Z3066,Z3066⟩⟩,⟨⟨Z634,Z4999,Z7713,Z634⟩,⟨(R u32 Z1531 32),Z5603,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2343 u111 111),Z6308,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3228,(R Z7001 u6 6),Z3228,Z3228⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5164,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5739,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6576,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3500,Z7120,Z3500,Z3500⟩⟩,⟨⟨(R u85 Z1175 85),Z5292,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1960,Z5855,Z1960,Z1960⟩,⟨(R Z2891 u119 119),(R (R Z6732 u4 4) u75 75),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3764,(R Z7409 u18 18),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u6 6),Z4820,(R Z7566 u18 18),(R (R Z375 u4 4) u6 6)⟩,⟨Z1404,Z5522,Z1404,Z1404⟩,⟨Z2205,(R Z6094 u6 6),Z2205,Z2205⟩,⟨Z3107,(R (R Z6919 u6 6) u75 75),Z3107,Z3107⟩⟩,⟨⟨(R Z669 u69 69),Z5051,(R Z7791 u119 119),(R Z669 u69 69)⟩,⟨(R u32 Z1575 32),Z5652,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2378 112),(R Z6370 u18 18),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7017 u6 6),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z1014 u4 4),Z5198,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R Z1814 u97 97),Z5764,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R Z2680 u114 114),(R Z6614 u119 119),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3557,(R Z7169 u119 119),Z3557,Z3557⟩⟩,⟨⟨(R u96 Z1229 96),Z5330,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2004,Z5871,Z2004,Z2004⟩,⟨Z2962,(R (R Z6779 u4 4) u18 18),Z2962,Z2962⟩,⟨Z3825,Z7454,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨Z173,Z3862,(R Z7499 u18 18),Z173⟩,⟨Z1287,Z5371,Z1287,Z1287⟩,⟨(R u112 Z2065 112),(R Z5980 u4 4),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3009,(R Z6811 u4 4),Z3009,Z3009⟩⟩,⟨⟨(R u10 (R u2 Z473 2) 10),Z4901,Z7609,(R u10 (R u2 Z473 2) 10)⟩,⟨(R u96 Z1452 96),Z5562,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),Z6166,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3153 u117 117),(R (R Z6950 u6 6) u18 18),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z747,Z5077,(R Z7844 u119 119),Z747⟩,⟨(R u32 Z1632 32),Z5692,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2471 48),Z6432,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3393,(R (R Z7054 u18 18) u75 75),Z3393,Z3393⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5250,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1871,Z5813,Z1871,Z1871⟩,⟨Z2780,(R Z6676 u119 119),Z2780,Z2780⟩,⟨Z3647,(R Z7325 u75 75),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3880,(R Z7536 u18 18),(R (R Z294 u66 66) u69 69)⟩,⟨Z1338,Z5408,Z1338,Z1338⟩,⟨Z2115,(R Z6024 u4 4),Z2115,Z2115⟩,⟨Z3042,(R Z6851 u4 4),Z3042,Z3042⟩⟩,⟨⟨Z565,Z4932,Z7699,Z565⟩,⟨(R u85 Z1506 85),Z5583,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2313,(R Z6274 u75 75),Z2313,Z2313⟩,⟨Z3184,(R Z6968 u6 6),Z3184,Z3184⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5138,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),Z5712,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2605 113),Z6514,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3445,(R Z7087 u18 18),Z3445,Z3445⟩⟩,⟨⟨(R u85 Z1129 85),Z5267,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1932,Z5837,Z1932,Z1932⟩,⟨(R Z2810 u51 51),(R (R (R Z6717 u4 4) u6 6) u18 18),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3699,(R Z7389 u75 75),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z336,Z4771,(R (R Z7553 u18 18) u119 119),Z336⟩,⟨Z1375,Z5487,Z1375,Z1375⟩,⟨Z2168,(R Z6070 u6 6),Z2168,Z2168⟩,⟨Z3077,(R (R Z6874 u4 4) u119 119),Z3077,Z3077⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5030,(R Z7729 u119 119),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),Z5626,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),Z6328,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3236,(R (R Z7005 u6 6) u119 119),Z3236,Z3236⟩⟩,⟨⟨Z971,Z5178,Z971,Z971⟩,⟨Z1796,Z5743,Z1796,Z1796⟩,⟨Z2661,Z6584,Z2661,Z2661⟩,⟨Z3506,(R Z7124 u119 119),Z3506,Z3506⟩⟩,⟨⟨(R u85 Z1188 85),Z5299,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u98 Z1968 98),Z5859,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2927 113),(R Z6739 u4 4),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3771,Z7415,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z380,Z4846,Z7582,Z380⟩,⟨(R Z1410 u75 75),Z5528,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2217,(R Z6108 u75 75),Z2217,Z2217⟩,⟨Z3114,(R (R Z6925 u6 6) u75 75),Z3114,Z3114⟩⟩,⟨⟨(R u10 Z678 10),Z5056,Z7795,(R u10 Z678 10)⟩,⟨(R u32 Z1579 32),Z5661,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2388 112),(R Z6382 u18 18),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3320,(R Z7021 u6 6),Z3320,Z3320⟩⟩,⟨⟨Z1018,Z5211,Z1018,Z1018⟩,⟨Z1824,Z5774,Z1824,Z1824⟩,⟨(R u49 Z2692 49),Z6628,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3572,(R Z7298 u75 75),Z3572,Z3572⟩⟩,⟨⟨(R u96 Z1238 96),Z5336,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2024 u111 111) u119 119),Z5926,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6790 u4 4),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3829,Z7467,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3867,(R Z7515 u18 18),Z185⟩,⟨Z1296,Z5381,Z1296,Z1296⟩,⟨(R u112 Z2073 112),(R Z5996 u4 4),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6815 u4 4),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u10 (R u2 Z477 2) 10),Z4906,Z7613,(R u10 (R u2 Z477 2) 10)⟩,⟨Z1476,Z5569,Z1476,Z1476⟩,⟨(R u112 Z2275 112),(R (R Z6240 u18 18) u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3158,(R (R Z6954 u6 6) u18 18),Z3158,Z3158⟩⟩,⟨⟨(R Z771 u75 75),Z5100,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1642 32),Z5696,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2480 112),Z6440,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3399,(R Z7063 u75 75),Z3399,Z3399⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5255,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5824,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2785 u114 114) u117 117),Z6688,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3656,(R Z7329 u75 75),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3885,(R Z7540 u18 18),(R Z299 u66 66)⟩,⟨Z1351,Z5412,Z1351,Z1351⟩,⟨Z2122,(R Z6032 u6 6),Z2122,Z2122⟩,⟨Z3046,(R Z6856 u4 4),Z3046,Z3046⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4979,Z7704,(R (R Z612 u74 74) u75 75)⟩,⟨(R u85 Z1510 85),Z5589,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2327,(R Z6282 u75 75),Z2327,Z2327⟩,⟨Z3202,(R Z6984 u6 6),Z3202,Z3202⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5143,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1658 96),Z5724,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2626 u119 119),Z6524,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3452,(R (R Z7091 u18 18) u119 119),Z3452,Z3452⟩⟩,⟨⟨Z1147,Z5276,Z1147,Z1147⟩,⟨(R u98 Z1951 98),Z5845,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2852,(R (R Z6723 u4 4) u6 6),Z2852,Z2852⟩,⟨Z3706,(R Z7400 u18 18),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z346,Z4778,(R (R Z7557 u18 18) u119 119),Z346⟩,⟨Z1381,Z5505,Z1381,Z1381⟩,⟨(R Z2185 u74 74),(R Z6078 u6 6),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3082,(R Z6883 u4 4),Z3082,Z3082⟩⟩,⟨⟨Z654,Z5040,Z7775,Z654⟩,⟨(R u96 Z1549 96),Z5637,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2360 48),Z6344,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R (R Z3261 u111 111) u119 119),(R Z7009 u6 6),(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨Z981,Z5185,Z981,Z981⟩,⟨Z1800,Z5747,Z1800,Z1800⟩,⟨Z2671,Z6594,Z2671,Z2671⟩,⟨Z3514,(R Z7141 u119 119),Z3514,Z3514⟩⟩,⟨⟨(R u32 Z1206 32),Z5304,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1978,Z5863,Z1978,Z1978⟩,⟨(R u113 Z2934 113),(R (R (R Z6765 u4 4) u18 18) u75 75),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3794,Z7422,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z400,Z4860,Z7597,Z400⟩,⟨(R u32 Z1420 32),Z5537,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2236 u111 111),Z6128,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3121,(R (R Z6929 u6 6) u75 75),Z3121,Z3121⟩⟩,⟨⟨Z721,Z5061,Z7801,Z721⟩,⟨(R u96 Z1599 96),Z5671,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2404 48),(R Z6396 u18 18),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3328,(R Z7025 u6 6),Z3328,Z3328⟩⟩,⟨⟨Z1024,Z5227,Z1024,Z1024⟩,⟨(R u98 Z1846 98),Z5778,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2736,(R Z6640 u119 119),Z2736,Z2736⟩,⟨Z3595,(R (R Z7309 u18 18) u75 75),Z3595,Z3595⟩⟩,⟨⟨(R u96 Z1245 96),Z5348,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2029 u111 111) u119 119),Z5946,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z2984,(R (R Z6797 u4 4) u18 18),Z2984,Z2984⟩,⟨Z3842,Z7482,Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z117 65),Z3855,(R Z7492 u18 18),(R u65 Z117 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5359,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),(R Z5958 u4 4),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2994 u114 114),(R (R (R Z6802 u4 4) u18 18) u119 119),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u65 Z449 65),Z4879,Z7602,(R u65 Z449 65)⟩,⟨(R u32 Z1432 32),Z5547,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2243 48),Z6148,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3135,(R Z6935 u6 6),Z3135,Z3135⟩⟩,⟨⟨Z737,Z5066,(R Z7813 u119 119),Z737⟩,⟨(R u96 Z1604 96),Z5682,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2456 48),Z6414,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3339,(R Z7030 u6 6),Z3339,Z3339⟩⟩,⟨⟨Z1030,Z5234,Z1030,Z1030⟩,⟨Z1854,Z5785,Z1854,Z1854⟩,⟨(R Z2755 u50 50),Z6652,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3617,(R (R Z7315 u18 18) u75 75),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3873,(R Z7520 u18 18),(R Z190 u66 66)⟩,⟨(R Z1305 u81 81),Z5395,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6008 u4 4),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3031,(R Z6834 u4 4),Z3031,Z3031⟩⟩,⟨⟨Z519,Z4918,(R Z7623 u119 119),Z519⟩,⟨(R Z1491 u21 21),Z5574,(R Z1491 u21 21),(R Z1491 u21 21)⟩,⟨(R u112 Z2286 112),(R Z6258 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3167,(R Z6960 u6 6),Z3167,Z3167⟩⟩,⟨⟨Z777,Z5122,Z777,Z777⟩,⟨(R u96 Z1647 96),Z5701,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2485 112),Z6498,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3430,Z7071,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z1120 u6 6) u18 18) u21 21),Z5260,(R (R (R Z1120 u6 6) u18 18) u21 21),(R (R (R Z1120 u6 6) u18 18) u21 21)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5829,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2796,Z6704,Z2796,Z2796⟩,⟨Z3666,(R (R Z7366 u75 75) u119 119),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z320,Z4745,(R Z7545 u18 18),Z320⟩,⟨(R Z1358 u74 74),Z5451,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2134 u97 97),(R (R Z6046 u6 6) u18 18),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3051,(R Z6862 u4 4),Z3051,Z3051⟩⟩,⟨⟨Z621,Z4996,Z7709,Z621⟩,⟨(R u32 Z1521 32),Z5596,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2340,(R Z6292 u75 75),Z2340,Z2340⟩,⟨Z3211,(R Z6989 u6 6),Z3211,Z3211⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5152,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5731,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨Z2648,Z6570,Z2648,Z2648⟩,⟨Z3462,Z7099,Z3462,Z3462⟩⟩,⟨⟨Z1168,Z5288,Z1168,Z1168⟩,⟨(R u98 Z1957 98),Z5852,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2887 u119 119),(R (R Z6728 u4 4) u6 6),(R Z2887 u119 119),(R Z2887 u119 119)⟩,⟨Z3761,(R Z7406 u18 18),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4783,(R (R Z7563 u18 18) u119 119),(R Z352 u69 69)⟩,⟨Z1397,Z5518,Z1397,Z1397⟩,⟨Z2202,(R (R Z6088 u6 6) u119 119),Z2202,Z2202⟩,⟨Z3103,(R Z6898 u6 6),Z3103,Z3103⟩⟩,⟨⟨(R Z665 u69 69),Z5047,Z7788,(R Z665 u69 69)⟩,⟨(R u96 Z1560 96),Z5647,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2375 112),(R Z6360 u18 18),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7014 u6 6),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z988 u81 81),Z5191,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1811,Z5752,Z1811,Z1811⟩,⟨(R Z2676 u114 114),Z6606,(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3540,Z7157,Z3540,Z3540⟩⟩,⟨⟨(R u32 Z1218 32),Z5309,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1994,Z5868,Z1994,Z1994⟩,⟨Z2946,(R (R Z6776 u4 4) u75 75),Z2946,Z2946⟩,⟨Z3821,Z7442,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3859,(R Z7496 u18 18),(R u65 Z130 65)⟩,⟨Z1283,Z5368,Z1283,Z1283⟩,⟨(R u112 Z2058 112),(R Z5970 u4 4),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2999,(R Z6807 u4 4),Z2999,Z2999⟩⟩,⟨⟨(R u10 (R u2 Z470 2) 10),Z4893,Z7606,(R u10 (R u2 Z470 2) 10)⟩,⟨(R u96 Z1446 96),Z5558,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),Z6158,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3147,(R Z6943 u6 6),Z3147,Z3147⟩⟩,⟨⟨Z741,Z5070,(R Z7823 u119 119),Z741⟩,⟨(R u96 Z1608 96),Z5686,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2466 48),Z6426,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3388,(R Z7034 u6 6),Z3388,Z3388⟩⟩,⟨⟨Z1040,Z5241,Z1040,Z1040⟩,⟨(R u98 Z1859 98),Z5806,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2774,Z6668,Z2774,Z2774⟩,⟨Z3642,(R (R Z7319 u18 18) u75 75),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z288,Z3877,(R Z7533 u18 18),Z288⟩,⟨(R u10 Z1317 10),Z5405,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨Z2110,(R Z6018 u4 4),Z2110,Z2110⟩,⟨Z3035,(R Z6838 u4 4),Z3035,Z3035⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4928,(R Z7629 u119 119),(R (R Z534 u3 3) u9 9)⟩,⟨(R u85 Z1501 85),Z5580,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2306,(R Z6268 u75 75),Z2306,Z2306⟩,⟨Z3180,(R Z6965 u6 6),Z3180,Z3180⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5133,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),Z5705,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z6508,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,⟨Z3436,(R Z7082 u18 18),Z3436,Z3436⟩⟩,⟨⟨(R u85 Z1126 85),Z5264,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5833,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2807,(R (R Z6713 u4 4) u6 6),Z2807,Z2807⟩,⟨Z3675,(R Z7374 u75 75),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z332,Z4763,(R Z7550 u18 18),Z332⟩,⟨Z1369,Z5480,Z1369,Z1369⟩,⟨(R u98 Z2164 98),(R Z6058 u6 6),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3068,(R Z6868 u4 4),Z3068,Z3068⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5001,(R Z7714 u119 119),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1532 32),Z5606,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2344 u111 111),Z6316,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3233,(R Z7002 u6 6),Z3233,Z3233⟩⟩,⟨⟨Z967,Z5167,Z967,Z967⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5740,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6578,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3501,Z7121,Z3501,Z3501⟩⟩,⟨⟨(R u85 Z1177 85),Z5293,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u98 Z1962 98),Z5856,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2892,(R (R Z6734 u4 4) u18 18),Z2892,Z2892⟩,⟨Z3765,(R Z7410 u18 18),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z377 u6 6),Z4821,Z7579,(R Z377 u6 6)⟩,⟨(R Z1407 u75 75),Z5524,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2207,(R Z6096 u6 6),Z2207,Z2207⟩,⟨Z3108,(R (R Z6921 u6 6) u75 75),Z3108,Z3108⟩⟩,⟨⟨(R Z670 u69 69),Z5052,(R Z7792 u119 119),(R Z670 u69 69)⟩,⟨(R u32 Z1576 32),Z5657,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2385 112),(R Z6372 u18 18),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7018 u6 6) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z5203,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨(R Z1815 u97 97),Z5765,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2682 49),(R Z6616 u119 119),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3559,(R (R Z7293 u18 18) u75 75),Z3559,Z3559⟩⟩,⟨⟨(R u96 Z1232 96),Z5332,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2007,Z5872,Z2007,Z2007⟩,⟨Z2965,(R Z6780 u4 4),Z2965,Z2965⟩,⟨Z3826,Z7458,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨Z174,Z3863,(R Z7500 u18 18),Z174⟩,⟨Z1290,Z5372,Z1290,Z1290⟩,⟨(R u112 Z2067 112),(R Z5986 u4 4),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3018,(R Z6812 u4 4),Z3018,Z3018⟩⟩,⟨⟨(R u10 (R u2 Z474 2) 10),Z4903,Z7610,(R u10 (R u2 Z474 2) 10)⟩,⟨(R u96 Z1456 96),Z5563,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2269 112),Z6168,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3155 u117 117),(R (R Z6951 u6 6) u18 18),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z748,Z5083,(R Z7845 u119 119),Z748⟩,⟨(R u32 Z1633 32),Z5693,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2477 112),(R Z6434 u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3394,(R Z7055 u75 75),Z3394,Z3394⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5251,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1873,Z5815,Z1873,Z1873⟩,⟨(R (R Z2781 u114 114) u117 117),Z6680,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3649,(R Z7326 u75 75),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3881,(R Z7537 u18 18),(R (R Z295 u66 66) u69 69)⟩,⟨Z1340,Z5409,Z1340,Z1340⟩,⟨Z2116,(R Z6026 u4 4),Z2116,Z2116⟩,⟨Z3043,(R (R Z6852 u4 4) u119 119),Z3043,Z3043⟩⟩,⟨⟨(R u10 Z569 10),Z4935,Z7700,(R u10 Z569 10)⟩,⟨(R u85 Z1507 85),Z5584,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2314,(R Z6276 u75 75),Z2314,Z2314⟩,⟨Z3189,(R Z6969 u6 6),Z3189,Z3189⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5139,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),Z5713,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2615 113),Z6516,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3446,(R Z7088 u18 18),Z3446,Z3446⟩⟩,⟨⟨(R u85 Z1131 85),Z5269,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z1946 u6 6) u34 34),Z5840,(R (R Z1946 u6 6) u34 34),(R (R Z1946 u6 6) u34 34)⟩,⟨(R Z2813 u51 51),(R (R Z6718 u4 4) u6 6),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3701,(R Z7391 u75 75),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z343,Z4772,(R Z7554 u18 18),Z343⟩,⟨Z1376,Z5493,Z1376,Z1376⟩,⟨(R u98 Z2170 98),(R Z6072 u6 6),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3078,(R Z6877 u4 4),Z3078,Z3078⟩⟩,⟨⟨Z645,Z5036,Z7769,Z645⟩,⟨(R u96 Z1546 96),Z5628,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),Z6332,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3250,(R Z7006 u6 6),Z3250,Z3250⟩⟩,⟨⟨Z972,Z5182,Z972,Z972⟩,⟨Z1797,Z5744,Z1797,Z1797⟩,⟨Z2662,(R Z6586 u119 119),Z2662,Z2662⟩,⟨Z3509,Z7127,Z3509,Z3509⟩⟩,⟨⟨Z1191,Z5300,Z1191,Z1191⟩,⟨(R u98 Z1969 98),Z5860,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u113 Z2928 113),(R Z6740 u4 4),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3773,Z7416,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z385,Z4848,Z7583,Z385⟩,⟨(R Z1411 u75 75),Z5529,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2218,Z6112,Z2218,Z2218⟩,⟨Z3115,(R (R Z6926 u6 6) u75 75),Z3115,Z3115⟩⟩,⟨⟨(R u10 Z690 10),Z5057,Z7796,(R u10 Z690 10)⟩,⟨(R u32 Z1580 32),Z5662,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2389 112),(R Z6384 u18 18),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3322,(R Z7022 u6 6),Z3322,Z3322⟩⟩,⟨⟨Z1019,Z5217,Z1019,Z1019⟩,⟨(R Z1843 u4 4),Z5775,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u49 Z2693 49),Z6632,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3577,(R (R Z7303 u75 75) u119 119),Z3577,Z3577⟩⟩,⟨⟨(R u96 Z1241 96),Z5337,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2025 u111 111),Z5930,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6791 u4 4),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3830,Z7472,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3868,(R Z7516 u18 18),Z186⟩,⟨Z1299,Z5389,Z1299,Z1299⟩,⟨(R u112 Z2074 112),(R Z5998 u4 4),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6816 u4 4),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u10 Z478 10),Z4910,(R Z7614 u119 119),(R u10 Z478 10)⟩,⟨Z1485,Z5570,Z1485,Z1485⟩,⟨(R u112 Z2279 112),(R Z6242 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3163,(R (R (R Z6955 u6 6) u18 18) u119 119),Z3163,Z3163⟩⟩,⟨⟨(R (R Z772 u75 75) u111 111),Z5101,(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,⟨(R u96 Z1643 96),Z5697,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2481 112),Z6442,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3417,(R Z7065 u75 75),Z3417,Z3417⟩⟩,⟨⟨Z1095,Z5256,Z1095,Z1095⟩,⟨(R (R Z1894 u5 5) u33 33),Z5825,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2786 u114 114),(R Z6692 u119 119),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3658,(R Z7330 u75 75),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z300,Z3886,(R Z7541 u18 18),Z300⟩,⟨(R Z1354 u74 74),Z5413,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2128,(R (R Z6038 u6 6) u75 75),Z2128,Z2128⟩,⟨Z3047,(R Z6858 u4 4),Z3047,Z3047⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4984,Z7705,(R (R Z614 u74 74) u75 75)⟩,⟨Z1511,Z5591,Z1511,Z1511⟩,⟨Z2329,(R Z6284 u75 75),Z2329,Z2329⟩,⟨Z3206,(R Z6985 u6 6),Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5144,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u98 Z1749 98),Z5726,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2628,Z6526,Z2628,Z2628⟩,⟨Z3454,(R Z7092 u18 18),Z3454,Z3454⟩⟩,⟨⟨Z1148,Z5280,Z1148,Z1148⟩,⟨Z1953,Z5846,Z1953,Z1953⟩,⟨Z2856,(R (R Z6724 u4 4) u6 6),Z2856,Z2856⟩,⟨Z3756,(R Z7402 u18 18),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z347 u69 69),Z4779,(R Z7559 u18 18),(R Z347 u69 69)⟩,⟨Z1385,Z5507,Z1385,Z1385⟩,⟨Z2189,(R Z6080 u6 6),Z2189,Z2189⟩,⟨Z3086,(R (R Z6887 u6 6) u18 18),Z3086,Z3086⟩⟩,⟨⟨Z656,Z5041,Z7780,Z656⟩,⟨(R u96 Z1556 96),Z5642,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2361 48),Z6348,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R (R Z3262 u111 111) u119 119),(R Z7010 u6 6),(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨(R Z983 u81 81),Z5186,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1801,Z5748,Z1801,Z1801⟩,⟨Z2672,Z6596,Z2672,Z2672⟩,⟨Z3515,Z7145,Z3515,Z3515⟩⟩,⟨⟨(R u32 Z1209 32),Z5305,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1984,Z5864,Z1984,Z1984⟩,⟨(R u113 Z2936 113),(R (R Z6766 u4 4) u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3810,Z7435,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z401,Z4865,Z7598,Z401⟩,⟨(R u32 Z1425 32),Z5540,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2237 u75 75) u111 111),Z6134,(R (R Z2237 u75 75) u111 111),(R (R Z2237 u75 75) u111 111)⟩,⟨Z3125,(R (R Z6930 u6 6) u75 75),Z3125,Z3125⟩⟩,⟨⟨(R Z723 u74 74),Z5062,Z7803,(R Z723 u74 74)⟩,⟨(R u96 Z1600 96),Z5674,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2405 48),(R Z6398 u18 18),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3331,(R Z7026 u6 6),Z3331,Z3331⟩⟩,⟨⟨Z1025,Z5229,Z1025,Z1025⟩,⟨(R u98 Z1847 98),Z5779,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2748,Z6644,Z2748,Z2748⟩,⟨Z3613,(R (R Z7311 u18 18) u75 75),Z3613,Z3613⟩⟩,⟨⟨(R u96 Z1247 96),Z5350,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2032 48),Z5950,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2985,(R (R Z6798 u4 4) u18 18),Z2985,Z2985⟩,⟨Z3847,(R Z7485 u119 119),Z3847,Z3847⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44234 ok44234)
