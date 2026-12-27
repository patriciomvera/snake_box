import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s42278 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522857) (lf 909835981346619418) (lf 90117)) (node (lf 129754184654988) (lf 918833290969448500) (lf 129754184654988) (lf 129754184654988)) (node (lf 59928820162629) (lf 7896026217641687826484) (lf 59928820162629) (lf 59928820162629)) (node (lf 1990891) (lf 1098953083654569992) (lf 1990891) (lf 1990891))) (node (node (lf 112161730035853) (lf 3408225) (lf 115455700910116) (lf 112161730035853)) (node (lf 34638307680279) (lf 1135020366734786638) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027448521) (lf 88520215904270) (lf 14027448521) (lf 14027448521)) (node (lf 8523735087) (lf 1107962482066784268) (lf 8523735087) (lf 8523735087))) (node (node (lf 47830836371463) (lf 1116982327450206224) (lf 909834881834975282) (lf 47830836371463)) (node (lf 8389107757) (lf 6641539518842936737816) (lf 8389107757) (lf 8389107757)) (node (lf 122609976533143) (lf 17247879206) (lf 122609976533143) (lf 122609976533143)) (node (lf 113643749955258445145505848) (lf 8707773007988211138574) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 855771900802154638) (lf 954852741804097566) (lf 9002920943954426413126) (lf 855771900802154638)) (node (lf 46734143692805) (lf 8043708243428550230044) (lf 46734143692805) (lf 46734143692805)) (node (lf 6241820701) (lf 8707502788712033533960) (lf 6241820701) (lf 6241820701)) (node (lf 1153061709118423230) (lf 9076680872263355498518) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 1543626759) (lf 3424567) (lf 1098993765584617498) (lf 1543626759)) (node (lf 11812593806) (lf 927848737836482614) (lf 11812593806) (lf 11812593806)) (node (lf 114912724033677) (lf 8855355999663247949896) (lf 114912724033677) (lf 114912724033677)) (node (lf 909383) (lf 76968230076428) (lf 909383) (lf 909383))) (node (node (lf 95668115996815) (lf 3277173) (lf 108856349179942) (lf 95668115996815)) (node (lf 3825655861) (lf 1144031966183538774) (lf 3825655861) (lf 3825655861)) (node (lf 120410953392339) (lf 141297311350806) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662547) (lf 78067741704206) (lf 16443662547) (lf 16443662547))) (node (node (lf 963870386419851410) (lf 900809545872900120) (lf 111057654333490) (lf 963870386419851410)) (node (lf 4228341791) (lf 7896017195049270280216) (lf 4228341791) (lf 4228341791)) (node (lf 5973385241) (lf 891820489163980868) (lf 5973385241) (lf 5973385241)) (node (lf 1702428837122097210) (lf 1107963581578461198) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 29140078338053) (lf 900812295390167080) (lf 945866979402203210) (lf 29140078338053)) (node (lf 5839118407) (lf 6715398556030482104350) (lf 5839118407) (lf 5839118407)) (node (lf 6376087639) (lf 9224047651573859532808) (lf 6376087639) (lf 6376087639)) (node (lf 3326211) (lf 1098960780235964438) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110512261243017) (lf 3424585) (lf 6979633188) (lf 110512261243017)) (node (lf 11879702673) (lf 981891933633462330) (lf 11879702673) (lf 11879702673)) (node (lf 61028197556239) (lf 882794046778015752) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846250187) (lf 76973196214284) (lf 16846250187) (lf 16846250187))) (node (node (lf 114908697059465) (lf 3375485) (lf 1062958370958917670) (lf 114908697059465)) (node (lf 16711622837) (lf 6862873421732043227152) (lf 16711622837) (lf 16711622837)) (node (lf 134704470319301) (lf 10805428250) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028021) (lf 78072707842062) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 32437539397643) (lf 819744752848519196) (lf 134148204118066) (lf 32437539397643)) (node (lf 17114325167) (lf 7379409283991684235292) (lf 17114325167) (lf 17114325167)) (node (lf 67626206978131) (lf 1062960573539254346) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727732084797) (lf 82466727821334) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 31338833174565) (lf 837764099630121004) (lf 115456103743570) (lf 31338833174565)) (node (lf 114912455614661) (lf 7379535385880762466334) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967038111) (lf 74770146443272) (lf 14967038111) (lf 14967038111)) (node (lf 3211543) (lf 129749620129818) (lf 3211543) (lf 3211543)))) (node (node (node (lf 15944059559941) (lf 3227987) (lf 909834881834975268) (lf 15944059559941)) (node (lf 33538661834789) (lf 1144024267454660680) (lf 33538661834789) (lf 33538661834789)) (node (lf 936862535504150670) (lf 891801246301208588) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507057627309) (lf 882782499758440460) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12147990675) (lf 734172510832263184) (lf 129749620686886) (lf 12147990675)) (node (lf 94905178124558541550665754) (lf 8043492064049366286352) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038939215151174) (lf 10805428260) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975031351) (lf 78072305303566) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478164998020239958028) (lf 1144003926019784732) (lf 945863680867319876) (lf 10478164998020239958028)) (node (lf 1564849) (lf 8043564128240474112028) (lf 1564849) (lf 1564849)) (node (lf 122610245066955) (lf 630578717038575624) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445872513899808129212) (lf 1062931982679588886) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 163830319906826) (lf 819750800632234030) (lf 9224471044914414518380) (lf 163830319906826)) (node (lf 1486230763086635018) (lf 8043744273325080887326) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 106390194915959185433296928) (lf 1107960283043086344) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440925) (lf 108856349179930) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597587) (lf 3309867) (lf 108859033698330) (lf 1597587)) (node (lf 3288719399) (lf 954870335466537012) (lf 3288719399) (lf 3288719399)) (node (lf 100344827939109294114947084) (lf 8855401025763917086774) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1990819) (lf 639588114645499916) (lf 1990819) (lf 1990819))) (node (node (lf 43432789811215) (lf 3514795) (lf 1126015363751493668) (lf 43432789811215)) (node (lf 65424633159703) (lf 981901277938794580) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948557) (lf 945844441963970574) (lf 16174948557) (lf 16174948557)) (node (lf 62129856946281) (lf 9224470992137856385036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10256777044238889312262) (lf 878287699444989976) (lf 107759522054194) (lf 10256777044238889312262)) (node (lf 12685107357) (lf 8043492068447412797464) (lf 12685107357) (lf 12685107357)) (node (lf 8191327264458147414166) (lf 137449758998566) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775325369) (lf 945833994053369870) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8191210140627843072142) (lf 981874339568369694) (lf 945864780781600838) (lf 8191210140627843072142)) (node (lf 1459212463588810756) (lf 8855419025868775440412) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14832853205) (lf 675614712641273864) (lf 14832853205) (lf 14832853205)) (node (lf 1056889) (lf 9076689879462610255894) (lf 1056889) (lf 1056889)))) (node (node (node (lf 4764917767) (lf 3375425) (lf 7382827034) (lf 4764917767)) (node (lf 3288719405) (lf 981891933365026870) (lf 3288719405) (lf 3288719405)) (node (lf 130305886822541) (lf 88520082333708) (lf 130305886822541) (lf 130305886822541)) (node (lf 581671) (lf 945832893064888332) (lf 581671) (lf 581671))) (node (node (lf 113261375897743) (lf 3408249) (lf 129749620244518) (lf 113261375897743)) (node (lf 3825639465) (lf 1144034163059310682) (lf 3825639465) (lf 3825639465)) (node (lf 8929206034056095482002) (lf 1107967980363235350) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 909805195020681230) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028833030774806) (lf 963859940656201752) (lf 1107996566926999602) (lf 10330573028833030774806)) (node (lf 8523341879) (lf 9371765728147973521432) (lf 8523341879) (lf 8523341879)) (node (lf 14564384981) (lf 1062957271447273505) (lf 14564384981) (lf 14564384981)) (node (lf 140204713140443) (lf 82465922433046) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1315079681447600132) (lf 954855490918711336) (lf 9076743951245441122378) (lf 1315079681447600132)) (node (lf 117661167575234) (lf 6715425577628246376478) (lf 117661167575234) (lf 117661167575234)) (node (lf 6376054863) (lf 1107960283042889736) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 9224434968838395494422) (lf 3514795) (lf 3514795)))) (node (node (node (lf 109962438312073) (lf 3162443) (lf 135247849373732) (lf 109962438312073)) (node (lf 16174686381) (lf 1144016570873266234) (lf 16174686381) (lf 16174686381)) (node (lf 100948774286038799349235726) (lf 88519813693448) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722466349) (lf 76972793577484) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 114910844559501) (lf 3473789) (lf 111057654333478) (lf 114910844559501)) (node (lf 9150418326558640242840) (lf 6715317483540607893520) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16443449557) (lf 137447611514906) (lf 16443449557) (lf 16443449557)) (node (lf 139104664330421) (lf 882783596853903374) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50029859659787) (lf 900827138327379996) (lf 1126034055449444402) (lf 50029859659787)) (node (lf 516129) (lf 7895918118056491204636) (lf 516129) (lf 516129)) (node (lf 67626341195859) (lf 115459526295634) (lf 67626341195859) (lf 67626341195859)) (node (lf 114852675792889672658288700) (lf 82470351699990) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 57727112241161) (lf 918841537910636588) (lf 9003074072938827055186) (lf 57727112241161)) (node (lf 119310502125705) (lf 7896044219945569435678) (lf 119310502125705) (lf 119310502125705)) (node (lf 9371950412022486253726) (lf 945830694041731080) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3408153) (lf 137447141048346) (lf 3408153) (lf 3408153)))) (node (node (node (lf 42334217707533) (lf 3391829) (lf 909835981346619428) (lf 42334217707533)) (node (lf 64325524299813) (lf 963882483530252364) (lf 64325524299813) (lf 64325524299813)) (node (lf 1712209) (lf 88520082178060) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167116) (lf 8707754992490189996044) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14295670941) (lf 774708755769425936) (lf 137447141605414) (lf 14295670941)) (node (lf 137451705696443) (lf 6715398548333900709904) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804250415315) (lf 107762944606246) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204444672183) (lf 7453367389375915655182) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 990895282853224588) (lf 878296495940796446) (lf 107759522349124) (lf 990895282853224588)) (node (lf 1548449) (lf 7379535384781250838556) (lf 1548449) (lf 1548449)) (node (lf 999920078253867210) (lf 8707493781512778776584) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 115457138711704186634747998) (lf 1125982378402299926) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 3288703013) (lf 918829992434565166) (lf 3288703013) (lf 3288703013)) (node (lf 129206509478091) (lf 9150566932148176764958) (lf 129206509478091) (lf 129206509478091)) (node (lf 1826977) (lf 882780300735184904) (lf 1826977) (lf 1826977)) (node (lf 3359007) (lf 129749620244506) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 4630585349) (lf 3195187) (lf 111057654333466) (lf 4630585349)) (node (lf 3154436111) (lf 1080962877555081268) (lf 3154436111) (lf 3154436111)) (node (lf 114912724082829) (lf 8043699252721969889338) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676933) (lf 7305550241306580729868) (lf 15906676933) (lf 15906676933))) (node (node (lf 43433863667727) (lf 3285391) (lf 135247849914404) (lf 43433863667727)) (node (lf 135802505322647) (lf 1135023667417153620) (lf 135802505322647) (lf 135802505322647)) (node (lf 16174948497) (lf 78072707817486) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279994892218925104) (lf 675618012786769934) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 118208171548823) (lf 774708756306296856) (lf 909835981346619442) (lf 118208171548823)) (node (lf 16980091061) (lf 6715371531134182948888) (lf 16980091061) (lf 16980091061)) (node (lf 9076798001593970114710) (lf 111061479538738) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812229816) (lf 9076743918260092289038) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270361) (lf 1134996726899245086) (lf 108859033976902) (lf 270361)) (node (lf 954875284611965122) (lf 6715371534432717832222) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14832804045) (lf 7231799291609604079624) (lf 14832804045) (lf 14832804045)) (node (lf 2105593) (lf 9076707893861119770646) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13745036271621) (lf 3506497) (lf 1099008059235991578) (lf 13745036271621)) (node (lf 3288703017) (lf 1144014371850010678) (lf 3288703017) (lf 3288703017)) (node (lf 8707800064226900869260) (lf 725157614459142152) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121032745) (lf 1125976880844062732) (lf 8121032745) (lf 8121032745))) (node (node (lf 82209907356971112272592904) (lf 3506553) (lf 137447141163046) (lf 82209907356971112272592904)) (node (lf 8120639529) (lf 1135043456478969976) (lf 8120639529) (lf 8120639529)) (node (lf 64327135158341) (lf 8657453082) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329169461) (lf 1107963581577773070) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14563877015) (lf 1134996726496591896) (lf 1098993765584617522) (lf 14563877015)) (node (lf 12819325111) (lf 8043618169236979400728) (lf 12819325111) (lf 12819325111)) (node (lf 14564368585) (lf 1126007669787672644) (lf 14564368585) (lf 14564368585)) (node (lf 9372081034555501134042) (lf 909809593067192342) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 3691323431) (lf 981891932425502760) (lf 1062960570116702282) (lf 3691323431)) (node (lf 57729259987013) (lf 6863008537417445982238) (lf 57729259987013) (lf 57729259987013)) (node (lf 6375989279) (lf 882780298319003656) (lf 6375989279) (lf 6375989279)) (node (lf 3244303) (lf 9076897045045469675542) (lf 3244303) (lf 3244303)))) (node (node (node (lf 5033271307) (lf 3342667) (lf 111055640870948) (lf 5033271307)) (node (lf 8855234388183685070992) (lf 954873083104755784) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 114912858300559) (lf 725162012774154252) (lf 114912858300559) (lf 114912858300559)) (node (lf 1639378441399271468) (lf 1125976880844161036) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 7674638256168252850316) (lf 3383707) (lf 1107996566926999590) (lf 7674638256168252850316)) (node (lf 67624059232283) (lf 6198817656675055681552) (lf 67624059232283) (lf 67624059232283)) (node (lf 9003002018649834406084) (lf 10804936740) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9150688575524852891828) (lf 78072305205262) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10404369013426366930954) (lf 954852741669879836) (lf 891820485741428804) (lf 10404369013426366930954)) (node (lf 499745) (lf 9297870667660967264284) (lf 499745) (lf 499745)) (node (lf 50033349713947) (lf 10805428328) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245789) (lf 1107967979624366102) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 101166882300040) (lf 963864889196724268) (lf 129749754937448) (lf 101166882300040)) (node (lf 7969930299079227113608) (lf 9297996769550045495326) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 778273) (lf 1098953083654029320) (lf 778273) (lf 778273)) (node (lf 3522841) (lf 115454224154650) (lf 3522841) (lf 3522841)))) (node (node (node (lf 81000834017453136196747268) (lf 3359063) (lf 1098987168514752548) (lf 81000834017453136196747268)) (node (lf 16443187381) (lf 1135019267223158860) (lf 16443187381) (lf 16443187381)) (node (lf 5436465169) (lf 78067540377614) (lf 5436465169) (lf 5436465169)) (node (lf 9298226494919463764140) (lf 9076707888363561631756) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 116560313417874) (lf 837759150552727568) (lf 1126029657402867750) (lf 116560313417874)) (node (lf 4094124085) (lf 6346382606463792283672) (lf 4094124085) (lf 4094124085)) (node (lf 135804250415255) (lf 111059332055078) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144050661371822294) (lf 9076680867865308987406) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 52228882915351) (lf 819744752982736926) (lf 1098986069003452484) (lf 52228882915351)) (node (lf 9445588753034933305504) (lf 8855274910680699322396) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1126021967331868874) (lf 639585915622244360) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 115457138711701987074490430) (lf 82470351814678) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 3020201997) (lf 981880387217866798) (lf 3020201997) (lf 3020201997)) (node (lf 1053962173263995074) (lf 8043618178033072422952) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1777873) (lf 891787500392595464) (lf 1777873) (lf 1777873)) (node (lf 3522847) (lf 137447141163034) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1006706695) (lf 3326259) (lf 1107996566926999578) (lf 1006706695)) (node (lf 61026049777679) (lf 837769597188259894) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629963) (lf 8855419042361449857082) (lf 130306960629963) (lf 130306960629963)) (node (lf 974953) (lf 9002650696090946486284) (lf 974953) (lf 974953))) (node (node (lf 96217938927759) (lf 3482023) (lf 134148204118052) (lf 96217938927759)) (node (lf 135252279746710) (lf 1117010366271782998) (lf 135252279746710) (lf 135252279746710)) (node (lf 1522266157846528083) (lf 82472029437974) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140753663295664) (lf 675618016410648590) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 819742003801809042) (lf 810737553325326360) (lf 108859033698354) (lf 819742003801809042)) (node (lf 9298010295745849426076) (lf 7527046284777389129752) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8120901719) (lf 135250735710258) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979483) (lf 1098956382189453326) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319065) (lf 783718705078321192) (lf 1098987168515080262) (lf 1319065)) (node (lf 1630279) (lf 6420241643651337650206) (lf 1630279) (lf 1630279)) (node (lf 14832738461) (lf 675614717875765256) (lf 14832738461) (lf 14832738461)) (node (lf 3227907) (lf 9076743922658138800150) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40134926082057) (lf 3227973) (lf 1126034055449444378) (lf 40134926082057)) (node (lf 7583703081) (lf 927843788759089210) (lf 7583703081) (lf 7583703081)) (node (lf 1695823) (lf 74769341095944) (lf 1695823) (lf 1695823)) (node (lf 62129453998121) (lf 891789696731217932) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 79724190736521) (lf 3244411) (lf 1098986069003108390) (lf 79724190736521)) (node (lf 12416639129) (lf 5756068777307456864272) (lf 12416639129) (lf 12416639129)) (node (lf 14564368595) (lf 111061479538714) (lf 14564368595) (lf 14564368595)) (node (lf 139104933028083) (lf 891790796242845710) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14563877001) (lf 756694358065217564) (lf 7382827058) (lf 14563877001)) (node (lf 12819292335) (lf 6346391615862070296604) (lf 12819292335) (lf 12819292335)) (node (lf 14564270233) (lf 108862456578118) (lf 14564270233) (lf 14564270233)) (node (lf 9298289549712696230074) (lf 82470754271254) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691307015) (lf 1144006675268616232) (lf 1107996566927294538) (lf 3691307015)) (node (lf 57729259970569) (lf 8043600158137004769310) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114587355) (lf 74774172958728) (lf 17114587355) (lf 17114587355)) (node (lf 3440913) (lf 108856349065242) (lf 3440913) (lf 3440913)))) (node (node (node (lf 221195) (lf 3359055) (lf 134148203626532) (lf 221195)) (node (lf 168229171806259) (lf 1080973872671359048) (lf 168229171806259) (lf 168229171806259)) (node (lf 122609439694991) (lf 88520081588236) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104127639725) (lf 1098955282677383180) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1728659) (lf 3506559) (lf 115456103563302) (lf 1728659)) (node (lf 3959840795) (lf 6862900443329807499280) (lf 3959840795) (lf 3959840795)) (node (lf 65426781003847) (lf 111061479538724) (lf 65426781003847) (lf 65426781003847)) (node (lf 8523817079) (lf 1107963581577871374) (lf 8523817079) (lf 8523817079))) (node (node (lf 51129237069837) (lf 981891931620196380) (lf 8707773037675025088580) (lf 51129237069837)) (node (lf 401441) (lf 7527046286976412385308) (lf 401441) (lf 401441)) (node (lf 104576584825608357357895706) (lf 1126029660020228204) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664527069) (lf 891795194289373206) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 101166882300040) (lf 1116987276527599660) (lf 134148204118120) (lf 101166882300040)) (node (lf 972891882211803272) (lf 8043699237328807100446) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1056857) (lf 891787497708077064) (lf 1056857) (lf 1056857)) (node (lf 3293467) (lf 134148203528218) (lf 3293467) (lf 3293467)))) (node (node (node (lf 112711552966797) (lf 3391835) (lf 111058056986660) (lf 112711552966797)) (node (lf 31339772796967) (lf 963883580894396494) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965257) (lf 88520215789582) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574799) (lf 945832894944395276) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 30238650343447) (lf 954852740864573456) (lf 1108019656671526950) (lf 30238650343447)) (node (lf 4094074925) (lf 8043483061248158040088) (lf 4094074925) (lf 4094074925)) (node (lf 135804116164807) (lf 17247830054) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 891790798927478798) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550798350) (lf 900827138461597726) (lf 7748542346939895201862) (lf 86441664369572614550798350)) (node (lf 1728707) (lf 8043681221830785957916) (lf 1728707) (lf 1728707)) (node (lf 8389369947) (lf 7231763262812585050120) (lf 8389369947) (lf 8389369947)) (node (lf 140204310257855) (lf 1107967979624480790) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 130304007577741) (lf 1144009973803499566) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132458688581) (lf 9298140892434703007788) (lf 51132458688581) (lf 51132458688581)) (node (lf 1925349) (lf 945830695518486536) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 1062957271447273498) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90119) (lf 3162411) (lf 945864778902454298) (lf 90119)) (node (lf 1062952877965025420) (lf 918841538447507508) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 44535388872717) (lf 8043618184630142189620) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925315) (lf 1107960283043528712) (lf 1925315) (lf 1925315))) (node (node (lf 918828892453732493) (lf 3440993) (lf 1062964968028782628) (lf 918828892453732493)) (node (lf 30239992635415) (lf 1144027565989544014) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948559) (lf 882794047180668942) (lf 16174948559) (lf 16174948559)) (node (lf 7449731119) (lf 1062926485256241164) (lf 7449731119) (lf 7449731119))) (node (node (lf 47832447049751) (lf 1134996725959720976) (lf 945863679390810162) (lf 47832447049751)) (node (lf 8389107741) (lf 6862900447727854010392) (lf 8389107741) (lf 8389107741)) (node (lf 135804653068439) (lf 134151224066086) (lf 135804653068439) (lf 135804653068439)) (node (lf 113643749955257345633878072) (lf 909805197436993550) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 999887088878010510) (lf 954870333990141982) (lf 9076707920249398837318) (lf 999887088878010510)) (node (lf 46734412128261) (lf 8043735265026314502172) (lf 46734412128261) (lf 46734412128261)) (node (lf 8389369933) (lf 639585921259388936) (lf 8389369933) (lf 8389369933)) (node (lf 1153061708849987774) (lf 9224254824853300346902) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 2617368583) (lf 3506487) (lf 1108000964973576218) (lf 2617368583)) (node (lf 104465417232526) (lf 954863187500105782) (lf 104465417232526) (lf 104465417232526)) (node (lf 130306155323533) (lf 9298077857433082495048) (lf 130306155323533) (lf 130306155323533)) (node (lf 909351) (lf 76968364294156) (lf 909351) (lf 909351))) (node (node (lf 113260302041231) (lf 3309941) (lf 111055640870950) (lf 113260302041231)) (node (lf 3825655849) (lf 1080983768276009050) (lf 3825655849) (lf 3825655849)) (node (lf 8043744303020015894674) (lf 1062938032812687382) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846348531) (lf 78067875921934) (lf 16846348531) (lf 16846348531))) (node (node (lf 1253401) (lf 918823944382414872) (lf 1062960569982206002) (lf 1253401)) (node (lf 8523341883) (lf 7896026202248525037592) (lf 8523341883) (lf 8523341883)) (node (lf 8120901705) (lf 891820487016497220) (lf 8120901705) (lf 8120901705)) (node (lf 1702429936633724986) (lf 1125977980356378638) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1315079681447624741) (lf 918826693899681832) (lf 8707809069770579001418) (lf 1315079681447624741)) (node (lf 118211393167559) (lf 6862972508620426952734) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376087631) (lf 891787497707880456) (lf 6376087631) (lf 6376087631)) (node (lf 3350935) (lf 1107967979624923158) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92369178460297) (lf 3457353) (lf 129749620146212) (lf 92369178460297)) (node (lf 16174686383) (lf 1080966176089964602) (lf 16174686383) (lf 16174686383)) (node (lf 61028197523471) (lf 891801246032773128) (lf 61028197523471) (lf 61028197523471)) (node (lf 1941613) (lf 1098955282677268492) (lf 1941613) (lf 1941613))) (node (node (lf 114910844559503) (lf 3391869) (lf 108859033698342) (lf 114910844559503)) (node (lf 12416524441) (lf 7526956208386795044880) (lf 12416524441) (lf 12416524441)) (node (lf 14295916741) (lf 134151224066074) (lf 14295916741) (lf 14295916741)) (node (lf 136905641074869) (lf 1107963581577854990) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50029725442059) (lf 837759151358033948) (lf 135247849963570) (lf 50029725442059)) (node (lf 17114325151) (lf 7526983236581629083676) (lf 17114325151) (lf 17114325151)) (node (lf 51133398278171) (lf 111058056986657) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727329366109) (lf 891795194289356822) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 22542605918217) (lf 900814494413422636) (lf 1098993765584797778) (lf 22542605918217)) (node (lf 119310502125765) (lf 7527109338470707314718) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114587343) (lf 882780298319020040) (lf 17114587343) (lf 17114587343)) (node (lf 3227927) (lf 7382269978) (lf 3227927) (lf 3227927)))) (node (node (node (lf 42332338626565) (lf 3277139) (lf 945863679390810148) (lf 42332338626565)) (node (lf 64325524299827) (lf 927853684363739212) (lf 64325524299827) (lf 64325524299827)) (node (lf 999913480378728590) (lf 909815644810723340) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104127590605) (lf 8707745985290935238668) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12147990681) (lf 734173610343907344) (lf 7382827046) (lf 12147990681)) (node (lf 12752224443) (lf 9297870661063897497616) (lf 12752224443) (lf 12752224443)) (node (lf 103367511432038939215151126) (lf 135247849357345) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204444672243) (lf 1062927584633176078) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12684861581) (lf 756694358199435294) (lf 9076743947946906239044) (lf 12684861581)) (node (lf 1564833) (lf 8043591149838238384156) (lf 1564833) (lf 1564833)) (node (lf 138003676356819) (lf 630578717172793352) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445872510601273245884) (lf 82470754369558) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 163831125213194) (lf 837765199141748782) (lf 9224480052113669275756) (lf 163831125213194)) (node (lf 1486237360156401674) (lf 8855401012569777553438) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1827037) (lf 7305793433487435923464) (lf 1827037) (lf 1827037)) (node (lf 3473693) (lf 111055640870938) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 13020446866) (lf 3326251) (lf 1098987168514752538) (lf 13020446866)) (node (lf 3288719375) (lf 963869287243235380) (lf 3288719375) (lf 3288719375)) (node (lf 100344827939109294114897932) (lf 9150548930943806783542) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1597603) (lf 639588115316588556) (lf 1597603) (lf 1597603))) (node (node (lf 43433863553039) (lf 3539297) (lf 129749620686884) (lf 43433863553039)) (node (lf 93696104730989123407855638) (lf 1080980469741125716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027432081) (lf 88520216346638) (lf 14027432081) (lf 14027432081)) (node (lf 62129856946225) (lf 675618011176157198) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 84023517546408279848181766) (lf 734173610880778264) (lf 1098986069003108402) (lf 84023517546408279848181766)) (node (lf 16980091067) (lf 8855148807692109463576) (lf 16980091067) (lf 16980091067)) (node (lf 9076798002144061571222) (lf 107762944606258) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641107641) (lf 8707809036785230168078) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1318945) (lf 981891931754414110) (lf 9076743949046417866822) (lf 1318945)) (node (lf 1459212463857246212) (lf 9150566931048665137180) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14832853197) (lf 675614713312362504) (lf 14832853197) (lf 14832853197)) (node (lf 1056881) (lf 9224263832052555104278) (lf 1056881) (lf 1056881)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 134148204068890) (lf 4765048839)) (node (lf 3288719401) (lf 1080963977066709046) (lf 3288719401) (lf 3288719401)) (node (lf 130306960629901) (lf 137449759055994) (lf 130306960629901) (lf 130306960629901)) (node (lf 8121098345) (lf 1062926485121351692) (lf 8121098345) (lf 8121098345))) (node (node (lf 1187857) (lf 3424633) (lf 7382384678) (lf 1187857)) (node (lf 3825639449) (lf 1117024659922944112) (lf 3825639449) (lf 3825639449)) (node (lf 1744981) (lf 2416189466) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 945833992576516110) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84628054252200188107210760) (lf 981874339165716504) (lf 1126010965704917042) (lf 84628054252200188107210760)) (node (lf 4228243487) (lf 7527109335172172431384) (lf 4228243487) (lf 4228243487)) (node (lf 14564384969) (lf 1062957275004371012) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140411) (lf 82466727739414) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 30239724216359) (lf 954870334661230632) (lf 1062960569982451786) (lf 30239724216359)) (node (lf 117661570228418) (lf 6862999530218191224862) (lf 117661570228418) (lf 117661570228418)) (node (lf 8523604055) (lf 1125974681820807176) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 1098960780236013590) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006739467) (lf 3244363) (lf 137447141064740) (lf 1006739467)) (node (lf 11879653521) (lf 918844286085726280) (lf 11879653521) (lf 11879653521)) (node (lf 100949364644900102929465358) (lf 88519813742600) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792233005) (lf 1062926485121449996) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114910844559497) (lf 3506557) (lf 1062960569982205990) (lf 114910844559497)) (node (lf 1531963) (lf 6862891436130552741904) (lf 1531963) (lf 1531963)) (node (lf 14832804037) (lf 2550431777) (lf 14832804037) (lf 14832804037)) (node (lf 9298276040563618513108) (lf 891790796242862094) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 50031738740763) (lf 918823944650850332) (lf 1126035154961088562) (lf 50031738740763)) (node (lf 1056831) (lf 8043492070646436053020) (lf 1056831) (lf 1056831)) (node (lf 52232909905947) (lf 115459526344786) (lf 52232909905947) (lf 52232909905947)) (node (lf 114852675792889672121417788) (lf 1062931982679572502) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 57727112224777) (lf 927836092177694764) (lf 1098993765584846930) (lf 57727112224777)) (node (lf 114912455598217) (lf 8043618172535514284062) (lf 114912455598217) (lf 114912455598217)) (node (lf 778333) (lf 74773770321928) (lf 778333) (lf 778333)) (node (lf 3424537) (lf 3355754522) (lf 3424537) (lf 3424537)))) (node (node (node (lf 24740957888517) (lf 3424597) (lf 108858631045156) (lf 24740957888517)) (node (lf 11363464596172608782372) (lf 981896879892283468) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5436465229) (lf 1098966829160628236) (lf 5436465229) (lf 5436465229)) (node (lf 9298240007368016167084) (lf 7748542315054057996300) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 98966516727954) (lf 783715955024183312) (lf 129749754937382) (lf 98966516727954)) (node (lf 16778756283) (lf 8043618164838932889616) (lf 16778756283) (lf 16778756283)) (node (lf 119311441748119) (lf 108856349081633) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775308983) (lf 882783599270068238) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1302559) (lf 783715955963707422) (lf 1107993268392362052) (lf 1302559)) (node (lf 1515697) (lf 7527109337371195686940) (lf 1515697) (lf 1515697)) (node (lf 1126021967399051474) (lf 9002641686692668473352) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 115457138711704186634747966) (lf 891795194289471510) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 3288702989) (lf 927837191689322542) (lf 3288702989) (lf 3288702989)) (node (lf 129207314800843) (lf 9298140884738121613342) (lf 129207314800843) (lf 129207314800843)) (node (lf 1810649) (lf 882780301137838088) (lf 1810649) (lf 1810649)) (node (lf 3408159) (lf 7382384666) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 2483134469) (lf 3227955) (lf 1062960569982205978) (lf 2483134469)) (node (lf 7449468967) (lf 1116991674574110772) (lf 7449468967) (lf 7449468967)) (node (lf 121509793849541) (lf 8043708259921224646714) (lf 121509793849541) (lf 121509793849541)) (node (lf 16443547845) (lf 639588119879991308) (lf 16443547845) (lf 16443547845))) (node (node (lf 81605370651179753903570950) (lf 3375473) (lf 129749754937380) (lf 81605370651179753903570950)) (node (lf 104465954168982) (lf 1144030864524427348) (lf 104465954168982) (lf 104465954168982)) (node (lf 8855378520966094717072) (lf 88520216395790) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057660081) (lf 7231799294908138962958) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118209782161559) (lf 878296495538143256) (lf 945864778902454322) (lf 118209782161559)) (node (lf 12684992669) (lf 7822176175558769311768) (lf 12684992669) (lf 12684992669)) (node (lf 1777753) (lf 10805379122) (lf 1777753) (lf 1777753)) (node (lf 1153058410315055288) (lf 9224317870850037137422) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 270353) (lf 1135014319085289502) (lf 1098987168515031110) (lf 270353)) (node (lf 1026932878649893058) (lf 6862945487022662680606) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16980353237) (lf 7305586267904576503816) (lf 16980353237) (lf 16980353237)) (node (lf 2105585) (lf 9224281846451064619030) (lf 2105585) (lf 2105585)))) (node (node (node (lf 22541666230281) (lf 3522881) (lf 1126029657402867738) (lf 22541666230281)) (node (lf 3288702993) (lf 900822190994817082) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898132620) (lf 88519813054472) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7047028777) (lf 76968364376076) (lf 7047028777) (lf 7047028777))) (node (node (lf 82209907429036952849072140) (lf 3539321) (lf 107759119400998) (lf 82209907429036952849072140)) (node (lf 8120639513) (lf 1144050655733727352) (lf 8120639513) (lf 8120639513)) (node (lf 12544308438262711230546) (lf 107762944606234) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1675407239156768820) (lf 1125977980355690510) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 119307280507017) (lf 1144003925751349272) (lf 1108000964973576242) (lf 119307280507017)) (node (lf 12819325103) (lf 8855401009271242670104) (lf 12819325103) (lf 12819325103)) (node (lf 16711885013) (lf 945864784204152902) (lf 16711885013) (lf 16711885013)) (node (lf 9372081034555501134010) (lf 945838390623027222) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 2751782919) (lf 1080956280485314600) (lf 9003074068540780544074) (lf 2751782919)) (node (lf 40136939708425) (lf 7379517371482252951582) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523603999) (lf 891787497707962376) (lf 8523603999) (lf 8523603999)) (node (lf 3293455) (lf 9224480004834669281302) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1812062219) (lf 3440973) (lf 6979731492) (lf 1812062219)) (node (lf 32439284441139) (lf 963880282359513160) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858267791) (lf 88520081489932) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091627) (lf 882782497342373900) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7674638256168252850312) (lf 3408255) (lf 1126010965704917030) (lf 7674638256168252850312)) (node (lf 4228341811) (lf 6346391609265000529936) (lf 4228341811) (lf 4228341811)) (node (lf 1761367) (lf 107756703219745) (lf 1761367) (lf 1761367)) (node (lf 9298262528114529304756) (lf 1062927584633077774) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10404369013426501148682) (lf 954870333855924252) (lf 9076689904751377694788) (lf 10404369013426501148682)) (node (lf 466993) (lf 9371657643955939688476) (lf 466993) (lf 466993)) (node (lf 67626072694811) (lf 17247879272) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245757) (lf 1125982378402283542) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12349472937) (lf 981879287706239020) (lf 1099008059235991656) (lf 12349472937)) (node (lf 936859236700815496) (lf 9371783745845017919518) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 761945) (lf 1107960283042988040) (lf 761945) (lf 761945)) (node (lf 3195163) (lf 6979633178) (lf 3195163) (lf 3195163)))) (node (node (node (lf 95118293082253) (lf 3408215) (lf 945866977925742628) (lf 95118293082253)) (node (lf 16443220149) (lf 1135019269370642508) (lf 16443220149) (lf 16443220149)) (node (lf 5436448841) (lf 88520215707662) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007367613317292) (lf 9224281840953506480140) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 116560313417880) (lf 900809545336029200) (lf 134148204118054) (lf 116560313417880)) (node (lf 4094124077) (lf 6420169582758764707864) (lf 4094124077) (lf 4094124077)) (node (lf 122609976631495) (lf 115459526115366) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050661371822262) (lf 7748524301755060109326) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 34636696870927) (lf 837759151492251678) (lf 1107993268392411204) (lf 34636696870927)) (node (lf 1614019) (lf 9150422815860589019164) (lf 1614019) (lf 1614019)) (node (lf 1810525) (lf 639585916293333000) (lf 1810525) (lf 1810525)) (node (lf 140204578889951) (lf 1062931982679687190) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 7315234853) (lf 1080959579020197934) (lf 7315234853) (lf 7315234853)) (node (lf 1053962173398212802) (lf 7527109346167288709164) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1777825) (lf 909801898499457032) (lf 1777825) (lf 1777825)) (node (lf 3178789) (lf 909834881834975258) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1543577607) (lf 3391797) (lf 1126010965704917018) (lf 1543577607)) (node (lf 91277957943850287122137102) (lf 900819991971561526) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121509793849485) (lf 9150566947541339553850) (lf 121509793849485) (lf 121509793849485)) (node (lf 860231) (lf 7305586270103599759372) (lf 860231) (lf 860231))) (node (node (lf 113810124972175) (lf 3506545) (lf 135247849963556) (lf 113810124972175)) (node (lf 1107989974287310998) (lf 1135024764781297750) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 185823237144659) (lf 882794047717539862) (lf 185823237144659) (lf 185823237144659)) (node (lf 1153054011597390000) (lf 675618016813301774) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 963857191877664914) (lf 819744752580083736) (lf 1107994367903711282) (lf 963857191877664914)) (node (lf 1564735) (lf 7600842268271616311320) (lf 1564735) (lf 1564735)) (node (lf 5973401625) (lf 137447141163041) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979451) (lf 1107963581578412046) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319057) (lf 810740302842593320) (lf 1107994367904038982) (lf 1319057)) (node (lf 47834058006599) (lf 6862963501421172195358) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980353181) (lf 675614718278418440) (lf 16980353181) (lf 16980353181)) (node (lf 3260675) (lf 9224317875248083648534) (lf 3260675) (lf 3260675)))) (node (node (node (lf 92919001391241) (lf 3260741) (lf 1126035154961088538) (lf 92919001391241)) (node (lf 7583703057) (lf 954865386523361338) (lf 7583703057) (lf 7583703057)) (node (lf 52232104534087) (lf 88519813152776) (lf 52232104534087) (lf 52232104534087)) (node (lf 66527500509225) (lf 909804095509135372) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 97316511015053) (lf 3277179) (lf 1107993268392067110) (lf 97316511015053)) (node (lf 16711622839) (lf 5829855753602429288464) (lf 16711622839) (lf 16711622839)) (node (lf 121510330785989) (lf 115459526115354) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664576213) (lf 909805195020763150) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7969822190145161576584) (lf 774708756574732316) (lf 134148204068914) (lf 7969822190145161576584)) (node (lf 12819292319) (lf 6420178592157042720796) (lf 12819292319) (lf 12819292319)) (node (lf 16711884953) (lf 1107994370789785670) (lf 16711884953) (lf 16711884953)) (node (lf 9372076526007534436538) (lf 1107967979624284182) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 10846928735012546469894) (lf 783720904101576748) (lf 9076897073632771997770) (lf 10846928735012546469894)) (node (lf 99135164195684672269221896) (lf 8855256897381701435422) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 14967070879) (lf 1098953083654012936) (lf 14967070879) (lf 14967070879)) (node (lf 3457297) (lf 111055640756250) (lf 3457297) (lf 3457297)))) (node (node (node (lf 5033385995) (lf 3457359) (lf 135247849472036) (lf 5033385995)) (node (lf 1482805) (lf 1117002669690388552) (lf 1482805) (lf 1482805)) (node (lf 122609439662223) (lf 88520081686540) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104396091621) (lf 1107962482066341900) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161207443) (lf 3539327) (lf 1098993765584617510) (lf 14161207443)) (node (lf 8254873651) (lf 7379409277394614468624) (lf 8254873651) (lf 8254873651)) (node (lf 47834326425623) (lf 115459526115364) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827109511255) (lf 1125977980355788814) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10478020867438799962124) (lf 1080953531236483100) (lf 9002920942854914785348) (lf 10478020867438799962124)) (node (lf 96718788214909369626001440) (lf 8043555121041219354652) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 121510733439179) (lf 135250735710318) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131228) (lf 909809593067290646) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 101166882300040) (lf 1135001675037114412) (lf 135247849963624) (lf 101166882300040)) (node (lf 1663051) (lf 7896134291938117009438) (lf 1663051) (lf 1663051)) (node (lf 729121) (lf 909801896485994504) (lf 729121) (lf 729121)) (node (lf 3326235) (lf 135247849373722) (lf 3326235) (lf 3326235)))) (node (node (node (lf 94568470151309) (lf 3539291) (lf 1098989367538040868) (lf 94568470151309)) (node (lf 31339772796951) (lf 981897979403911246) (lf 31339772796951) (lf 31339772796951)) (node (lf 5436416017) (lf 88520215805966) (lf 5436416017) (lf 5436416017)) (node (lf 69826572574767) (lf 1062926485121990668) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47830836387863) (lf 963859940119330832) (lf 1126034055449444390) (lf 47830836387863)) (node (lf 4094074909) (lf 6198817661073102192664) (lf 4094074909) (lf 4094074909)) (node (lf 118211661586583) (lf 129749620146209) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393833) (lf 9076689875064563744782) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86441664369572614550765582) (lf 918823944785068062) (lf 909835983359918150) (lf 86441664369572614550765582)) (node (lf 1613893) (lf 7822338307344378200092) (lf 1613893) (lf 1613893)) (node (lf 6241869853) (lf 7305550239107557474312) (lf 6241869853) (lf 6241869853)) (node (lf 1153061709118619870) (lf 7305793441184017317910) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 130304812884109) (lf 819754099167117364) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551710789) (lf 7600878309163263246382) (lf 59928551710789) (lf 59928551710789)) (node (lf 1990885) (lf 945830695921139720) (lf 1990885) (lf 1990885)) (node (lf 3211559) (lf 1098986069003108378) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 141837671120900) (lf 3244331) (lf 108858631045146) (lf 141837671120900)) (node (lf 129754989961356) (lf 927840490224205876) (lf 129754989961356) (lf 129754989961356)) (node (lf 59929625468997) (lf 8043618185729653817398) (lf 59929625468997) (lf 59929625468997)) (node (lf 1925283) (lf 1125974681821446152) (lf 1925283) (lf 1925283))) (node (node (lf 1171471) (lf 3473761) (lf 115456103563300) (lf 1171471)) (node (lf 65424633258023) (lf 963886879429279828) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027448465) (lf 891790796242821134) (lf 14027448465) (lf 14027448465)) (node (lf 69826438094895) (lf 9003074034455920082956) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47832446984199) (lf 1144003925214478352) (lf 107759119401010) (lf 47832446984199)) (node (lf 12685107381) (lf 7526983234382605828120) (lf 12685107381) (lf 12685107381)) (node (lf 135804116066455) (lf 135247849373729) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554777) (lf 9076707889463073259534) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 999903581619609750) (lf 963859941058854942) (lf 9224281872839343685702) (lf 999903581619609750)) (node (lf 1459212463857270853) (lf 9298113862040845713436) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241755165) (lf 9002650693891923230728) (lf 6241755165) (lf 6241755165)) (node (lf 1056895) (lf 891795196571336726) (lf 1056895) (lf 1056895)))) (node (node (node (lf 4764852231) (lf 3391803) (lf 1126015363751493658) (lf 4764852231)) (node (lf 12752117902) (lf 963870386754863158) (lf 12752117902) (lf 12752117902)) (node (lf 130306960629957) (lf 8043735291414593568844) (lf 130306960629957) (lf 130306960629957)) (node (lf 974919) (lf 76969169600524) (lf 974919) (lf 974919))) (node (node (lf 113261375783055) (lf 3252619) (lf 115454224252966) (lf 113261375783055)) (node (lf 3825655833) (lf 1117012565295038554) (lf 3825655833) (lf 3825655833)) (node (lf 8929188018558074372242) (lf 88520753266710) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 78068681228302) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330428900450345598984) (lf 927831143637172248) (lf 111058056986674) (lf 10330428900450345598984)) (node (lf 4228309039) (lf 8855256894083166552088) (lf 4228309039) (lf 4228309039)) (node (lf 5973286937) (lf 909834887673495620) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140467) (lf 9224470993237368012814) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1315075283132653572) (lf 918841537642201128) (lf 945866979804856394) (lf 1315075283132653572)) (node (lf 963883583378350274) (lf 7895990176750040891422) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 8523604059) (lf 909801896485797896) (lf 8523604059) (lf 8523604059)) (node (lf 3449251) (lf 1062931982814380054) (lf 3449251) (lf 3449251)))) (node (node (node (lf 109961364504713) (lf 3490121) (lf 7382286372) (lf 109961364504713)) (node (lf 11879686313) (lf 1116994973108994106) (lf 11879686313) (lf 11879686313)) (node (lf 61029271330831) (lf 909815644542287880) (lf 61029271330831) (lf 61029271330831)) (node (lf 68727060930637) (lf 1125976880844144652) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 97316510998665) (lf 3416479) (lf 1107994367903711270) (lf 97316510998665)) (node (lf 16711622825) (lf 7600743184681767469072) (lf 16711622825) (lf 16711622825)) (node (lf 16443416787) (lf 137447141023770) (lf 16443416787) (lf 16443416787)) (node (lf 139104664461525) (lf 1125977980355772430) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 50031738724379) (lf 878304192388087836) (lf 137447141654578) (lf 50031738724379)) (node (lf 9371806279240076607646) (lf 7600770212876601507868) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 51133398212635) (lf 1098989367538040865) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658419804) (lf 909809593067274262) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 57727112241189) (lf 900827139401121836) (lf 1108000964973756498) (lf 57727112241189)) (node (lf 110514274869385) (lf 7600896314765679738910) (lf 110514274869385) (lf 110514274869385)) (node (lf 14966972575) (lf 891787497707978760) (lf 14966972575) (lf 14966972575)) (node (lf 3277079) (lf 134148203511834) (lf 3277079) (lf 3277079)))) (node (node (node (lf 24740957921293) (lf 3293523) (lf 107759119400996) (lf 24740957921293)) (node (lf 64324987412517) (lf 954875282128011340) (lf 64324987412517) (lf 64324987412517)) (node (lf 999913480378695822) (lf 88520082128908) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104127590573) (lf 9002893890470824935436) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295474329) (lf 878288798419763216) (lf 134148204068902) (lf 14295474329)) (node (lf 137451705696443) (lf 6862963493724590800912) (lf 137451705696443) (lf 137451705696443)) (node (lf 103367511432038939215052822) (lf 137449758998564) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775538359) (lf 78072707956750) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14832345229) (lf 878294296917508126) (lf 9224317900536851087428) (lf 14832345229)) (node (lf 1548473) (lf 6863008536317934354460) (lf 1548473) (lf 1548473)) (node (lf 138003676356811) (lf 630578717978099720) (lf 138003676356811) (lf 138003676356811)) (node (lf 2089087) (lf 1098960780235423766) (lf 2089087) (lf 2089087))) (node (node (lf 163831125229578) (lf 900815593925050414) (lf 1126035154961088622) (lf 163831125229578)) (node (lf 1486237360290619402) (lf 9371909846634584522782) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1827033) (lf 7453367386077380771848) (lf 1827033) (lf 1827033)) (node (lf 3490077) (lf 115454224252954) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 872488965) (lf 3457327) (lf 1107994367903711258) (lf 872488965)) (node (lf 7449485359) (lf 981883685752750132) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082885) (lf 9371909859828724056118) (lf 114912724082885) (lf 114912724082885)) (node (lf 1089999767986520226) (lf 639588115450806284) (lf 1089999767986520226) (lf 1089999767986520226))) (node (node (lf 25840603750407) (lf 3178861) (lf 7382827044) (lf 25840603750407)) (node (lf 93696104730989123407757334) (lf 1117009266760155220) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16174948553) (lf 1062927584633036814) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279995991998988336) (lf 675618011847245838) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10256777044239291965446) (lf 878288798956634136) (lf 1107993268392067122) (lf 10256777044239291965446)) (node (lf 12685058221) (lf 9150296712871999160344) (lf 12685058221) (lf 12685058221)) (node (lf 9076770979996205891734) (lf 108856349179937) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153058410315284696) (lf 945833994456023054) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 270367) (lf 1080953531370700830) (lf 9224317901636362715206) (lf 270367)) (node (lf 117111747322053) (lf 9298140883638609985564) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353243) (lf 675614713446580232) (lf 16980353243) (lf 16980353243)) (node (lf 2105599) (lf 7748542320551616135190) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1122313) (lf 3440961) (lf 135247849914394) (lf 1122313)) (node (lf 3288719377) (lf 1116992774085738550) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132676) (lf 725156514947497992) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584161865) (lf 76973196132364) (lf 7584161865) (lf 7584161865))) (node (node (lf 9346855575561) (lf 3449251) (lf 134148203626534) (lf 9346855575561)) (node (lf 8120639541) (lf 1135039058432458864) (lf 8120639541) (lf 8120639541)) (node (lf 48933972369477) (lf 10804838426) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867061) (lf 78072305106958) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10330573028833030774792) (lf 1080953530968047640) (lf 115455700910130) (lf 10330573028833030774792)) (node (lf 8523341871) (lf 7822257240352062128152) (lf 8523341871) (lf 8523341871)) (node (lf 16711885015) (lf 107762944950340) (lf 16711885015) (lf 16711885015)) (node (lf 139105067032763) (lf 882787994900316182) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 3154452519) (lf 963862690173468712) (lf 111058057232458) (lf 3154452519)) (node (lf 1646665) (lf 7896017198347805163550) (lf 1646665) (lf 1646665)) (node (lf 6376054815) (lf 74769341120520) (lf 6376054815) (lf 6376054815)) (node (lf 3293453) (lf 1107967979624972310) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1812045835) (lf 3260747) (lf 107756703334436) (lf 1812045835)) (node (lf 16174686377) (lf 918844288233209928) (lf 16174686377) (lf 16174686377)) (node (lf 100949364644900102929432590) (lf 639588115115261964) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639378441600868396) (lf 76973196230668) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 6493974569610265067656) (lf 3539325) (lf 111058056986662) (lf 6493974569610265067656)) (node (lf 4094124059) (lf 7895909104260166680592) (lf 4094124059) (lf 4094124059)) (node (lf 16443482325) (lf 10804838436) (lf 16443482325) (lf 16443482325)) (node (lf 9298276040563618513076) (lf 909805195020779534) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 50031738707979) (lf 918841536836894748) (lf 891820485338775620) (lf 50031738707979)) (node (lf 499769) (lf 8855148809891132719132) (lf 499769) (lf 499769)) (node (lf 52232909840411) (lf 1108000964973576225) (lf 52232909840411) (lf 52232909840411)) (node (lf 114852675792886373586534460) (lf 82470754353174) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 89464347826477860678582280) (lf 954857689941966892) (lf 1108000964973805650) (lf 89464347826477860678582280)) (node (lf 119310502109321) (lf 8855274911780210950174) (lf 119310502109321) (lf 119310502109321)) (node (lf 778329) (lf 1062924286098194440) (lf 778329) (lf 778329)) (node (lf 3473689) (lf 108856349081626) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42333143932933) (lf 3473749) (lf 1062958370958917668) (lf 42333143932933)) (node (lf 11363716799950966136882) (lf 1080976071694614604) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436465225) (lf 1125988426924900364) (lf 5436465225) (lf 5436465225)) (node (lf 8855504637150434525356) (lf 8707773006888699510796) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 116558702772370) (lf 810737552788455440) (lf 1099008059235991590) (lf 116558702772370)) (node (lf 16778772667) (lf 7822320286348798918672) (lf 16778772667) (lf 16778772667)) (node (lf 135804250415303) (lf 108862456250406) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310421719) (lf 8707745986390446866446) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 17044242358287) (lf 810737553727979550) (lf 9003074065242245660740) (lf 17044242358287)) (node (lf 1515681) (lf 7822257242551085383708) (lf 1515681) (lf 1515681)) (node (lf 1126021967399051466) (lf 9224002615577585745928) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 115457138711704186634616894) (lf 909809593067388950) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7315267629) (lf 954858789453594670) (lf 7315267629) (lf 7315267629)) (node (lf 981897982156300482) (lf 9371927861033094037534) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1810641) (lf 891787499989942280) (lf 1810641) (lf 1810641)) (node (lf 3440927) (lf 134148203626522) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 4630618117) (lf 3277107) (lf 111058056986650) (lf 4630618117)) (node (lf 7449600047) (lf 1135006073083625524) (lf 7449600047) (lf 7449600047)) (node (lf 130305886871749) (lf 8043735281518988918842) (lf 130305886871749) (lf 130305886871749)) (node (lf 134156258156740) (lf 8707502790911056789516) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 81605370723237347941498886) (lf 3441009) (lf 1099008059235991588) (lf 81605370723237347941498886)) (node (lf 135252682408119) (lf 981902377450422358) (lf 135252682408119) (lf 135252682408119)) (node (lf 1728595) (lf 78073983516686) (lf 1728595) (lf 1728595)) (node (lf 140753663525072) (lf 7305586271203111387150) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 100615985488019) (lf 783715955561054232) (lf 108858631045170) (lf 100615985488019)) (node (lf 16980091053) (lf 7895963151853741735960) (lf 16980091053) (lf 16980091053)) (node (lf 5973401685) (lf 10805428274) (lf 5973401685) (lf 5973401685)) (node (lf 1153058410180837560) (lf 1062927584633618446) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1319071) (lf 1144003926154002462) (lf 1126008766681907270) (lf 1319071)) (node (lf 1026937276696404162) (lf 7895963155152276619294) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 14832803997) (lf 7453160220494521352200) (lf 14832803997) (lf 14832803997)) (node (lf 3162371) (lf 945838392099880982) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40133852274697) (lf 3547567) (lf 135247849963546) (lf 40133852274697)) (node (lf 7583703085) (lf 900827140340645946) (lf 7583703085) (lf 7583703085)) (node (lf 8707854107422429315212) (lf 74769206878216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528037642313) (lf 76969169682444) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 82209907429036952849072136) (lf 3187075) (lf 1062957271447273510) (lf 82209907429036952849072136)) (node (lf 12416639157) (lf 1144052854756982908) (lf 12416639157) (lf 12416639157)) (node (lf 12544308438262711230532) (lf 108862456250394) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1675405039931916340) (lf 78067876003854) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 119309428007063) (lf 734173611149213724) (lf 1126015363751493682) (lf 119309428007063)) (node (lf 12819325087) (lf 9371909843336049639448) (lf 12819325087) (lf 12819325087)) (node (lf 14564368537) (lf 108862456528966) (lf 14564368537) (lf 14564368537)) (node (lf 9372081034555501002938) (lf 82470351618070) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 3691372583) (lf 1116985077504344104) (lf 9076861044835752968266) (lf 3691372583)) (node (lf 57730333745223) (lf 7527091324072197799966) (lf 57730333745223) (lf 57730333745223)) (node (lf 14967070935) (lf 909801896485879816) (lf 14967070935) (lf 14967070935)) (node (lf 3375377) (lf 3355738138) (lf 3375377) (lf 3375377)))) (node (node (node (lf 122891) (lf 3457357) (lf 129749620244516) (lf 122891)) (node (lf 168228903354419) (lf 963880284506996808) (lf 168228903354419) (lf 168228903354419)) (node (lf 122609439695047) (lf 88520081571852) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507057873101) (lf 909804095509250060) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7674638256168252833928) (lf 3441023) (lf 115455700910118) (lf 7674638256168252833928)) (node (lf 4228341787) (lf 6420178585559972954128) (lf 4228341787) (lf 4228341787)) (node (lf 48934106587207) (lf 107762944606244) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298276040562678857908) (lf 78072707858446) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1286173) (lf 963859940924637212) (lf 7748542345840383574084) (lf 1286173)) (node (lf 466977) (lf 8043537106642709839900) (lf 466977) (lf 466977)) (node (lf 67626072629275) (lf 135250735710312) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067180253) (lf 82466727837718) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 11812544648) (lf 981891932693938220) (lf 1108015258624950376) (lf 11812544648)) (node (lf 972888033719779464) (lf 7896107270340352737310) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 761937) (lf 1125974681820905480) (lf 761937) (lf 761937)) (node (lf 3244315) (lf 129749620146202) (lf 3244315) (lf 3244315)))) (node (node (node (lf 112710479126669) (lf 3424599) (lf 111057654333476) (lf 112710479126669)) (node (lf 134153036562613) (lf 1144026466477916236) (lf 134153036562613) (lf 134153036562613)) (node (lf 7583965261) (lf 78073982828558) (lf 7583965261) (lf 7583965261)) (node (lf 8523751535) (lf 945832894541742092) (lf 8523751535) (lf 8523751535))) (node (node (lf 1237015) (lf 918823943845543952) (lf 135247849963558) (lf 1237015)) (node (lf 4094124061) (lf 6862891440528599253016) (lf 4094124061) (lf 4094124061)) (node (lf 135804653068499) (lf 6979633185) (lf 135804653068499) (lf 135804653068499)) (node (lf 1117028513516011702) (lf 891790798524825614) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 52231030431771) (lf 878304192522305566) (lf 9224471022924181962820) (lf 52231030431771)) (node (lf 1630403) (lf 9297996768450533867548) (lf 1630403) (lf 1630403)) (node (lf 6241869909) (lf 639585916427550728) (lf 6241869909) (lf 6241869909)) (node (lf 140204578889919) (lf 82470754467862) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 7315234829) (lf 1116988376039227438) (lf 7315234829) (lf 7315234829)) (node (lf 1679437) (lf 8043618180232095678508) (lf 1679437) (lf 1679437)) (node (lf 1712289) (lf 8707773004689676255240) (lf 1712289) (lf 1712289)) (node (lf 3227941) (lf 945863679390810138) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 2617319431) (lf 3424565) (lf 115455700910106) (lf 2617319431)) (node (lf 104465417232526) (lf 918834390481076278) (lf 104465417232526) (lf 104465417232526)) (node (lf 130305886871693) (lf 9298140900131284402234) (lf 130305886871693) (lf 130305886871693)) (node (lf 860199) (lf 8707538819708075819020) (lf 860199) (lf 860199))) (node (node (lf 113811198713999) (lf 3539313) (lf 1126034055449444388) (lf 113811198713999)) (node (lf 135252682399894) (lf 1135024766928781398) (lf 135252682399894) (lf 135252682399894)) (node (lf 185823505580115) (lf 882787998994300950) (lf 185823505580115) (lf 185823505580115)) (node (lf 16577896691) (lf 9076473702282449567758) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870386017198226) (lf 837759151089598488) (lf 1126008766681628722) (lf 963870386017198226)) (node (lf 4228341815) (lf 7895990173451506008088) (lf 4228341815) (lf 4228341815)) (node (lf 5973385289) (lf 137449758998578) (lf 5973385289) (lf 5973385289)) (node (lf 68727731871803) (lf 1062927584767868942) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 29140078370853) (lf 819747502097350696) (lf 1126008766681956422) (lf 29140078370853)) (node (lf 43435608825863) (lf 7527046288075924013086) (lf 43435608825863) (lf 43435608825863)) (node (lf 9298154428528259072156) (lf 9002686722688942260232) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3293443) (lf 1062931982680129558) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110511187435657) (lf 3293509) (lf 3355754532) (lf 110511187435657)) (node (lf 11879702701) (lf 963872585778118714) (lf 11879702701) (lf 11879702701)) (node (lf 61028197556295) (lf 74775448043528) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846266603) (lf 945832893064970252) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697059469) (lf 3309947) (lf 945864778902454310) (lf 114908697059469)) (node (lf 12416622761) (lf 6346364587667236257808) (lf 12416622761) (lf 12416622761)) (node (lf 134705007206611) (lf 141301337702426) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028069) (lf 78072305188878) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 32437673631771) (lf 783715955829489692) (lf 135247849914418) (lf 32437673631771)) (node (lf 17114325175) (lf 6641539521041959993372) (lf 17114325175) (lf 17114325175)) (node (lf 9150562459341049888920) (lf 945866983227408458) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2072701) (lf 1125982378402201622) (lf 2072701) (lf 2072701))) (node (node (lf 1384489) (lf 810742501865848876) (lf 9224480033421971603530) (lf 1384489)) (node (lf 99135754527527676485877768) (lf 9150404802561591132190) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 14967038159) (lf 1107960283042971656) (lf 14967038159) (lf 14967038159)) (node (lf 3490065) (lf 115454224138266) (lf 3490065) (lf 3490065)))) (node (node (node (lf 614411) (lf 3162451) (lf 137447141163044) (lf 614411)) (node (lf 31339638579237) (lf 1135017068199903304) (lf 31339638579237) (lf 31339638579237)) (node (lf 999913480378728646) (lf 882782497342234636) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 139104396091597) (lf 1125976880844259340) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10537345171) (lf 734170311808974864) (lf 1108000964973576230) (lf 10537345171)) (node (lf 67623924949019) (lf 7526983229984559317008) (lf 67623924949019) (lf 67623924949019)) (node (lf 65426781003799) (lf 10805379108) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511223) (lf 891790796242960398) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10478164998020239958042) (lf 1116982328255512604) (lf 9076707919149887209540) (lf 10478164998020239958042)) (node (lf 1564861) (lf 9297933718055750565916) (lf 1564861) (lf 1564861)) (node (lf 138003542139091) (lf 137449758998638) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345131196) (lf 945838390623125526) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3959808045) (lf 1144008874291871788) (lf 137447141654632) (lf 3959808045)) (node (lf 50033081294923) (lf 8043708244528061857822) (lf 50033081294923) (lf 50033081294923)) (node (lf 1056849) (lf 74773770420232) (lf 1056849) (lf 1056849)) (node (lf 3375389) (lf 137447141064730) (lf 3375389) (lf 3375389)))) (node (node (node (lf 112160656195725) (lf 3318163) (lf 1107996566926999588) (lf 112160656195725)) (node (lf 31339772698647) (lf 1080977171206242382) (lf 31339772698647) (lf 31339772698647)) (node (lf 7583965201) (lf 78073982926862) (lf 7583965201) (lf 7583965201)) (node (lf 62129856700463) (lf 76973196771340) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47832447000599) (lf 981874338628845584) (lf 1126035154961088550) (lf 47832447000599)) (node (lf 8389107765) (lf 6346391613663047041048) (lf 8389107765) (lf 8389107765)) (node (lf 135804116164759) (lf 7382286369) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445950943320) (lf 7748542316153569624078) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 105014031999119) (lf 918841536971112478) (lf 8707773038774536716358) (lf 105014031999119)) (node (lf 46734412161093) (lf 8043699236229295472668) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820749) (lf 7748272096877392019464) (lf 6241820749) (lf 6241820749)) (node (lf 1153061709118619838) (lf 7453367393773962166294) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 103365905588364) (lf 837768497676632116) (lf 103365905588364) (lf 103365905588364)) (node (lf 42336231399437) (lf 7896026214343152943150) (lf 42336231399437) (lf 42336231399437)) (node (lf 1876163) (lf 1062924286098735112) (lf 1876163) (lf 1876163)) (node (lf 3424553) (lf 1107993268392067098) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 1335443) (lf 3260715) (lf 1062958370958917658) (lf 1335443)) (node (lf 1433647) (lf 954862087988478004) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 7896107283534492270646) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990851) (lf 1098953083654619144) (lf 1990851) (lf 1990851))) (node (node (lf 25840603766799) (lf 3490145) (lf 1098993765584617508) (lf 25840603766799)) (node (lf 65424633258007) (lf 963886881576763476) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027432137) (lf 909815644944941070) (lf 14027432137) (lf 14027432137)) (node (lf 1974385) (lf 9224434963340837355532) (lf 1974385) (lf 1974385))) (node (node (lf 10256632915856673923078) (lf 734172511369134104) (lf 1062957271447273522) (lf 10256632915856673923078)) (node (lf 12685107373) (lf 7600770210677578252312) (lf 12685107373) (lf 12685107373)) (node (lf 9076798002144061571270) (lf 135250735710246) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554745) (lf 9224281842053018107918) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 999903581619609742) (lf 963877533244899358) (lf 945864780378947654) (lf 999903581619609742)) (node (lf 1459208065542299652) (lf 8043744272225569259548) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8389369885) (lf 9076437670186895654920) (lf 8389369885) (lf 8389369885)) (node (lf 1056893) (lf 891795196973989910) (lf 1056893) (lf 1056893)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 129749620686874) (lf 2617434119)) (node (lf 1450033) (lf 981884785264377910) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 9298113888429124780108) (lf 121509793800333) (lf 121509793800333)) (node (lf 974887) (lf 882782497342177292) (lf 974887) (lf 974887))) (node (node (lf 927837191354318991) (lf 3375481) (lf 6979731494) (lf 927837191354318991)) (node (lf 8120639543) (lf 1135026963804553306) (lf 8120639543) (lf 8120639543)) (node (lf 8929206032956583854226) (lf 1107967979624341526) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315731) (lf 891790796242763790) (lf 16846315731) (lf 16846315731))) (node (node (lf 10330573015638421454856) (lf 954852741401444376) (lf 1098989367538040882) (lf 10330573015638421454856)) (node (lf 4228309023) (lf 9150404799263056248856) (lf 4228309023) (lf 4228309023)) (node (lf 8120901657) (lf 107762944901188) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140459) (lf 9224480000436622770190) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1315079681179164676) (lf 927833893154439208) (lf 9002956974950468698186) (lf 1315079681179164676)) (node (lf 113263121064130) (lf 8043564129339985739806) (lf 113263121064130) (lf 113263121064130)) (node (lf 6376087583) (lf 74773770223624) (lf 6376087583) (lf 6376087583)) (node (lf 3482023) (lf 9076861016248450646038) (lf 3482023) (lf 3482023)))) (node (node (node (lf 109962438246537) (lf 3539273) (lf 134148203528228) (lf 109962438246537)) (node (lf 11879686289) (lf 1135009371618508858) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929465414) (lf 74773770280968) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930605) (lf 882782497342275596) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114908697043081) (lf 3441021) (lf 945866977925742630) (lf 114908697043081)) (node (lf 16711622809) (lf 5829873768000938803216) (lf 16711622809) (lf 16711622809)) (node (lf 14564368581) (lf 137449758998554) (lf 14564368581) (lf 14564368581)) (node (lf 139104664461493) (lf 78068681326606) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 32437673615371) (lf 900809546141335580) (lf 1108019656671526962) (lf 32437673615371)) (node (lf 516153) (lf 7822131141761518780444) (lf 516153) (lf 516153)) (node (lf 52232909905995) (lf 1098989370558283850) (lf 52232909905995) (lf 52232909905995)) (node (lf 114852675792889672658419772) (lf 945838390623109142) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 57727649128487) (lf 918828892922937388) (lf 1062964968163213394) (lf 57727649128487)) (node (lf 114912455614601) (lf 7822257243650597011486) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114587295) (lf 909801896485896200) (lf 17114587295) (lf 17114587295)) (node (lf 3375385) (lf 135247849357338) (lf 3375385) (lf 3375385)))) (node (node (node (lf 42333143965709) (lf 3342675) (lf 1062957271447273508) (lf 42333143965709)) (node (lf 64325255864357) (lf 963882481382768716) (lf 64325255864357) (lf 64325255864357)) (node (lf 999912930287337614) (lf 1062926486531309580) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104127393965) (lf 891789699013197836) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14295670937) (lf 756694357259911184) (lf 135247849914406) (lf 14295670937)) (node (lf 137451705696443) (lf 7527046280379342618640) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441748167) (lf 10804936742) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672215) (lf 1107963581577969678) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14832607389) (lf 774708756708950046) (lf 1062957271447568452) (lf 14832607389)) (node (lf 1548465) (lf 8043600157037493141532) (lf 1548465) (lf 1548465)) (node (lf 138003407855819) (lf 630578721601978376) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827243729007) (lf 1107967979624382486) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1417261) (lf 900827139535339566) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 8855419026968287068190) (lf 120410416455883) (lf 120410416455883)) (node (lf 1827025) (lf 7748515291257270468616) (lf 1827025) (lf 1827025)) (node (lf 3522845) (lf 6979731482) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 2483101701) (lf 3162419) (lf 1126008766681628698) (lf 2483101701)) (node (lf 4228243495) (lf 981891933230809140) (lf 4228243495) (lf 4228243495)) (node (lf 130306155323595) (lf 8043681238323460374586) (lf 130306155323595) (lf 130306155323595)) (node (lf 16443613413) (lf 639588116256112652) (lf 16443613413) (lf 16443613413))) (node (node (lf 43432789794823) (lf 3244397) (lf 134148204068900) (lf 43432789794823)) (node (lf 135802102669463) (lf 1135023665269669972) (lf 135802102669463) (lf 135802102669463)) (node (lf 14027399313) (lf 1062938032275816462) (lf 14027399313) (lf 14027399313)) (node (lf 111225898279995991730552880) (lf 675618011981463566) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 100615985504407) (lf 756694357796782104) (lf 1126007667169984562) (lf 100615985504407)) (node (lf 12685058205) (lf 9297870665461944008728) (lf 12685058205) (lf 12685058205)) (node (lf 9076798002144061472918) (lf 108862456250418) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315284664) (lf 9002956941965119864846) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 270365) (lf 1116982328389730334) (lf 1062958370959196230) (lf 270365)) (node (lf 8412670172896167502018) (lf 9371927859933582409756) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832853149) (lf 675614714251886600) (lf 14832853149) (lf 14832853149)) (node (lf 2105597) (lf 9002920917566147346454) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13745036271623) (lf 3473729) (lf 129749754937370) (lf 13745036271623)) (node (lf 7583703087) (lf 1135007172595253302) (lf 7583703087) (lf 7583703087)) (node (lf 8117504253868195217548) (lf 630578723279699976) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584161833) (lf 1107962482066145292) (lf 7584161833) (lf 7584161833))) (node (node (lf 82208726765350394861289480) (lf 3473785) (lf 135247849472038) (lf 82208726765350394861289480)) (node (lf 3825541145) (lf 1144046257687216240) (lf 3825541145) (lf 3825541145)) (node (lf 51132995625029) (lf 10804936730) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528305913909) (lf 78072707760142) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10268893321) (lf 1116982327987077144) (lf 115456103563314) (lf 10268893321)) (node (lf 8523341855) (lf 7896044216647034552344) (lf 8523341855) (lf 8523341855)) (node (lf 14564384921) (lf 1098986072023400516) (lf 14564384921) (lf 14564384921)) (node (lf 140204578660539) (lf 891795194289274902) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 30239321546759) (lf 981877088682983464) (lf 1107996566927245386) (lf 30239321546759)) (node (lf 48933166964805) (lf 8043591150937750011934) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523604047) (lf 74770146426888) (lf 8523604047) (lf 8523604047)) (node (lf 3211535) (lf 1125982378402889750) (lf 3211535) (lf 3211535)))) (node (node (node (lf 106507) (lf 3293515) (lf 108856349179940) (lf 106507)) (node (lf 16174686353) (lf 927851485340483656) (lf 16174686353) (lf 16174686353)) (node (lf 114912858300615) (lf 725157614727577612) (lf 114912858300615) (lf 114912858300615)) (node (lf 1639371844329504812) (lf 1107962482066243596) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 7674566190327676371080) (lf 3359103) (lf 1098989367538040870) (lf 7674566190327676371080)) (node (lf 8254890043) (lf 8043483056850111528976) (lf 8254890043) (lf 8254890043)) (node (lf 16443416773) (lf 3355738145) (lf 16443416773) (lf 16443416773)) (node (lf 9298276040563618382004) (lf 945833992576614414) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10404224882845128286218) (lf 927831143905607708) (lf 8707755023276515573828) (lf 10404224882845128286218)) (node (lf 499761) (lf 9150296715071022415900) (lf 499761) (lf 499761)) (node (lf 67626072694859) (lf 1108000967859552338) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245805) (lf 1098960780235407382) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 89464347826477860678565896) (lf 954870334929666092) (lf 9224480037820018114642) (lf 89464347826477860678565896)) (node (lf 972891882211819716) (lf 9150422816960100646942) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 778321) (lf 74774172975112) (lf 778321) (lf 778321)) (node (lf 3490073) (lf 111055640772634) (lf 3490073) (lf 3490073)))) (node (node (node (lf 42334217805837) (lf 3539285) (lf 108859033698340) (lf 42334217805837)) (node (lf 11363716799950966136868) (lf 1117004868713644108) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965263) (lf 675618011645919246) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368015970476) (lf 9002920912068589207564) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 116560313385106) (lf 819744752043212816) (lf 1108015258624950310) (lf 116560313385106)) (node (lf 1548349) (lf 5829873772398985314328) (lf 1548349) (lf 1548349)) (node (lf 119311441649815) (lf 111061479538726) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310192311) (lf 882783599672721422) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 34636696870935) (lf 878300893987373086) (lf 9224434994127162933316) (lf 34636696870935)) (node (lf 1450145) (lf 8043618171436002656284) (lf 1450145) (lf 1450145)) (node (lf 1126020867820241098) (lf 5534662808028219293704) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 115457138711704186097745982) (lf 945838390623223830) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 4094009381) (lf 963865988708352046) (lf 4094009381) (lf 4094009381)) (node (lf 1053955576194228418) (lf 7896026211044618059816) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1810593) (lf 8707754990291166740488) (lf 1810593) (lf 1810593)) (node (lf 3490079) (lf 135247849472026) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 4630814725) (lf 3309875) (lf 1098989367538040858) (lf 4630814725)) (node (lf 7449468943) (lf 1144013272338382900) (lf 7449468943) (lf 7449468943)) (node (lf 112713566560397) (lf 8043744288718243676218) (lf 112713566560397) (lf 112713566560397)) (node (lf 909417) (lf 639588120282644492) (lf 909417) (lf 909417))) (node (node (lf 81605370723245044522893318) (lf 3457393) (lf 1126029657402867748) (lf 81605370723245044522893318)) (node (lf 1107989974287310998) (lf 1080981569252753494) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 50033618231379) (lf 82465788272662) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663525040) (lf 7453160223793056235534) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 118209782210711) (lf 878297595049787416) (lf 1062958370958917682) (lf 118209782210711)) (node (lf 16980091037) (lf 6862963498122637312024) (lf 16980091037) (lf 16980091037)) (node (lf 5973401673) (lf 135247849472033) (lf 5973401673) (lf 5973401673)) (node (lf 2056315) (lf 78072708399118) (lf 2056315) (lf 2056315))) (node (node (lf 1319069) (lf 774711505823563816) (lf 1062958371093446726) (lf 1319069)) (node (lf 1026937276964839618) (lf 8043537107742221467678) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16980353229) (lf 7748308125674411048968) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 945838392502534166) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40134926016521) (lf 3178821) (lf 137447141654554) (lf 40134926016521)) (node (lf 3288670225) (lf 918836589504331834) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898083468) (lf 88519813136392) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66528037642281) (lf 882782497342259212) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 82209907429036952849055752) (lf 3219847) (lf 107759522054182) (lf 82209907429036952849055752)) (node (lf 12416639145) (lf 1144052856904466556) (lf 12416639145) (lf 12416639145)) (node (lf 119311307530437) (lf 108860308766746) (lf 119311307530437) (lf 119311307530437)) (node (lf 1675407238955171892) (lf 78068681310222) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 12416393353) (lf 878288799225069596) (lf 129749620686898) (lf 12416393353)) (node (lf 17114325179) (lf 6198817663272125448220) (lf 17114325179) (lf 17114325179)) (node (lf 16711885001) (lf 1062958374515998790) (lf 16711885001) (lf 16711885001)) (node (lf 9372081034554964132026) (lf 1062931982679490582) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 3154436103) (lf 1134999476013858856) (lf 1098989367538335818) (lf 3154436103)) (node (lf 57729259986953) (lf 7600878300367170224158) (lf 57729259986953) (lf 57729259986953)) (node (lf 14967070927) (lf 74773770305544) (lf 14967070927) (lf 14967070927)) (node (lf 3408145) (lf 107756703219738) (lf 3408145) (lf 3408145)))) (node (node (node (lf 5033287691) (lf 3539277) (lf 7382384676) (lf 5033287691)) (node (lf 168229171789875) (lf 981894680869027912) (lf 168229171789875) (lf 168229171789875)) (node (lf 113813078204559) (lf 141296639705100) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057873069) (lf 1062926485121548300) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1237139) (lf 3473791) (lf 1062964968028782630) (lf 1237139)) (node (lf 8254906427) (lf 6641539514444890226704) (lf 8254906427) (lf 8254906427)) (node (lf 48934106488855) (lf 108862456250404) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 1098956382188912654) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025421) (lf 981874339434151964) (lf 909834883848290372) (lf 33537051025421)) (node (lf 1056825) (lf 6862963500321660567580) (lf 1056825) (lf 1056825)) (node (lf 104576584825608357357961242) (lf 137449758998632) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180221) (lf 882787994900414486) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12349415560) (lf 1080958479508570156) (lf 1126029657402867816) (lf 12349415560)) (node (lf 972891882211819656) (lf 8043681222930297585694) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 761889) (lf 882780298319118344) (lf 761889) (lf 761889)) (node (lf 3277083) (lf 7382286362) (lf 3277083) (lf 3277083)))) (node (node (node (lf 112711552868493) (lf 3359067) (lf 1062960569982205988) (lf 112711552868493)) (node (lf 1499191) (lf 954876381639639118) (lf 1499191) (lf 1499191)) (node (lf 5436448785) (lf 78067741761550) (lf 5436448785) (lf 5436448785)) (node (lf 7584210991) (lf 8707809035685718540300) (lf 7584210991) (lf 7584210991))) (node (node (lf 17044108140551) (lf 927831143100301328) (lf 137447141654566) (lf 17044108140551)) (node (lf 8389107771) (lf 7526974227183351070744) (lf 8389107771) (lf 8389107771)) (node (lf 122609976631447) (lf 10805379110) (lf 122609976631447) (lf 122609976631447)) (node (lf 1144050111280234678) (lf 8707754993589701623822) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 86441664369572614550798358) (lf 900809546275553310) (lf 9224480030123436720196) (lf 86441664369572614550798358)) (node (lf 1663171) (lf 9371783744745506291740) (lf 1663171) (lf 1663171)) (node (lf 6241869901) (lf 639585917232857096) (lf 6241869901) (lf 6241869901)) (node (lf 140204578693311) (lf 1098960780235522070) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 59926403915789) (lf 1135002774548742190) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921925) (lf 7527172396562072010796) (lf 44535388921925) (lf 44535388921925)) (node (lf 9445732885817342951584) (lf 9002920909869565952008) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3260709) (lf 107759119400986) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 4764803079) (lf 3359031) (lf 115456103563290) (lf 4764803079)) (node (lf 12752126127) (lf 927841589735833654) (lf 12752126127) (lf 12752126127)) (node (lf 130306155323589) (lf 9371927876426256826426) (lf 130306155323589) (lf 130306155323589)) (node (lf 974959) (lf 9076473701182937939980) (lf 974959) (lf 974959))) (node (node (lf 113811198828687) (lf 3178869) (lf 107756703334438) (lf 113811198828687)) (node (lf 1515577) (lf 1144031964036055126) (lf 1515577) (lf 1515577)) (node (lf 185823505596499) (lf 88520753217558) (lf 185823505596499) (lf 185823505596499)) (node (lf 16846332147) (lf 9224047654872394416142) (lf 16846332147) (lf 16846332147))) (node (node (lf 963870386419859607) (lf 878304192119652376) (lf 945866977925742642) (lf 963870386419859607)) (node (lf 4228341807) (lf 6715425574329711493144) (lf 4228341807) (lf 4228341807)) (node (lf 8120901717) (lf 891820483057057825) (lf 8120901717) (lf 8120901717)) (node (lf 69827243499579) (lf 1098956382189502478) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 29139809902597) (lf 837761900606865448) (lf 9224480031222948347974) (lf 29139809902597)) (node (lf 5839069255) (lf 8043555122140730982430) (lf 5839069255) (lf 5839069255)) (node (lf 1826911) (lf 9076473698983914684424) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 82470754910230) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261177481) (lf 3342661) (lf 107756703236132) (lf 110512261177481)) (node (lf 11879702697) (lf 981886984287633466) (lf 11879702697) (lf 11879702697)) (node (lf 43435743043599) (lf 88519813251080) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726091) (lf 1062926485121433612) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316511015049) (lf 3342715) (lf 108858631045158) (lf 97316511015049)) (node (lf 12416622745) (lf 6420151563962208682000) (lf 12416622745) (lf 12416622745)) (node (lf 14832804051) (lf 10805379098) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028053) (lf 1062927584633061390) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 50029859676187) (lf 810737553593761820) (lf 1126029657402867762) (lf 50029859676187)) (node (lf 12819226783) (lf 6862900449926877265948) (lf 12819226783) (lf 12819226783)) (node (lf 1794139) (lf 111061479784522) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 82465922514966) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 26940786663461) (lf 819749701120606252) (lf 1062964968028962898) (lf 26940786663461)) (node (lf 99135754527527676485861384) (lf 9371765731446508404766) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17114587351) (lf 1125974681820889096) (lf 17114587351) (lf 17114587351)) (node (lf 3522833) (lf 6979616794) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1155085) (lf 3195219) (lf 891820483057057828) (lf 1155085)) (node (lf 64325255864371) (lf 1135017070347386952) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191291231262545068174) (lf 882794047046451212) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091565) (lf 7453367388276404027404) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14295441555) (lf 878285499884830736) (lf 1126015363751493670) (lf 14295441555)) (node (lf 8254873627) (lf 7822131135164449013776) (lf 8254873627) (lf 8254873627)) (node (lf 65426780905495) (lf 129753177489444) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440148023) (lf 909805195020877838) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85837127663781805736280076) (lf 1134996726765027356) (lf 9224281871739832057924) (lf 85837127663781805736280076)) (node (lf 1564857) (lf 6862972507520915324956) (lf 1564857) (lf 1564857)) (node (lf 138003542139083) (lf 5239505895649074839560) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345000124) (lf 82470351716374) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1342104577880981514) (lf 810743601377476654) (lf 1108019656671527016) (lf 1342104577880981514)) (node (lf 1486237360290627659) (lf 8043735266125826129950) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 663585) (lf 74774173073416) (lf 663585) (lf 663585)) (node (lf 3391773) (lf 107756703334426) (lf 3391773) (lf 3391773)))) (node (node (node (lf 112161729937549) (lf 3375457) (lf 1126010965704917028) (lf 112161729937549)) (node (lf 34638307680295) (lf 1117005968225271886) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027448525) (lf 78068681285646) (lf 14027448525) (lf 14027448525)) (node (lf 8523735119) (lf 1098955282677825548) (lf 8523735119) (lf 8523735119))) (node (node (lf 30238650327047) (lf 1080953530431176720) (lf 891820483057057842) (lf 30238650327047)) (node (lf 4094009373) (lf 6420178589958019465240) (lf 4094009373) (lf 4094009373)) (node (lf 135804653068487) (lf 10805428262) (lf 135804653068487) (lf 135804653068487)) (node (lf 113643749955258445950812216) (lf 909805197034340366) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 122606218043535) (lf 927831144039825438) (lf 909835983762571334) (lf 122606218043535)) (node (lf 42336097181701) (lf 9298077833243826683932) (lf 42336097181701) (lf 42336097181701)) (node (lf 8389369941) (lf 639585920856735752) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099733975230) (lf 882787997316579350) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 129754989985965) (lf 900818892459933748) (lf 129754989985965) (lf 129754989985965)) (node (lf 59928551710733) (lf 8043618181331607306286) (lf 59928551710733) (lf 59928551710733)) (node (lf 1876131) (lf 74774173515784) (lf 1876131) (lf 1876131)) (node (lf 3506473) (lf 1126007667169984538) (lf 3506473) (lf 3506473)))))))
set_option maxRecDepth 524288 in
private def p42278 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48043d8530b831e0abc09647d1825a0ef498587d0a67300d4119806525891aee35d86c50c194cde3c582390c721a4299ac24701a14cce2dc8782a66316fc283532f826e03ba1eac491049e034a1e9c3d30be20f52996c4870b1617da347c78b0d1d4cae24780d0a65308bc34653278d92164c3af53258f1e0b043608710a6470c0c3a553218fd21f1a98fc61107254c7629585bd090217da205c37d08e6102a98dc18d08d6024496dc5e125b605ea96cc14b0e3a094c7f843bb8a3a0df41dd47f1831e0bd40a2815c8aaf05dc2ab92d90fe14c6628d80fb025105860c980670b0a058298bc18f05fe01940b053158f0e15fc358874ca4470014911814ea6271a841bc80d9098a129a3ddc2b30a4e17843dd8128a62300ec0505231841e48c2961c1930566149c96180b4872b0e441ca86110865225e44b8388a61f0ac40e7530d882e01f23dfc7bf261720d4423530991361ef644487bca60f08ec23e80b2a5c3161c9708c1f0e994c161ba83c507254c0e0c882b30a4e04a49728702a5f7161c181874d02ba307e46587e591121f925c7c69d0c192dde60f8b8f16ee052c5a94c1fa5f62f4c09f8c1ea6030e3421b47ab8f561fc297fc63705624bf69178690a5f7051409e8beca5f30b7c0f152f7878a01123d2c7a525ed1f7e28f818f056604b43ef815ca5ef21ac25952f58606161c3a492bd0dfd4bce181858725e3063c0b052d383224b4a977c23725894bb61ad812b105a1f2e45687caa5d720b41ad529fa53e0d6a962c19125894ba63e588ad0f71207e468881ea4ef49dc0af52e785661bfc09692e591621f3e44487cea5c7044c92052e18606058296fc0d909494afe35692bea5bb178405987a711094b6e3f4887e8f771f2c45688828f4f1e9c3dd52d98f5621ea96bc8930fd323443f452b5a56a21aa96ac3730c220e5a969c12d0fbe0582968c49b241e095240ec81d04d94b1e1b992c6a59f154c95752cd81d21b2a963c4cf258d4b2e3d587bea4cb063c93252b7870e225e95b81a48fbf1f7c46287c88ce71e9c44b466f8ce617e43374843915e1b5644c88428d9f1b542fd86cea5932104456889490031eac40052c78c260e5a962c0b725871ee43d287cb02594b0611d847d0d214afe17e874ca57b22a4461c8c511854aee355851f0afe1c0c95cc4b310d222a295bc7f9107b21f441e481d903a4ad645688c6a5671eac3e852b180ae0f82957c2db24214ab624f8863800a218c448879aa55720144304ae787fa07c40568ae6a5531e342e185f6a54f163c0b452a5866a061a951c57b0b424a725aed2a305ee0bcc5ae52a396ae0c045ba52a186b61c0494fc8ab10594a36243928ca53b49dc0b048878bc2221c25a52998bc24a643b6529b8bc248dc94cc8cf10fd4a2e0cb858f25154a1619c9284a52f0ce437b5295832e0c2419883708947128c2b4529386d60d7c10e52918116022457f528f8d3e1832946c38d07a14a2e2db85f6a4ff0dcc24085b7250e49fc2fb83e70a620e5a934c79324d14a261c68591085d1a6e3c9869aa50f16242c5839696372c1c0438b1a905720ac1ad5285847e088a93fc48124fe17da251c4a3094a1a9c2b652838c3a3982940c37307294226844835a830706540c1527f8786117a93ec6a30de149ee16d8258a4f31eac44548ab8f4a22aa93bc5e10fbe2314440415ba4aa056a135c31d04d549d60cb859900f205a2443c88110d3231443447a98f52221c2f0527385421b841ad9237211320a4467c8d1119d22de1f385688f8322dc3e0507fa112154483f426b85e20a84129835b24e609aa40dc8c5103549ce40d88c5105549c629b8712a4df154c936c49d24d7054c43087d5914a1f52934c48d0d352c3e31e8670961b2c3c3568b0c98af315c62a8370a4cf091418681fca4cb058413787e124c722b440e52618d46183292fc30d04e9497615e80ea830306540c0525b890e49661c683d8a4af18f430652558fca0d6c3d48830a4a716ec2b452518b2e1d8a927c19503322bea926c2172155492e19882e2a4930dd4005522b86e648aa923c891100d49161f091fba3f6078a921c6110c1904ee0cc8539027549060cc813aa47f0f8c91ec84b10c148ee1819234a47322943d847718f0a16ac3b843a586ea0e9291bc7850ee148d63c3858706b605844159233918a1f7a918c78b0d1e48be1ad8897113220ba916c7870f161932915c4c3094d22e64308871914a22e2432c8d110e12166468885887570dd41d5479f90ca1adc3cf88a2911b22d444647c591221f12901d20307c948a602c922123d91e663cc8004a44f01741f291fb03c9489602a821103c9488e90087d48f471e8c405522190121e76002879f0f391f4e0b68153012e1f4c3d7c8b70f5d212e452884aa43f0ddc20b8396a43b1fcc401521b906e21728f7c00523de06a290cc257241e127290bc87d10c948564488862a427035c0055211893e0964907c86510fa205a906c28504b1482e40787f3916a1fca070c0e1001548261328256a40f224440a520587c6480e002884b240322943cc51ff80ba0f8a8fec017034947de8fb8386a3f72024427c87d109d47e61fd83e2a3ef212441bc8b5106d47d605c80a4a3e7069c8f8c00523df1fcc45a8794a3db01640f24805914a20123fdc8b70ff547ae02c821303c947a623c82390c721a3a8f3c3a3079d) (ReplayFast.packedGroup 6 0xdc29f6c2f727d71d249f4c8c310554f9e91081e2a7cb0cd417153e385c61cea9f0c30505c54f7e0c280a8997b1cec399858d275d32ee65e8cbb06e14f763648738a7b748840f053cd89621ada729c3ff07f6394a723c3ff07f6391a9c8d3cd1072212c1f0843927220eaa9ecc2490d354f5e1d98da6a7ab120c1d35089a1121dba9e9c84b07c54f4626983aaa79f14fc24e53cd870a0eb41d4939189a64e429e5c49b27930eb426983a8a78f11fc23153c587ea0e5a9c0d38110a14f0e16c9244a783004400d8798a77f0fec1c553bd8f324e344259328a77709649dcd2070f354ede35384a7094a139c9cd53b58b7e1e0a9d9c7390e660cf43c653b18e761cc41858762a75f0c443b153ad85761c429d5c28704b14ea640281e2a74f078c40a8256853b0f141d44299853a0d7c14c45578b4e155a9b0d36107154e9606c84bf094d4e8e35380d909864b7c253839109ce0f049cd53a1901220f4427838726534ca41f0539f850a363a9b9c62726e54e760ff8966a73715742b185f6a7331a9c2545397817601ea9cac2710da14e4e41b8386a723126c430885d109620dc1f0932907094e3e0fa8e34a71b4d841c3538b89121a6a9c4c4830d3548f61f2923d09394e1e9038258a70b0c5c39c47b38f66202299dc62726754e0e120821ea7031e8c0f0537f878a4a0239bc3c1074d1cd639b86010e694d260e19348a6fb085c0f0537b8c3e3d8a9bcc47f07254dde00981a8a6eb39249a58d62a6e718949b95337801e4cda9b9c61f21854cee30f933aa6e31f04086536f850a49129b6d215093d4dae3f7835aa6d310e40b580a8a6cf14b43885365a43a07829b1c017001e370a9b0c83700094d7e0ff89dca6bb0a5415c811aa6b708440f053598772368a084c10926af1f143cd53558f3a205c12a53538a7603ba9a8c7250c1922a645488c30e914d3e441880e884f109c1cb534b83e64d2a9a6c4d909ba3d0a9a5c1cb2693003c0d2534787ca4d16269934388720eaa9a0c551074e0ea421c84d307ca48f4970533f87f64cf62a892e1247a47fa99cc43910960f9299bc01b0f394cce18a8762a6530eb4991c439074d4c6e34f87510e714c66132930b84aa482e90581a8a5cf0174973530385b249e297fc01303494bee195931a901b1ea446c421b843620343ca52f583ea0ffc32852e78aa20b641f2825910322142970c551093d4afe34692bb8ce62202951c03d01a54a762c5856aa4e70ca493947d18a4a1f422abc18d0aad4a4611c92fea4cb063c94e415b831e056a91dc18f254548d623d9338872b0dcc1ca4b1b8f0e4bd23ddc1910f7523460c792e0918b0bec93248b58f124b9a456c18f24691f7e2c087de914b063c97d48a18f0e4aea44fd291163522660c7923a91231484985488f8f164ca2444c78926050eee23983ba90fb064498c440b8afa102a422c787264520d63c492be8e071e2438147018f121c0237ec7890df9057e0c7815e82bb063c0ae476d8f0a1db23b7c7850edd1da63c287688ed71e143b540af832602ba058c19301611bfe3c486fe8e8f1e1c3a340b7832602da059c19301651a463c58690825b064409641278322049a094c191025104960c881248257064409547498f0e1d223a6c7870e991d163c387448e971e1c3a5468d8f161a323f3c8350fcd209e44488448fdf22243f747a1904e1e8240cc82710311f6e41387da8fb321f43ec47ad90fa1eb242dc89910b5215644c8854901b22644064875915a21d2435c8ad10d521064568840904322b44104879918a21e2412c8c5104921de46888769117224445047d791221f5a442c8a5111d220e45a889e8bc3222c2f04881910a178243fc8830bc120c644085e0905f21fc2f0435b90620d6a3cac82f06b500163ca80048f431e8400247978f2e0012993c373001505de0c6817682f306340bc40b5832602d20bdc18d02f549c623c93368f1b1e34999478f8f1e4c9a3c8c79124e14cd60cd9334a657066c995531f86e64c7a98ac2fd26294c1e0c993068fe315ec3f852c18f164b0296fc37925bd4a1e1b99286a51b14c494652a7832e4a9a952c19525494a262439288a4a31e3c9284793857a497a06ac19b01a9033e0cd80ce819b066c06640d38336034a1c9c373072503460cd80d082d3065c0b443ef86ee0fba0c4c195031106160ca81848d331e4c34c46978f261a5a34ac7930d290e461b98390872f0dcc1cb44a586f212928f4c78b23d10e3e1b9838e87530dd41d443a786ea0e9a253c379094d12a61bc84a887e70ddc1f943ed86ee0fb21f8c37707e11d8e3c787628e2b1e4438a47838f1a1e0a389c7910e251c463c887108e1f1e44387470d8f221c320c3c195030d1e063c687808eff1e343bf477d8f1a1df23bdc78d0ef51d863c787608ebf1e3c3af475d8f1e1d723adc78f0eb50f560cd83d4a4eb0c4c93a482d839a0d6c41687fd915a1ff299dc61921c549e612c881503c520ce1ad85e124f220ca414c82906b5491e1ad88351065491612c81e5102b491c40a4467817201fa230c0b90141089623385e708c1088611083610449480602992008f371e6c0024c2384ca068a3d9c87d0f6522ee44888ba91731c8c45c849e9017202c3918827117d308602e924496af2fcc572cb5700ce2b925fccbf50e362fe25fbcc2317ee191c610520182da00843d8c097000a)) (q (ReplayFast.packedGroup 6 0x4dbaa10c41728420fc4a69927f0725551ea6d8370aa8b186caa1c62121194c6e2c5931aaa8307c40d2553f8c4618a4a9ec61d2321531ea9494c6a6b701549ad4cf5831e064c0c68ac7007a2d02623c5b50a1130e667a8c47038a30e267ac1c3039633d2671cd1704ca338aa9dc51f0d561bfaa9cc5170b521782a9bc04901a554d616086c30e2954ce12380d4aa63014c3d0552f882a0fc2a96c1f32416078aa95c0590f4154a61d484810755549e90e81a8aa4b0c5411e81fcaa471a8c31e873a8f671ecc0f2526b840a154c935552187e211fc1f9551f8c7a1a7c3a78738a3f7013c0fa83ff23f554762418698aa3708044e355198b8e1dfaa8bc41707d94ec632093b0aa2b0f0c940548f88fe1a9c9db86a72732523c2535511a80634ee2db83f0981b087c0504c098c4231a25f2c39908c92f8e5f1804b2a212f8e627804d18e52cce0ca819918122f8c07c8b32966b06540cc8c0d17ca03e459a4bdb832a066458380fd17b5341e6838d3b0c4e33b2683c6290c4a341aa89c4db05064842a88c05318a5543e0cd81952a1b115c051550b9a7218a43108cfe9a4334843108d2c9a7334e43118cecaa13070c95b5507833606540cb9506aa0b54040cd8195032e0154a828059009e314ca83c07d07ce028aa82c05918e5321ea828c8700a632e2905c0012416095aa82c05b00ae31caa81c6231925540602e805919715306a608c58a9ff34cc3108d4aa9fb05740bb87e90fb953ee3e592eaa9f316cc1978178a9ef0c0c3a454f583923372a79c31f06b553c662c862318d153be255825b01e553063148c6098870ee41d88c42a89f1214a6052b18b1216d4a2742058aa6127a100c20106ce0812012c025087e4ac43cc54ed8092010c295848f06e153ae11d847d0d1d53a61ba837709061172288c2b30a4e04ac97480b48a1b14442f2850ca9cf021c195817aa9cb11dc2be887ea9c70fdc1fc887e83b30adc11f81d8a9c30acc37f54df8b8e0622a6ec5530939536e2988529075153661f8844f08aa4e8c2c7856aa9af126c90dd21b0711535619e85bf0dde1e0a3c7c3110f1d534e22b83eea9a352c49ea8698a99f52c434c8491008d53363209260a997136c24d54c98f061ceaa63c3d907513b7676e94c70882110c88854c7a24a10fc88c54c58686171c0c354c38b1a1d8276fc6ad1eed3b767728edd087a3b7aa60c241013a0342a5fc0d901d952f61a094a4a9771cd439d869f0ec552e61d383ab270316d49c054b78b824fda91ec54f247952d66808748a9671f6c42854b1891a1a62a57d11507664412a56c59106e110d6282811c886310d42f68430a9571bcc37b94a98a5a1c52a53c5c30f0152962e18782a94716dc2de84a8a943159c9cc53818a564c72372c2bb28021c543729380a563212c958549f88260f0c1b841178676045c2e08188a93b091418382eca93701543d05499906e50c2a4bc62919cd525624182430d31524e2468694a92317040c1548f8a5252362de8370912f005c44b548b8c820fc2a44c2bb0e294eb637593aca90f14b438954858a52128428553eb8ba617642ed871b06464faaa41c0db09fa1a942525481858a1c52a3fc31d054220aaa3ec587118648cc3a582df02bd51ee2c3806f0c96057ca3ccc1f0e9551de15686ad0dfd51d611a868ca8e316fca3854738b82045c19d8184a8e30cf4377877ea8071054a01546f862a199c3b0546d849e0352a35c52b0a720472a34c16301d5519e28283aaa8cb14ec38a546382720f3402254618ace0fc2a2fc42907254ede2c58591094d4e8e040807d048e034a04bc0210f5e1f0404b934502192eee5dd93a2a7372eec9db532d97764e6a98ecbbb26594a565dd931ca4ff2eec93f528b97764a2a2fbcbbb25290dc65dd85f685db2eec1b842eb85d60d74176545d8266512aa2dd43b17d5516609f8b74a8af206412b52998b660cbc94c5455865e1dbaa29c8cf0edd51465be8bd9027a30425accbf316b204f45ce5437a86e2d625cfcb39173e05145cd544f894215a2a26c6050c120b8c399544b81720112a24c15f260e511e3d387e2a88b0acc293870128871a3c33988aea8830b7c0f2543f85ee20caa1ec28304a950ee60e813d171950e627d84a8a45703649155437827e2e723dfc7bf077950d62a8849ca867016c1f25431802e0e1aa17c8ab10fd50b69038254a85701748fdd1fb23fd50a62ff85fd2425509e442864ea84b005c91047d380a600843e947b38f66025a5e9c71917a5508e029938ca843105c1f7541f806a4b12a0ec21707c14d0602d9340a8371b5c3b65419914e233c3b65277831e0bfc0379276a82f05dc3d585e0a82b005c1c55413906e200a95bc017256d504690d849a87c301741f051f7802e47da9c0c60f0c190f869c083e0a6db48840f2480b9016079241dd36d107522ee45d8722a81f12842684499a7921262a06c9b3137219ec4cc4d5393f219e44f94d01918620c267cd2c126124c1a5ddcbbb19f2354a5ddc6170c3a3402592cb2501f62eea67cc62319f14bfe0f887f325fd502e33988d6a81318fc20e83eea80f013c0f0540581ba002aa01c63f07dd500615d8712a7ff05a418780eea7fb16541848168a7f716242b653f984861a6a9fbc33f030d4fd619c93f385720a529f8c0a901464fbe12080d4a6df0b649b74ca18b86117264fcca1193e) (q (ReplayFast.packedGroup 6 0xd8c3c187810dae328c5b987430af22dd439389448e870504aae85270566066c0cb813f159611f411d878b0e86169c0c583690bde0dbc41987a911621bfc354876303fe2d72651c363032e04fcaae836d032a0da41b781992ae655f45b2811f01f2328c6528689193d25160cb894512860da42f785790aea2dd45b686bb0ec51d0e0cb8141027e0cac5c68b5e828305042fa836f0e865562a1dc5b328a9224645487028e8706640a08b310e86306c29382b31122065c5b7819b15d606545e5818b06d20dbc11d847d287605d417f81ff17e950ee0cc8b3103362bac0ca8bcb02e605bc19583270a222ffc60281d9805a00cc0ec8bf082eb05d423e823b10660d6c0ac87bd0f9e4c1c0b6812882eb08ec0ba4be98476149c159830317d205d60ba817106b61f3c0944be98606161c23e823b0a4e0acc419816f0f751d0e448814103322cc40cb819b15d606545e5880d0be655e43a182af054a0aac5f88c051806555cab98c1916ee11f42d9948103322cc40cb8b6f032a2f2c0c586a90d861b0460a943b0b021484a5a4891828217d41b7878b2ab11d0e0a0957f2af21d0c0cc8b31032e2dbc0cd8aeb032a2f2c40685f306da062c1ad882b0f9e230cab68bf10066224460a8be90e2955b60a0957f2af21d0c0cd8aeb101a555cab6847d183155fe0ca8bcb032e0cbc1938b772ae63012abcc19702822dbc0ca8bcb06d217bc17d8303180655e4a1d556d83322cc40cb8b6f032a2f2c2f9818b06b620ac3e788c329022fa460a85810a4220cc0b88128aad71f3c292956e97d31aa435f943b0b0e1d223a1c19b15d608ecaab8c18828320340cd81950316065c60b8743027a0bd457081410b9a17642e985210a36149c5ef8be117d255b4abe8b7717162e5c923823b2ad52e5e2f98195055e0aac5cb8baf0d8652025c5c5f306da065446d88cd0eda1b5c38886a90d7e2e2aabec5e906c655ee3738782aadb06540cb831d06462ee4ab98b76aacb0abcab24141832a1d0c09e819b15c2305c406818b032e0da42f7956d02820d1c15282b305562ee45f48baf2aae2f9c23e957316ee55dc36b86eb17c216ac3b688d90f52554cabcc6c10ec555de2f9836d0e2555ce2f48363174f1ba43c141418e8604f40ca8141063e2e9c5c6c36f06c6087a0a0c743027a066c0ca8ae10bea0dbc0a0823b17192e2e3a48bea82831d0c09e819517162ebc60b819b15c2062cab682f525d61f2c1ad956f2aae2f9c3f2924710de23340a083690bde55cc3b186a90d922f7c2c095749717062c3a1813d2ada0bd497587cb182e2e2c0965575825a058425a802f00624e32ab9c743027a20340ca819706d20dbcaa98beb108a55c632381ff173d55be01a812caadb06543c5956baaae2f9a5c5c1950e8604f42fa836f17161e2c5c6c69b17cd2e2e3a18195027a305c0cd8ae1006a2f5c016825b05ea17cc0c581970bea0d6c3f2816128a22e2c92c8bde9717065c0cc84ab01e51d0e0cb83690bde06643a18b8d0ec62e2cab4c6c10d7e03caab2c033046e53ec0964b8b8bde0da40cb8743171a1d843b1869f032a2d2c190895912ae305c2fa836f17161a6c5c495650e4e55a41788b630d8e1832ab4c19703362b3c11d852705661e24354818b248e22cc3158702aacb065c0cd8acf06de17d460b8b8b05661a6c5c4823b0f1206545a58321101a062c5bb85b3059a491c46d86d98db21db23a1c195032e2d2c1908c1705ee55945c5873d0566149c3a187350f0e065c0cd8acf0bd2062c2fa836f06c61a6c5c4823b248e22ccab487010dae1e0aab4c19706de17d434d862b17111d0e3c3819703362b3c0ca8b4b101a17a40c585f506de0d8c6ac95690efe2ddc2d987430d362e2411d868921111d0e0ca8197169616cc3c3819b159e062caab8b89047611f4923883311661d0c38155698dae20346ac8787032e066c567818b0bea0dbc34d8d57171208ec31b8647248e2d545ad88b30dfe51dc354879316c5559617b87870e7a06540cb8b4b0642066c5678c17101a17cc1b6818b0bea0dbcab2873516ee356434d87130e2a355c5c486d70d521a2411d876b11a6236c46192470e920aac2bf8b632acf1b0c5c155658bd20d8c3c182f70f0e06540cb8b4b0642066c5678c17031617d41b786d70dd22d9c07c82a50d362e2411d82d92ac720a440f828a901b17a41b187170f022032ab0c87f10ea138aaafc19b032a2b6411d8bcc96e706540cb8bcf027e2dcaa2cc195032e5162aaec195032e066457a813f1605556e5c5813d17d1554e09e858717d5305e0ca819703322c2409e8af897f31e241598527285e1c02406c5ef06d21c5c3b0819b032a065c2fa8b772a9a552c5759553101a08cc11d8bf927b23062406c19716de17bc1b487170ec230742c38303032a2f2c2d9832f0f0a062c2fa836f101a491c46d92370dae305caacc69b1831305e0c581991662066c57585f306da11f441985270e26306a406c195179616cc19781991662066c57587850be60db40c582a505660aac6028c1b1806555c60c847d0e2654d436b86eb182a48dc60b85151019555e2fa836f0d35554e0ca81972aa62ddaaaac7a70f29554e2f783690e2e1d84aa6954b0bea0dbc34d867518315546414881f0519553e07c82a526d605eaaa6c195032e1c7c38d945aaa9706540cb871928b351645e855498426) (ReplayFast.packedGroup 6 0xb3407986430316065c1ab82a505660aac5b28bb1180655cc5bb85b30bb21b043618bd3182a161c290874d11a2232c03280670f522fd4a28847d0cc230622ecc19916620acc5d882a516ca17cca44434f83322cc42f986a9069e0a941598b6529122ec21a9c6a70c190d3e0cd8aeb069e2fd4119815703322cc4166818b06a617642e98527262e2ec43f2957f06b50d4e0cd8aeb069e2fd4032823303322cc416685f3032a065c2fa9235181e0d4c2ea85850b024b14a288c1517e300b492c435383362bac0cc8b31069e2fd403282330d52055c0ca8bcb059a17cc0c5931725a61f843f280330f962fc4094948102de2ec43c4835a869f1aa40ab819b15d60664598819517960b3407985f306da304c5e987870b0e0d3c1a9823b18321c543308bb11822149c23b806725e249943f0817117d31f2c094434f98262f4c2c3819b15d606545e580f30c8617a42fa8be918321984608847700ce35743d38855016610240428089069d35760cd8aeb01e6304c5e98be91832198460881570fc605825f4c78703362bac0cc8b31032a2f2c16685f306da062c5f487151761304e0ab819b15d603cc32f866718323044033858518261f8c9784c1383362bac23e823b01e6190c2f485f50f4e2154339930708121a340428441069f0f6c2318c1282af0b34079834d069e0bfc0ab82fb06062fd46018c1d0cbe30646ae819b15d611f40cc8b310be64b142908527182a54d45d84d5d83362bac0cc8b3106da0dbc016803303b62fc26acc23b08fa4bf26abc5790e8934f623e92bb25812cfe1668d5701e6547c3548643032a065c0cc872716ee55a40ca8197167e0cbc2d385f306da5164aa585791a7a1d126abc0f32a3e1aa416686430be60db40ca8197028a052c3938b770e3e16941918c1b16a20bdc3a38d3d9182233c651c76d0dae1c4a60dc199032e55a25f3c195032e0b34079951f0e4e2ddc5a58321182e1aa40c582d12a9a0b743608b63055620ac40d826c971306540cb8b89027a2f9a5f6c5f506de1a625d8c2cd1762306a5e9c2cd032a065ca2d4bb1832a065caad4b65859a06540cb8c05176204fc5b24bc985b20a1450c479f84ca1e7c24d46638c7a198c9a84bc78d4a13e42544bc584761a325e0c23b08fa4afa5d5c63f083a0fc25bac8770fb92cf665f861b196925160a081e0915b511c05b480da442501a3a1c5790e3a1562393c5e906c61e02376c44128391b1e159852725411b163c086bb8d761c7438d8bec8d772f4c5e540f381e60b3665f86171981050610380a081e7065c0a08743029606540a29557169a20341b485ef01e61d8c4a2819702821d0c0a58195028a17bc1b4876316a20bdc2bc86c503362b1caab8b4d08fa1e2c406818b06de0b3441888c32ae21d2a166c197032a0664577851b0a4e2d24abe8b4e81e71b140cb81410e86052c0cd8195028a2b1caab8b4d08fa08ec3c5819915de20340c586a901e62d442bc82f70e92232c3d485210a36149c5a38b49169e1b0cabe8b3d16ee0aac9f540f38d8a065c0a087430296066c0ca8145158e555c5a6847d04761e2c49b819915de24d40c583690bde1d8434f80f30d821b243638b4f168e183415985270aea1c9c3d48b7706460b341ad40f38bde0da43b086c5032e05043a1814b033606540a28ac72aae2d3411d878b03322bbc406818b0bea0dbc1b18b3d05e20aac0798b7729760c8c320835b248e1ef446d876f0cf62cec1118085260e017c2198203168601a45cf40f3832e06542f783690ec224dc0cc89350e4e1aec07946c582821d0c0a58197032a051449b8199126a17a41b485ef06c616842d2854d0a96168c5a48b77168a1e0c3c086ed16ea190430687390ec61b1436380f28e87066c0ca85f506de1d0c56c8d570bea0dbc34d81412aba22b45b98527031606540cb8743167e15ec5d58bc116ee16943d4889b03362b645e68bc50cea53aa5e2c1950e8605044568b730c562f325e0c1412aba22b45b98195032e1d0c59f857b0bd2062c2fa836f06c62f0434d8783179a1b5c3158bf897874acc0964bc1828222b45b98195032e1d0c59f857b2aba16842a6854b0b462f245e28527032a25cc4ba85e906d217bc1b187830f021b5c3768b750c821ce430687630d521b14a7092b9178d2dd62f485f508ba13e469e48ad975606543a18141032e35644568b750b4216945e4957d16ed2eae0ca87430bea0dbc3c58ca2915b06543a18197167e0504aae85f306da148428d8525178e2f245e0957d16ee555caaf8bc30e261c54a9a86eb0d7e2eac5d8945905fa0aac19488ac978706540cd8ad9032e2cfc2fa85ef00be019c9808bc29ab306540cd8ad90bea0dbc6abc47d19452dd60a08195032e1d0c59f857b03161ea441885e1119648cc43492b316e9328e34d8bcc96eb05040ca81970e862cfc0a1857b2aba20342f9836d16ea2f46354871496eb06540cd8ad9032e2cfc1b485ef29ee2f443b186bf0d822f1c5d582ab05f655bcaba47438282065c1b485ef03322dd43b187432ad22dca3a1c197028204fcaab8b710b4e06543a18b770f0a066c565847d0bde0da45ba87630d521d84a5d86412aba0acc293862b031634fc3818545285d2dd60cb8141027e555c5b88743101a251639a8d591aba1a246ab4743832e050409f85f506de1d0c34d8b708e87050409f85e9032e)))) (q (q (ReplayFast.packedGroup 6 0x557416885770aea2db41a782cd005e076c09f819703362b2c5f68b7102ae55742228085010e00c45af434f832e0d3c5b544458336065c565847d04764b0a1a7c19b032e2b2c2f985f5005a00d492c8b6885a3066c0cb802f059a076c09f8acb17da2dc42d381572aba149c3c480f30c86062c3158d3c83b706540ed8b9302ae00bc16680f32aba06540cd8ad900660acc2938643178622741688bed17990b4631b92c083b70db41b781d282af00bc16685f306da06540ab813f028a2f3c38a802f059a055c09f81450bea0dbc0ed86992abd076e3548157059a00bc0a2813f032a2f3c60d9459060615ec07986430e9a230446781972a3e1c9c5bb954b0b4a17cc1b681db068e328a0edc6a902ae0b340178145027e06545e78c1b28b20c0c2bd80f30c861d3446681972a3e1c9c5bb8785032a062c1b78363248e0cb410f8ba282af00bc16685f306da055c59f871482eb14141d44157832a065c5b9814b169d00be0ab802f059a065c5b7819b159e08ec5f68b88805f06540cb81570b9a00ba0b9c52705664bb2018c36f06c6088a017c02f032e055c5b782cd032a2d2c190819915f2062c1b485ef00621c5c168875f0d521c9c5bb878517ce2ec429382b325d622ac0b940318332065c0ab8af903362b3c018803316aa00b41b6836f03b505cea7086190e0500c60178175032e055c5b7819516960c840cd8acf01e617cc1b6818b016a1ef40b9834f17621c4401893252a3e2d8c61582f106b50d3e0cb819b02ae2b3c0ba81951696066457c836d06c6144407a80f9052e2d9a0b9c1970336055c5678175016a1ed446787bd16de06545a5832103322be416686d702e62ec428880f901f605c45b38b870eda1bbc5bb4173805e065c0ab8b6f032a2d2c190895712b203cc0c58031069e0d6c17982f116b62d8c32c866502e61b8c306434f832e055c5b7895712b20b3407981950f161e146158b8916ee18f439281598cb61832018c199032e055c57c82a505562d9c5b1957302e500be0ba819702ae2dbc16681951696051c190819b159e2f4c1a785cb0b0615fca288b8302b211145bb87350baa00bc05a87b50bb2233ca0d402f8332065c57c819b159e00d4018802f16f24e341c68d308bb305640cb815716de2f4c17b8787032a2d2c190819915f203cc32185f306da062c3db87bd11860d6c3a382b30d521c445d845d5832a065c0ab85cd9696066c2e68ace888b065c0ca81571696066c56784450b9b021c5c68b60888b055c0cb844517022f4c1a7857f17060654166858328a2172c5b782f70f0e05d45a5832103322be40cd8acf0316553c5b3957317620acc3ca835b0f4e1fbc05a817b005a00d407d8b79170e0e8c9464445832e055c5e9834f0afe2e0c0ca82cd0b0651442e58b6f05ee1e1c0ba8b4b0642066457c819b159e062c044954f16ce55cc5d882b30f2a1e9c42d80b5016600b401a805f16f24a2494683db073211221a7cbd3069e056638b85e906c606540cb82cd17a6055c0ac8b6e869f065c0ab8b6f05ee1e1c0ba819516960c840cc8af9059a03cc32185f306da062c3a588c1119623344679247054a0acc1558b6717622d8cab98b770b661db43d486d70a42559c3884175832e055c5b7819516960c840cc8af903362b3c4ab8959059a03cc32185f3031617742ea847708fa51445c486610caa19745e98b5d02ea1d2c4669247054a0acc5b386e5176105d616685e9032a065c1b1871702b31c6c3c08b7682af0b340ab8175069e0b540ac434f833606541668157027a2b8407981970f161e1c5c48beb0cba197c5ec808300ce30a20bac19b032a0b340ab813d15c203cc2f4819706c608cc11d8b9f1712195c32f81750f021e0c0ecc6a30e7105d60cd8195059a055c09e8ae104762e24079819704662e7c3308bd90cbe554c5e982f50c861aec42288cb0fca05820acc195059a055c09e82f5182e062c0cb83690bde05642e685d30a3614842938be117be2ec4abe8b9716ee491c5c587172a9a1afc3af4159832a0b340ab813d182e03cc321819702b20a9415982ab17722ec45d7957316ee05cc5e995532a9a211446088cf02ea16ac5f086eb2aed05d63b686d72aed05ce07985f306d217bc99286c12a461d7a0acc19b032a0b340ab813d15c20bd460b85f30316065c2fa879510560d6c42a86730f9e55ac5eb817302b205d441985850b0251440968bf117bd05d61668157027a06545eb80f30c8617d41b781750d1a1a645c441758b9602140ca82cd02ae04f44c4898b03362b8407986430bd2065c2fa8363088a2f74231846507b618fc1d18be10b562ddc3c087830d461ce43318bd900ce10220acc18b02ae0bd44158173248e23343ca87a703360654166813d15c203cc32185e9032e0d8c0ac80b30b9601940338b9f28a2199c5e9874b0e2e1b120b9c19b032a0b340ab813d15c20bd40798643032e11dc23e9451171219743308bd3173e0194a3e41598f2a20cc3d381590165055e0cc8b31069e2ec429387890bb2055c0cd8aeb032a2f2c166818b17da306411d847d02ea05cc0b7832b064e14445ff81d916c90d3e2f9836d0e2a0b34abf85d9069e055c0cd8aeb03322cc40ca8bcb01e6190c0c581972a3e1c9c5bb878517da306411d8175248e174c29088cd182a1d3435f8c1c8bb30d3c0ab819b15d6066459881951796) (q (ReplayFast.packedGroup 6 0x1fe490b849f09b64fea611c5fb283644141328c230ff21fdc90b92070c4a127c12a84db04ee1bd47c051058c364412a0dc4b1112d501e40c88bea7f7186c7d048638aa2016c43153eba312185c8c353cba84e20e29dcc1f305be01649f353ad8c42186c8e053a1a29a185c8a8519d8c2e3e1a8cad1950c2e46729b7c417083a18529a8d1930c2e46629a7c62122e14d0e05c91f501464ce619f8184a65341ac30b906ea64b4f4c41c53018bc617ac28452fd88560dc2976c5b727f54b0e99c83aaa57f20f4427932928610e269e58388a5772dac1b8844f07dd4ae61fd93bca5670924127807ea5430fcc1f785b525394a6622a8b6aa5230c340ff528d84ea0c3c076528985821c5293bc197033601ea939c0290f394966182827497b3005c5ec5235857e03b2442c16501d919460d486510feb22143fa4bc39e32185c5e152058846031c03f4eff88563a9e0b280809d230b6440c952b020a09626aed343286535661d9938c9a7b0b64a154ca385b22dba615c30b249530a619882ec96d710445b54c198bf6306260ec35f0311306e1e483a89833139ca6d84a498033c647708b6d1d592ea61f9952129192c7e6008ba901f62c7a60bc5bb0305304e2c187a8975b3aa4757843d1d4d2c866098bad01f22c8260ace9105b23a2a609c10301fa2c02608c43d1e01303e0b280f097ff06645ff4c039dca099478f4bff832e03aa5fcc24101a52fd6120822297e3069ca1687f697db0d043c04beb8b1a1d6a0fdc1fb03f20bb25f3c5bd08c92f8630b8f0c97bf3c7c30b8f1897bb3b8430b8ee497b31fcc41b8883034e0e2431d86b48d6f4d3c35b4bd78a5e01225e9c55105b248625e7c55107c52f36132801709361e7c42e87f3106e06a4325941497973b0430b8ebc978b189c7904bc39e3e12c47864bc19772188c3108eca97733b545d8c6291df12e7e5cf8baf8c46187478b4ba38b1216441f84b9f9daa185c7684b97972e219c9704b9780b61e825c9c52f01dd2e362ff85fd00152e2e2b386e5291e0fca5c4c58906e12e1e30e8f18834b0174002879d0fe620240d24b81a74206dc0f041a580ba07cc0f081ad03492de62a8805b24092dde132943c96e70b6c5b74b7180b20b649dc920896df07cca93952c96db0b649044b6b88360dc21d2c56b005d04ee920813b0a5e0e925b4c24304392d8e29f8b6296cf0fbc5b2d4b907e52d8e1fa83f096c30fd41d6938c90c7218c24e4b5f8322553a5adc78524e505ce0c8817296ab064c6ac4b5183262f02363c1910d8d015e0c99564804b015c01247b380aa1eca5a5c18d25312d1e2c29276968301649b747d183221f4259fc78925210b4618e82d082af0a8c0ab45cd83261732598c19117f12be602c954895d711b4a9c4ae18326539256cc2f128fd2b3e1e0949e8f771e243dd48d18606234245ac191116915c611d8570859b08bc1664acb802655024c5c4152a212566180947a914b1e1c45240318a4e00c249bc47d1789215e2c394f6908b18fca9748338c26075e267928083ab075c1b581d48e6b149ca70472781b650e2392c5b529091b9632094608dc7161c42246d98a6654d2362c5c329d11aee1a195188ccb0d0ca6f46638a6e520232cc2c728c9195e29693ac8cab1244a36462b8c22517a2eec59728dd176624280d08bab0d841b582928ae311f40599309178915be2b885e30add153629186350e0111163af85eb0e290d3e11e821c85a30bc41508794859b19f434741d99dea3c5c21e8efe82af0cb428d80fd0dc206ac079c12b051a207c3e3403185661c02017c5e9032a065c1b180f3059a0d3c5bb802f0f021e0c31e81d8805f06540cb82cd069e2ddc017803102960514079844505a215342e785cb02ae066457782b3126a066c56389370f12190c0c587270c7a1c94331860d168619945cf80690812215c16a85cc888b1c5c39342d1859a00c416a8195032e0b341a78b7702ae00bc01881450332052c5778527126a24dc3c480f30bd20d8c22285d5173e0bcc16885790aee2d445a186630f010b464668643032a062c0cb85e10e960b445a845d5832e066c0ca8ac7031617542f0847708fa2d0c3308b4c8bab06540cb85d4888b055c166802f006205140ca8199032e052c57782b303362b1c3c480f3031617345cf84450bab15e42bb8b510cce2d0a222c2cd032e065401780310296062c0ab8789028a066c563819915de0acc2e68b9f069e2ddc49a893701e617a41b1844516a2196433293510f0117361798233248d11160ab82cd005e00c40a281950332065c0a58aef0566149c0cd8ac70f1203cc321818b05ee1d2c92388cb047608cc3d48b4d173e11dc3308b42869f055c166802f006205140ca8199032e052c57782b30a4e066c563878901e6190c0c5871f0b4a0c8c1a78b510af20bdc3a588cb119a1ea4923847708fa08cc5a18b4d0cc22e7a1a7c031064600bc2d2871f02ae0b340a281950332065c0a58aef0566066c563878901e6190c2f9818b0bea0d3c2bb857516862d1c32e8667169a2e7c11d82f31ab2491c31a88db16821dbc3b6838d0cf21b6c1e78b4507462d221a7c0f3059a00bc018814502960b4419185a50e3e055c0ca8199032e2bbc2938789031620bc46786d885a3065c0cd8195158e11dc23e8b430cba2d320edc12d096a21a43e44031832e00bc16681db027e) (ReplayFast.packedGroup 6 0x840298799100a0b648ec91eb21c933c66788617034a3ee630e90ea99e306948e88c238c464382256c4b12056308c30784ac9847185c81748a3834a507467888a3002e0054008906920da38e46d9860f1845228ea0e88a320d24444a0e81a522fa183c8c084b122f609945ec880f24120b6480048a3a83a52d480381a51f72183caa6941d265250742fc8b6304ca1fe440b88a30d6a069c5bb8631217d401ea0e84b12b0a06947dcd41d201533c667881a5283a000400b8015209e41a48368e391f72183c5d5816d05b241c429f84b124d933c601081a5283a33c48be90692222183c02a918122f60014258826517b133c667881a5283a12c480391172b0b183c9a851178042014c3ce8817034a507488b82d904b20a0c860500ba18218748c75007a00e183c8054fc39f86185c7df55838c4618748d650c9a19a185c8645557a162188c8a25011aaae4042ac0c61d22f555fe0109057215607cc02a94558f3a51529e5d3cb071506960d29141a282185c30e90aaa28344e431190a68933185c8a0438587f615445e78849109a20dc90a8499070955f62fc8b64aaf3134c29f83a907e20eb41fa8384a96b52d488a557787f64e4a3fac837286222343f987f4aaeb07cca4c554b8c2e42aaa5ac61722314aee3a48c1f25e54a6694c85650abe4aeaa4cc02127b7085c9ed5125a146188c89254238042508a69ec623223112b630e8fd8834b12b41fd8d3d29320694aa981a5296a12b269ec1a5095a0fec69e805b0aa22f3c42687d7240e485497082d92ae552d61fd954a9a7b5074aa58fb8834b12b41fd8d3d034a526602d8551179e21343eb921525c2134c1d5843905b252d497341a5895a3efc00b9499004e0692a4cc4ad1a7a0feca4c4d3d895a0feca0e95750aa241ac0f98d3caaeb5074802557382a6040c12c55718c2e3abaab7c7d702a555b63119028aad7185c7eb5393979e4d0442483ad272555a6311908ca9333f4c8208bcf268221241d69498aacf559c30b861d2199559e8648623235945fe8bf917aa5330fcc94c83f0aacb5074a9f8b66aabf0ce410e555d8c4639f2316c62d07152d9e5b390bea0134024802554da83a4d425b2d50f16c94f3ea4d907990ce20fc1c4468baab61a2c8464cf180424f3a5b1c83d242e193ea0a862d96c61272256d5390c9e5534256854b8c2e41e2256c0170c3a33c40f9805905b255643168b6f24f220242038405080209843ec92170f3a041407f849f0936053c2a584ad24c954c60109530a2ff185c8bf554daa72193caa6955b8c2e1874822554d8c9e005c916954f0bf22e7caa694d2aa9f0084029879d10125562916d41d16cf185c30e90c28c9f193c83a81f300b20b6493c82832191193ea0e864f20d64234416c2d919ba17e45b28ebd004205b410b8b670f651a2e31190408c9f005c2fc954f0c4607cc02c82d92ab22dbc93c88091006097413082810fb2485c3ce93370fe6223408280ff23fa48b424f814f0a7e063c1f8882d07ea1a2c327555983e650b25b3c43916cd553e0f9805905b249e414190e2aa73553ca9c55578c2e4052aa9c6171f85553e30b861d1fad55361fa954b83e618b2804c6172011552637a9545867a529aaa0c4ed075154e681486231fa5306e2768c1a96cb534c22b8b64a3f3016c2a891f8979f016c5e755358ad21ceaa97c3fb247d549e19a8184a243186c8905519887a4422a88c61b1fa5541e30d8f5ea9ef036486b5369840e4da29b8d37104b153a626d92e0a9cb03647e854e183e6441616c942d102b20549044f4b9e96183c882508fa116183c847546f81b251ba462c2a11189537e8d1860f234d52ee2d49560a85b0164a1654b980624b9409554b58206054aa4fd0e10c1e4392939c05924e53e7606b8f9ca7cf016416c93e6a91f036406b8f46a91b036484051bf81b246fa7a5c0d71e9552267e0860f1f89470e8df860f2385521606b8f44a47f016c2a8923f286b12c4a1a547f802e005471d501d81b24072a3ec61b1cf544ee0fa81e2a26f44dc307913aa8f7004c02781f123dd51be06b8f94a25b0364896546d8b8a0612815d02b0c1e409aa31c407009a4d82a2bc04d0f4149ce93982d928ad4f3e02a85f926c21e841fa8867279e0fc27cecf9d0c1e3e82a30c1cd10022272a2fc04d0f3921de43b855883471fcc0d1545b82a61f6440b54598052110c10b816d0f65515e40481e2a8ab20249ad545185b2515a887cfff05b2443aa23c28304b14dc69b88810a87b0b749354fa181ae3e82a1cc6210c52438aa19c0d71e9150be310861b269d50b616c81e2a84f188430d9028a8235044a0a4f3581ae3cd2a0ec6290c42506e30d90e2a7f7035c7ce4f7181ae3dc29f5c0d71ea94eb606b8f60a743035c7d5536f876236da81ed053039240f29a7c0d71f3d4ade06b8f4ca517439c30b90f4979b12c45e6510581ae3d3a42fc04500860eb40de92b68feb193c31c91fc8c5b18b495b94310c5e4f2a319c0ff242118b6319862d23fa1fd4327414790be48443e081470219308e2fc80d9178202e49b783f107de119c03e8c232a0e16dc22881e701ba05941b8944b0086518c1d681bd27d64ca49a8941b2741308e05c80d701b217e41f883ef08ce01f4a83845103ce03740b2928b2896010ca3183ad0a6e4a540de93ad0bf20fc429f9545184644148fe934ea20b))) (q (ReplayFast.packedGroup 6 0x19349454b638c2e439a424c3df0c9a40d430b902c8c9b001c00280090c1a1a74351868b002e07cc326883729c2556402c82d9101249e490b879d21f6035c10281051ec9193634581f3000e0014004860d0d3a1a8c00b88490c461fd43268f3516ca3aba424c68b03e6001c00280090c1a1a74351801717023cd44248b630ff206a41328fd89093001c00280090c1a1a744244f35a036405c1328b7297030fec02e9391109312c47ec43df87be20ee345801719e220de0f9955900b20b64404907524f11fd602a8f348c9b07cc00b83fb00ba2e049de43df87be54e2317c55305ba1806029802102da55bc3cd43878aa20e1a1efc68b002e001465194e103e6556402c82d904b620244019279107a485c3fa879d0fe622348fe83df09560e221efc05907be185cab391eb0c82041407f926b21d10f7e30090f30da61cf4326862f21c50e1e1fd868b002e20ec21c83df1092213441b9215070e4f2424f483b874e0eac1d684d3107650c29a8d5490de14c9606b8f74a5fb0054a2f52bf81ae3e8a95cc0d71ecd4ade30b9040a5331f140864dbf85b636fa936c2df244b154c10288b910c2201434091eca44316549d152018c2e47ae06b8f5ea39748dc8e3c17b23871eac46d51bf899a1b4a8d3c01528c5467695083aaa30318748464f979e1203647cb8623238144de31194e4a22f189c7eb511585b63f7284cc6230c3e3f6a847c15301fe0962842c01b004e371a7d2c6f1067a0a4a7d0c6f50de255141d54f9781b23e5a7cec731066e1e0a7cbc6170c3a43627b8c2c1290d3d2e3209298912f3cec1418fda86a719041a94385888220b2002c0d7070a0014a0e88971f0923163118f86912f5074002919d070b0e140028f7128520e1400288c488cf119c0f388969e6b008ca2a48c58c2e3dd21c2d429000a0e1479a86171e711f5e1a094a6870b3e841c2908f04ca3e5c2588bd2870b3e840028385002e3e5cabb8f9d0c2e50a40028fa50c1e4e821c2cfa1000a3d2c1fd948f070a4e4c5e784af002a21343eb9207242a4b8426983ab0872154402d82d925ce054446282569f4300147cb8fa109624264abe911510320b6490492b705b201643d191eb210942667cb8fa109620014a42801704ca514483c4fa1800a42643078fa0a133001484c8f9d0c2e50a47d251158bf2219c41f849d2af2126a7d0d3a10c2e3e8284cc005211e005c02c82d92ab207cc40492790f3a06e484c861728523d8a84cd4291ebd423e00292b70c2e50ca842c7a303ca085c75a4f97800a3e5c30b946ea1034884912507583721e727cbc0d928523e5a838c623269d41a63c086f69e1f1874ab4409785064d52002c097000a3c3c30e948ca0b318748df502b80b20b6480ec2832775173615185cca00f00448034bdd97ba4382803c3b900364e327e1d02f21c9210e42183bc9f7301747dc4fbfa10a185c8404e7b88464bf224cc1f303c106961fa9422812f03640d28005012e12620d2c005214a025e04b8017034a39ec787c0051e1303644514e7b804e2dc204bc0d9012d20b610b92008feb0fec95f4097800a025c85284998c4644ba10cc0532ae9025e0d28499050618740138017000a50748e19187012e468402d92b8812f50740029187004e005cabe8f0900a605b43cb80970432470224cc1a5000a39ec24c87f510593c2e22d845306e12f8627f845b075520b630b91c70c1e472a3fac3fb0fe91266416800517c2537c24c8021002e014c3ce88090f361f5c0b6800505b250b40f2815303e2085c29f8e791756471a5f0c0051e16431c002957d17c13c2e00b954e8feb55640f987f5100520b6a0e8005105939ee00290d499e31874ab64c238c3a40125ecc6230c3a470224cc499234655f478548a3a1aa185c86c41a5834a001430b885d81b2407a416c6172311126630791a72afa3c3a0d2d01d000b06940028499105a50d443388190fa618748299007288d20b60028fc28fa7410430b9044834b33c43078c23000b126402e81a509621264002802710ba1f4c416954a8fa7429c1328bd2800b06942588017283a1e7400287d3102e3efa42ec1a51fa64504416c4b1002e09945ec880f10ba39ec00241a599e2183c24c81a500b620b20d2c01719e2183c24c81a5205641642a8941d004e1e6c3cc92151096228c9a85059a93e40be30b90f2a05733c4307882d834a20b47ec500785b2414a7dfcfbf17b2187413290a09f7f44545bb90be9f7347fca598152885710ac1b84e7b8936041412a442b81720594215807c9abb516c12c4c23834a401c8474c0186c207fa1c5d32507152f7e5ef861718452f7e7dc91d097bb185c8754bc38aa2219c42888a3a5c2134c6ae482d8c3a40aa3e9c7a120f1185660f86e28a973a0c256c6171cf512664518499002e152cabe8b9f002a005c000837b095a1aa425886150fa6554c0b6861720ae390416c8bab0a7e49b23e9cfbf211a20b482944ad834a423ca4484ad0c1e416472182d91756502484c853f0872085c3e9454b8a9641d224cc8a309322f0cab34bcba362185c8d54bc3aafa2f2cabe85f9205e183c5e18b63102e2f7c600957116da2f725e1d57d092a12c45e1502f834a55f478a86171e39401e30b9098895b185c84944999146126401093ce893312c40d284ad19e2183c8038499226d401e25890070c2e12c430e90f2a00f) (q (ReplayFast.packedGroup 6 0x213679394b50c4a3c9c0b7864122fe0b642a8816f0c4a18f4793900b267e0fec8fc8fb9109a040c9c34625a1fa4604258911902de001400480070c491f163e2814b02191896312861b0c1a1a7c8ef41478052136c0a3849ea30344648c090fd0c4a461631490aea3034464a65861b10ce20640b780050012001c16c93ab04b20a0c93090e6a2333c9c88c90fd2186187c86251199e4e05c487ec16f000a00240039260918b14a437a4107831a064408342058c3e44620b7c20502de509a140c24d0d350816793900902df08140b782810c520812140c62121ed08160b78f27232905be462828121fa0b7c02c855309b600a410288610faa21c40a887210b0e49b4312816ea1fb18849924281850250bc4624281918a016416e855309b600a424f92af255a218413d8281002a1f54402887102a247b445c87210452226286ac01528ad231679394b5118a3c9c99448c581ae3c9c00b8b671ca22312869c5ed0d3122e602c92f882e3188c313919a82df01642a982df040a49ac45c886110ce05bc0b887d5100a54ac91b815103c6005446982ff24664bc284dc5532309412e3128f589e4f1254793502d8e9e19a2815c05900ba406a7dfc5bf0ef53c9e6b591409017085c4054f2586c21e32405c767101535b624783d8874b501c3914219874a086430c8d6c9e1347146b6c617239935ae6b586271ad6086430c90d49ad708641d2902d1e49301615b82948c9b0d0c3c142198432189c10c864d180a005c3118e51074a40d2326c2190c4e08641d2864c980b08643138219074a188c84d48bb80920114424c24b03a508666b58fbf2096005c10c82d91e4e22ec14384dd1ada4b3c4248c0521e2434c9078eda980b08640028c050c822d948c0920d1dad3016867920d219522ee8258fbf05b23c9c6b58017074a086400290ef21f2483487e82eb11763c2431f8b6521ea202476c8217216122ee87e855305b2016407a82990ade434460288bb020a03fe07f943c9e4f005c8154f0980b208643ec92170f3a00847848f2723c6483e31f8b64a0973efc6b583a504320014824904305b20a1c26e93ab259e205c8259217241a126c2589046a41b0024003863d251d47de398873923d70cdc1714f9d8e9e3e74a8f51dd8e9e1b4a8cec02329353b16313861d1d89460676990f121f719045b24fbf9e4a186430f90289e4b0e949454ec58c46476a748c2dd29ba483c9064d6d8aa20b649739345242135ae1d28d6b257e189c8f54d6b8c3a186495c48b58c464772215c6231c190e961d2842b002e3efa41dc16d02a519fe40c908e885710ac16c8059074a44b480e88a2885720ec1d2d53908562f2c00380050012183434e86a3225a016416c82eb074a0054008867f16ca46742278455116a306c6af929d0ad616343348671049253426afc3f1005e10641b848b5a746357c6b58d6d02da12c4937467f874a54e433f8bca905b149c45a43a5aa720b640038005001210ac306869d0d4644b41d28b65233a10e4416902b05b2016480e8e911012079476b821721e53a4602c87d9242e1e7478480211e4920b616c882d096241e4a988e911d8a4894760482d85b2016480e8ed7105a43ca1d2d5390856001c00280090c1a1a8c34e912d05b2016480e956726820eb41d293c121f540ae2589209103241e25efc02700423b4a215d53908562f2c31f867f800a47f416c8bdf0c46559c33f93bc97bf005c8c09044979708645ef47db90322f0a215d539225a10ac31f821900b20b6480e8bdc885744b4a9c8bcb0ade1f6c175802f0856559a80ec02720393946013902a8857154402d934111760eb4013802127924b0c1e391f707fa4f449e78c1b1db610ac72853d198363b54726842b97c210aa8fbd1f7179d4b0e02d85511176009c9618dcf1baa4f3e16e867ea793016c2a888bb004e0b64822867f20954f0633f90f2a77b43dc30b90e88fb744b410c87daa7771f549039572a587154402d92c29797086431e87db80b22f2c2a893b917861f6c40c82d9211d4ee62a888baa7471074a6c53478a9e22ee3d092ad10a24d1a33fc54f00ba19fc26983ab08720f94913884d0d0222ea9d0c3fd03e250aa961c01b255a4f0426992c2871312c41c453938d0a1c8a9a7c73d0ce14c0e43284e48cff153c24f88b910c2212c33f83e4a25b035c89652998c4640da90dc05d07c948560da8258a3fb002400386a324ad44b6896861d23f9480601182db00aa42028fec6231f3d45163d18bc2a25b035c89643a58962486ca1a42e786c617bc1b482e7074944de2a890d2a25b48047b15117848e4a42858c059288142662df8780a0eb188c31391b8a05b188c8e6485da132445c81a43df850e225a1c3c283050e437210cc0d907be40b4858838707be217483a868b002e2d9410c86232afe3b9210cd0ab04323b1a1c3c85d070e0f7c89250b18d16005c1ef885d070e41d48928641225a0864320862321623b1c16f845727a24892896d0ab228a009c9dc507587be4fac3119324a05b44bc30b912c9e1301642a982df040a04040a9485d87be3fac30b83df1fcd20ee89b885c87bf20ec1ef8f089703115c1d5484980a600840b692990f350f7e42483df17020a1c3458f3583e601649814b8187be187c1ef8619269d21261ef861f222e0f7e3458017109220dc1ef464d8c46035c7d643df87be) (ReplayFast.packedGroup 6 0x37419d818b11be0ad418782ed11ca02fc0c385e302d1239648b80dd061e06440c991650676062c15a82ed15822c3455e48df922e041c5908adb11ca245c06e833b0322064c184829315ae237c46e921295af2b5c48b80dd032202643674adb95ae245c08380dd067606440c98adb06ce0c24aaf8abd01a2179c0c34adb922e041c5904ac1847e010a472c917020e0d9459046cf86a21b3c472800a957b2afc55e81dd15812b5e48b810701ba0cec0c58313161a25a61b581fc92cb073448fc8011165245e06e833b122d041e06e833b020e245e15c8913821e0a4a083c0dd067606440c981070172237c02188dd001604540c285c523ea243611f821e820f0374083916500e6031419d819103020454aaf83510d9e501c472c91103ba2452367c91303ba245a1a8c91d123e002a083c0dd067606440c581932846010c55e9285157e07748b28ac081c3091c0fe40dd81c2041c0c680dd12d22394189824700e607f2083c0e1020e06440c9818d15762bf403980bf0bed03860c8818d06a2038c485890d01c10d460838191032606341a880b919f62aea1a8c6cf05720d440b4812f06ba0a4a472c193031a238c472800a86a31b3c2ca859901ba059c1a8818d007a0e444b2896f15ae0df44bd897d00152b5e4c18981001525be4bb897900151b3e0838193031a064455d80bf22ca2c0c0ee8aff0672513c3678365121a242c90982928d9f06340c88b0703262aec0c593bb254e05a41768b0507da2c242ca859b05760f743678b011a89259662e81f119a5175e463926304dd0d462ed85d706aa0d440c9818d02d2038c07285990b362b5c56f8add15c6192c3589315118e498c435826f096a06741be8ad100822b6a2fbc31303f9041ea159429280a00ec07180e501ba04bc01e818d04ee25a42fb8373130625944bc896f033a32ac63b8c9719a601641c081068bef0634a159429280a03744b4803b01c604bc15c800b12da258c2ea819d0bee32ac66782d912e925a64b38969001525d64b98975001550160c9818d11ca238ca029428a85750a4a158cfb8326063447288e32809323667d8211191950a60c88193031a2aeca14942b862601cc99a85ed02d150a60c9818d03222aec57e91651606077457f833917e9509e18482e2a66b01cc99a53bb80ea4eeaa03c0b9280d508e02182b71619501e19d8181270f045400552bda57a1c0a9b8c48b00ea166421941078042041a9abc491270d4b8e0ce8fba961b0c4c176824516194596184924a961b091c0214107a6ae041a580c191031a2c345805155897a4dc289bc2b925c5223e3398213111d3a9e93b837116d63a9a86fc32b02f130a615a8c289fff1d3c31e951f0e6616e42c48568964303ac077859502d12c7e5908b1e9feb16242dc83709077014c41d4fbd9f7a3fd42a8855322bd3fd68b2855522a93ef67ff8ff50a9e3fca7ddd07f1f923ef42a78fbaa0ff41fc2aa855320e5431eaa384649fa343dc7eb855521993f3e7e790df1fa215548634fcfa26e154c2a78fcea26f44dc7ee52f997464be29f5c58b07ce15b29e8cfd702da3d8a9e7cfc10e7e3f129e4c50d0a1614ac1d353c3814251b405253ab85e24eaa9e0c4910d314ef62cd8168a77716640b453ab855220a29d1c5c50136060a9c3c24f01a14dc635084a6a68b0ce412182eca67f14dc38653298d3e1b4c365853705821c4a992c66d0cd20c5497dc5930ebd4be62948ba8a59f162429485b506e149869309280a587191c53652bfa6a61b4295cc05107fa0f8a957c48d0cd14a760b2859ca51f0cec14a528baa424aa41f9526f8a760b1c389526d8b7e1cea930c3972702129a425c4b1109548962de8462a44727fc502839b141548461888274a41f4a041c98529295948360fb89c2a3f3105c1c951f18422085c86c51e393e626ec32389f6a38b07c43fa462d896218b23e9c61d0fa5025e1418027012d2d7e1938b5ea37b16c497d4b5b8b562d6a5a8c78b16a12d563c58b5496971e145a5435386ee0d4a8cac37729992e2e3208b8a91a31e1c46851818c5205c28bfc60f24190b3623782cc931718fc4c547fb84223b020ddc6231b05025e02a8797012e1fec10881bb033a1fd2804c2bf04e9394614c89e08fa755b407fc0ff0c3650e407fc0ff002e1f4c07f80171e1d2e5e30b8dce96cf18746b347c584224912327cdc5020318746f640ff81fe0404ab346338c2e186487a462f8bca15a20a6c30705c504163a7873082030b642a8805b02022e5c3cc93bb0f3504062a8805b0202054c3ea881310c2096408292e08203040431940ff9ca21f4c07f814d0c822d945cf805316ca05bc5cf802102da54c43ce864f102e12ac16c922304ae055480440ff829a39449de862f00b203fc2698b81173d03fe2a992cf01fe4ab20a6ce5116cd052616c825710262014a1641478052136c14187c5028e05340a493708f8b0a0c01484db0f364ab43e2901ca23315448de50fda3e24d22805c05b2785025e01380968c5b219c41f862ca013096c0784f878b7a1bda327c867107e193a793c37700152c3e3a78b0e909b0ec489e46258e9e19aa0b7c16f285e1892425c01729ad1896793816f1096185c312484b81ae3e1a312c0d71f0905be31286210c3605bc81446259e4e40240b7c84d02de189431e86410c3618a431091ad29d2218442591f921d5))))) (q (q (q (ReplayFast.packedGroup 6 0x24740054383960200bca82853f033222e493c8809100e1f649038153211e03e4081879d16562cbc1c184a1165921e668586ed18b51c86174836906c60b9401795050a7e2c043908d0b1a3a32bc00a82df0c023204a878d0f00521e7440488b903e23342390cb01005e54145a287211966005480e8cac8e432d14174802f2a0a14fc5808b4f169234c443c806b162e1c8431f934e80d722f445f87d90f4620640a881e3211e01ac3ce487980be21e25a4c2e9168a2d3c02f836906de2d2431f81fd168a00bca82853f1602066c0cb86710e7a19fc67281f116ad19fe39088bd117e1f6433f92fc969300bc29f801500be0da41b7820316922d340f88cde969f017c017853f06d20dbc3078203162e2d2466f81f1002a2d365808601191e543c9398d369693101c0fa8bf2962f2c040179505032a066469581f524f22e6c07c8b16968b0b6416d8cc6966f1a643364b29842226ea593c1f103c12c3631e837324852bce06c8af29613225493b4b078336065c9868968960b2c9c07d8c0a960718646598c830c02326a580c61906da0da41b78363194a185c64f4aff98c2004c66b4ae383e23082472cae311ca33da57ec78327612b8e0e194f4957b066c0ca8abc95b7184433846ed8336065c93b86ed00f9186656d8619292e343a56dc61915c62b6c68c4aef86d20d8c2b387fe8c33186406d836d032a0d8c0cc8aef02352bd6489808295e7065c0cc84c301d92bc620a931e95df046427e82948c33507430c4ae99a4e185c69646198c32065c0cc80d701da2ffc255825b032a066408c811b04ee134c96846199a662b8c30c42e78bd20b9a571c1950332035c282811a95bf2b7c60380fb17652b7e07e80f917a918666a786191a912b6e30c8d1295af2c9c59186db16512b36a818c7a958303f40818afe957b2fec5748089174125a62f485ef12d12ae60b6819517b62eda4b4c569104d244e489836f06d207f44a2c19b032e01f2174c5e90bde15b41744913912a0dbc1b481ff03fa10a44898c4106da066c1b7819903a6010a489c89506de0da40fe81ff0852349402e8cd503ce066c0ca800f19d200743fa879d190620244a24909803a43f2472c1cb0392333246fcc5b18a2314c16c8600912b1bb443c489383360664022487986de0da40fe42e9805e0da41b182e88fab310c62483b31a691bb637683f506d20dbc0ff841d0fa9217e00f8d58904f0da41b187fe8ffb0ba401746ed87ea066c0ca836f06c6087c05081e70dda1ff441346ed99c21bb463c482787b6321c41386ed189633fc9a4921d26b5209e6498c3118f6084c9b293488ffb079c3fe43e1842610f41f047d583ce33643fe87d48fff0b8c01747fd8336066442f47d5988a33646779509077234fa3dfc4c709960dc2348c53326a5177e38994870bb714cc25245d18eba530c8aa87608ab314bc29a84a4889b14ac8f343bd9d9a3b5421e8eca873b063407c82a529f604921acc2df05b63ed21aac5290b260dc21a4c33b023a060a14dc3110ebd09b608e8184822b0a84129826c820f148c01b863b0f7e02d206ec0dd2002426c8bc40dd81ba46342aa900281bb15442a7900e818b0f742bb883110f2156205fc107057202fc19d8912817f031406e818f0326063456380bf029e04520e6c39b0779053e19c821e822f0e6c2264115831a063c06e802d020e031467a8193158e030401d8b37022a2d3405f8698822b063c0c68b3b0bbe176c1ac83550c7204540d681cc822b18e43ff8827283a0ef2062c10701ba177c1ac818f0326063401680c511be2b1c67a803b26ae2cdc5a68639022a2d142ec944f048e2cec59c81170ffa22548f48691042e07d4626411786b20d540e681cf042207c462641158c72064c0c6818f158e177c2ed811516a60cf408b82cd17ea2cea08bc33d0572226c41383bd07362d2408986ef0535045631c85df06b20d541a485d10cf21a3c449889d119e200491b86270399042e2ef83590692174433c868f28161dba062c1070216031419d810f0b8a0622062c10701ba063c0c9818d158e33d401d80c7018a2cdc08a86390d322d3208ac18f01ba06340838193158e00ec59b80c519ea0454016839d031e063459b85df0bb60d641aa81cd0ffe209c1cf83bc822b042c08382b901ba177c2ed835906aa063c0c9818d005a045c01d80c7018a045467a8b371692053c2de87d5039a1ffc4138be507791f560c7818d073b557c0d68b3a8217041c06e818f032606344848117022a00f467a83a7121223940c7818d01ba041c0c98117022a2d145a48113018a0e74085414f8c762d3c3759486821706340c7819104ee557c59d896918e231bc02c810b0f861f540a782d918fd25a62218917842233f2472c18f01ba041c0c68193022e045406288e4822f2b1c08b8acc9213134c1d5810701ba063c0c9818d11be2b1c67a8b45018a0e6c472cc8511ca557c59d48e5842233aa46fc107022b0cec0878180820f03740c8818f031a2bbc19d8107030203740c78191031a2bbc4838909270d041e0c7819101ba241c4849213031e064406e818d15de0cec149818f032203740c98ab9031a2bbc04c8af3020e2bc40ee8af506ca492a083c18f0322064c06e8ab90172041c1b28968820f063c0c880dd031a2bbc19d829281bb037419d810711be04540c285e302d20d9414948df820e) (q (ReplayFast.packedGroup 6 0x664031804a80d72c040ca81991666040c07e8b0a80c72c040ca81991581013620a863f0cd100be2a783e280530d8c1b487fd000617a42f78af30ad5003600680290c320db41b182932a161a942f4836309f21bdc5778780801b18641b683630526003458085f30bd217d41b7821f005e0e64284804d159a11940318ab90886352c67f81471a2901360cd8195014100be014802f2a1e34e2017c36f06d22c040018197033600a4986804d159a00bc0fe808302da54e2017cb01159a00840018197033600a4986804d06d20d8c171802f2a0a14fc006836f07ce1054101806300d6339c67982d9031501ae1b78363043e2c040cd8195032e05b41088ad5167601945cc406386de0d8c10f861906da0a4c5808c73195a32bc0f58283157901361b4836305c600bc29f800d028100a64b48af3000500565798568801b000c5798003160e000c0cd8199001a004c0078c65002a30b2006c00306da066c1b4836f06c6066462b8cdd001a30dc00ad2f70c362bfa001c0f700c6000c04a841d0052543c574806b18ca322c00a804d01260eb4449409396022ba40d28002809b01345748b0101ee018c014950f00d6322c0108003012a107463280150f3248e40b685f30bea0f6462480ad012501ae03180292a1e054c1d6889300d62c04574800307ea01348038063012a10740148197033230b400a9361095603b461f80d90431054e03180292a1e2c040a98027004231ea0a9c0630006025420e804d15d20fd49c6801529e103de0cd819901ee30cc0228ae900c6000c04a841d18a6005458080292a1e31cc010804d16c1024e991809281ef2ba4580800307ea01348038cbe812b2ba403185ef0bea000c21b85f3112a17a4753402980062ba444a85f50bde00a493b8436805334e40268063000610745748029002a3022014cb010052000c57483f5271a2ba42fa85f3079e224c3ea404d80c6013404a8be32a1e2cf204ac00316122ba2026c00315d2225493b804d00c60f945f1406b8cfe2c02031c00315d217bc2fa86ed085d012e5d280f91639000e0cd8197000622fc1b483630e462c040018cb30096320c0b6861906da06541b18d0b00d633a4149828300c62ed2035c003009632cc16c8b028097000c17389130006012c62f8d0b033606540cb836906c601ac65982e305b22b945ac406b800607c466a404b8336065c57a40038006005400b894518a9000e580836906de03dc02f8153000605b40fe8082800701ac00186e51602054c01080f700960db41b4836f06c632ec04a821b0a7e209a04ac04b160200843cb87af09a6136c65a83a9075633041d68439042e52649c680690129086e1b1836906da0dbc9568cba82a703dc035800316020db41b4836f06c6086c639950f2916013c3728cb50a7e32ec26d8152843701ac00186e504363224a8794fe8437000c10d950f1599086e580821b09b634e210dc00300d619041f8853f01ee013410d92ac82a700a495640f780062514300861901ee00bc165827a81ef14fc46f40038336065c00180f715ea314a07bc00305d22c041b483631226020c1c1815301ee1e844288cb90e4647fa1c1c00307fa32e2174c0511971020e04182e882a7065c0cc8af70336066458c80651585020e0cd8195032e020c5a1806515b9020e0cd8195032e01bc0348ac68007000c041806b1226054c39090d510a206540cb838307fa4ae429f8551286e4c4c0f88cda8707065c0cc8d4119b2469ca77947a82a7054c0cb8199297e25a20a9c0030106435441f804d0956054ca0a83fd1a8e2dc46884153a6c20ff466c408380062c040cd819702a6244c0418c6307060e146274383aa02318c1b4836307061c8e29f87fe8e43183c5874385870a31a20a9c19b032e0b64489808318b5000e580819b032e009c489808302a6000c62c82cb032a065c1fe8b5903e22c040138ccc82a72c040138cee8007066c0cb891301062c04013800318b20ff40a981f1199919fe00d80211861180662783e5aa1e53021c1c19b032a1e849b68851040e0f9421c80a685d3066c0ca8197173a2ce40338ad285cf543c6904153960206540cc81e316322e740a9880884f7015458080210f3a20240f2821718d1086e5808027005233b20f5c2131981062e0cb81990f421e744338817093a53bc12b415381ee1e72031c19b032e01b40318ac88283186446f8c4e80d7050445e82e706f21c841b4836305ca01ac4a28c6b18da314c16d802f100e47b4103883b102e482462a406b82821c840358d2f196633540f8910480d72c041b4836305ca00bca82801500d6330c16c901d1a0501ae173836906c60b9400a8b01005e54145a2901d195a342400a8b01005e541480e853f033219fc1c1806b0c021e1c3a081eb0e46062c3ec92fd02a2054c07b806f1655062e580818b1012205c8f6927b0d020cb413d821a82830da41b182e5005e14fc580819b032a342c68e82e9195e21e416f80150c023204a878d0f00524bf4404814123d922f606c82e68e430b9c06c836906c60b943908879168a22f462986ed196522f60cd8197117a22fe03e8c5e917b066c0cb88bd00fa31b245ecb0106f200bc0cd81970706079c041880723da081c41d881724f60a0c62c483b8a7e2c040cd81950fb220ec0508c4e900f2c0401795050a7e066440488070fb2481c0a9927b01f2) (ReplayFast.packedGroup 6 0xf41ec43f78bfe18141fb82008287055403085e311a24bcc32187e304024a443d387f706c2091c11e82490b1623f44f88aa3260e021404381871311018618685e30ae617fc302805f24ce080407081fd0c860d84113836b047a092413a86a90eb219a42cc858b084a10640d7806115462a9c47e89f1060611f43a688c905c619cc98d868d0cf61e045544061861a017c93380e10402190c0fe8361044e08f4124836b04ea1aa43ac86050bfe19a42cc858b084a10640d7806d000e03b430493b703ce096c03088a5136e2a3c4fb8143145e06ac20047a58b42125c28a87a510fd10063048007276e1814171931b1f9d050e4fb89030baa044c0878a9b0142264424b80871d5501863048007276e178c3028145027e0b8c4788975263601840c2810f028506be2f685eb0bc6255c4af893911c224f44ad87fd08fa355c46487a70ce61a34938867d128e253c1ec8463005a021405a406d8bfe18142c88593035206bc02f806d04020c341fbc669049207f20d7c401099a0fda0a1c145028641fc7e78a19133e06bc8f7479385c60d42200c5950b22190c20086b58fee08021fbc0e70b120fdc0d485950b2616443028ba3000e17fc35a8671061a497c3c9835f053e0b0415a888b11ca237c495893125e61f9446586e30e2e1c74172835091cb2a9455892f30fca232c37187170e3a0b9452248df8ae61824302852711be26dc472891385c61ce2472caa705ca291c7dd8fcf05ea070c96948df8bc615cc18192f325a61f843f287cb119604a437180f50e2e0b940c288bf144e03e44c448bf8e2e1c747dd8fcf0386267a445c57312ae257c483893912ba1ff444588c70e960bdc17189429117149c2f685eb0f9604b4016803907b2251a3fec7170e3a0b944a146b58b2a164435a87f780fa445c04046b58b120fdc3028ba309561ff21fbc609274906a62f685e306d901b61fb8595127616444e3806711d210042c489d30c0a17fc2c98671010201b41fe83dd216a272ca2789bb04223bb404d8967027e3fe2036c605174617fc2c985910ce210041fb89c71126165449d806d0b12274c255825b0ae6432c8919159080606a43fc87f7242e481c44584cd236612fc0738b772346244435a87bb0b42126a45ec6090c0a397c72a947f16e62dbc73982cb0e7110062ca83f71276164c4ed83030f0e16244e98591138e02043028ba304b617b42f184cd06da12fc0738911117a22fc2008e3a917f391c1fd9282880339bc72f8e6b1caa2f34200851b247522f63048605080e0ffc036910120c2456c5b7873f05961ce48af43f78b2a164404085890b2618145d184ab0bda178c2b984cd06da12fc07383f703ea07cc71e8e371c7638cc1fd805d0a8f4e443148e3887ef18142ff86710102096c1fb894b0a8e22560f88893a0ce0ff483b43f78c0a17fc338808104b60bfc1fb87fd00de29ac0f8908320ee15442a7861502b91ff612d85479cda39dc72b8bd31c550fde17f818f14e22a9c498806f1cda319c7318e771c7e3a1472b87fd07ee151c3cf92330a3620c243cc1f11f7520ee32488278d362ab2403c5ed0c96191c34d8a6c8fff257c325894a8ffb39b473b8e5717a6057a3ccc33527c118c600385eb0bca536c318852d0a5614bc27784ed13b2270c4888299137e1e643eac1990f5f011412581d3057a4cba318d4db075214dc1e4853913b207544cb87bf0faa18c43d747d5875214e4488853713b20acc1d594db139a144c2f28007056a1f5407a811b06760a5436b87fd11d200cc09587cf116254ec39a89db0d5248423fec09b030d1f563048fa505311efe00380ee8f5f14e4488853713b22744304800728d61bd44df86df01fa3e8a3ccc1d5132e18ec01c87979b96380c1428ddc817f02fc61c8ccb039230d23a0c2b10c6e1c02391c22f29e51bb611d80b48dcb036426180028cff0eaca9485b7010518662db8589096e0864041809526f1180606b812f023517d68d9826520ed17ce6d28df51b6a37dca708dda8bdf38046db82651bb917a625292ed09510f9681282db1fc90e161b183f100ea03b21c1ca1f1442002a001c00309490dc65258a4d0c19018e2fd872709f6018a001c00324c10dbe001920e86db000c3df435580060d521b4c00326890d8e00192f885db000c94542e980062ea2173c0031fe90a5e00192ce84f7000c61442238006431a10dc0031cf508660018f0a8407000c7a541fb80062e2a0f5c00316d5069600181fa8337000ca104199800653b20cbc00327010656001949c8317000c567415380062eea0a3c00327350506001932c81ef000c98e40ad80064a5204ac00324fd024e00192a88107000c1b8406b80060bb2031c003075616dca9484a518322e22025c41525a900a612494b0802b1e1419492ea801b01dca994003801a341c1b483630ffe000c2f485ef002a00a42f486190be600342b3850b2a1e0d8c1b682970332000c0cd92f70bea0dbc34c806303a2088c035836f06da0744580804b0126020c08180fd249d024e0d588e51875020e580819503322c5407c8b9480d717cc1b6871306c617a43c18b0100d62cd45fe8c0b17de19ec31b8d5080d717cc1b6871306c617a43c1819500d62e845df8bbd0cf61b6c6ad406b8be60db43898b01033203ec5828ad7162218dc6aa4063960206540cc806b164a2cca025cb01032a))) (q (ReplayFast.packedGroup 6 0xc141b3835d0bd6221451b8a3b00de3a147318e571c961ff425887111cee520c1498e1d05062862442c5ed0bc6214c032806f11ea035430a812f027a06144bd48539d0e0b6c72b42dd8b9a01b400380ed057e09d418282ef06ce0d740d780610bfe181449d895712be25444a1858b250e1e1c040867112961ffc3f182dd0c291f8e2ff92870aba157c44a8e851cc612c473b46158dd63f0216ec94b000e03b43f186b5128e185444a8e8705ba395a3f1d16f05ba441a30ac3db129615cc3028401127208c430a8935031a0c843f1812f007a0a4c470894108ee01a4151840910aa1e523f1c9350bda17ac06a83d111c25434034821d1c2a1bf6043893c8c2b17b42f585e3030a061c09794d307a11736036800701da0afc13a830505de0d9c1ae81af00c217b42f585e30ae61824302853f094e167439c87e30c863bfc6af84251f763ef430a893b12be25444a188a10f0e1c740a5874b126a23340c2812f021e074406a89411272238418e85cc8c2b182403680070a7e129c30282bf04ea0c140d787390bda17ac2f18d5f1f9e3eec0308eff0c860d9c1ae8615110a2704450813f0dfa25d4429871091431f8425881f11c5122160a2888509620f9230aca8f14761fc438e86148fc71f8c2f5928890a70614088810f20d11f8e003806d01da0afc13a81af0fc6214c4ae895f0d562542429c06d035e0c143fe86050c1214fc39c8007094e0bbc1b380610bda063c0a287f10fca214c4ed8ab1151e1e24445871f156a0f9424b8a9b28e228bc153831d06b608d4413488ba06607cc7e448538e3a40cc7e481f3139a1aac4ec47fd948e29143558a3a8fc7001c03680ed057e09d4182853f0c0a18240d787390b3a0d9c1ae80610bd6178c3f181eb10a622144e08a471116292438c87fc9117178c3c04885828a40e416d8fec90a71814304853f0e7224ec4af89430e3a1ff68f0909d03ee3a223f1c0070a7e18143048739094e03b47dd8fcf0fc21bf449d895f12861c740f991e08dfb001c09f814512ea06140978111021e074437e47e1a02e40842a790388dfb291c5228a3b147a28644cf8497054e0714450444d83e640c20d7c06d000e0c442cd81af246a09d20d7c58d0c0a165c1f8860900da001c253859b062201842b986a90d821d643a8827101da06bc2268361010217fc1cb82eb1f763f3c7de87e10dd61bf44a186b50296251c49a840106760cfc49c8941035624f237ec2ff028a28dc5228a3b00de147c37e92f08fc31f8449d46b592a20df44a5444d8c1201b4003858d094e165c3a8857300c20c442cd86a90d821d6413880ed035e18141f882e51f9e3eec03582270102178c226893b12ba25444a186eb0f12147c179814b0d6a24d40c2810f022225044aa86f5054e0c7424b86df1a9a4baa226c44d0fc327344ec89c10a3e1fc437ec6b50fc1113622681450dd707c40f98e2a8d6b22ac313861d0df9113617f8a37148a28ec037851f25e21f843f188ab089a267c125824d047e23c452189e308ee1924447444d8562071438141af93a62a945448a6b12ae0bfc28f806f031e4bc43f087e5115621ac25a837d14ae113417281af147d11363c4831b06c210044d7823105620d6a200c04103a106be0358227035e0ac44d7804103a906be3c4835b0dfe0c7436b8295144d050e0328067138d01860a180610b2e166c3ac86b482870c34036800724be0dac15f888503f90186186806d028614fc030929d07ed018618685eb0bc601849488175843607f2030c1af080201b418686090bfe1b2c16080070b3203b41fa81430d5201840f3825b0bda17ac2f18361044e091c11e82450dd6086c213841b0ffa222c226804724821c4c0ba88bf08ba214a45fd2f30fc61f943d388cb10ae1c5c38e82e5133e290c519847d006e02da445c90325e61f9446588570e2e1c7417288f0889b01b4030830d0c12050c20081af048e08f412286eb0bc617ac10d87fd0836089c1b0818f07ea001c29f84a70d52079c22692f30fc61f943d388cb10ae1c5c38e82e5148611f445f80b6889b17fc03684270d52096c2f68573151e2ab43c5847d0f4a2a6c226885393ee2ab454080a5011619f47608eef0ca3005c32847fd8bfe109c0c786a90ae623445478aad120627dc3c5847d0f4a2a6c42987fd15020294045867d1e39214e4db8903155a297402380370c7237f2375c245047a091c0c786a90ae60804321842511a22a3c5568903136e1e2c23e87a515361bac3fe8a5d008e00dc31c8d668ffb17b422646eb93ee240c5568a81014a022c33e8e16835f10042cc81430a7e1aa418685eb0bc61bac321821b084a106493380e103fa0d84113823d035d1bae2cc840112b6257c3c3806d12a20c3430485ff0d960b0400380ed028614fc35485eb0ae60804948842700ee0d8411e824511c21ff449e8939032611f43d2895510a6251c49e88e10bda17ac30486050e26113437586e7129e02944a08731011606ac76d4853927223844ad83ad006e18e40238dcb226e06ac4a04401849219849484143828610042cc858b12ad1006186806d0bfe1aa40308573000e0e5c1fb81650fee01f407689511296190c2008853128d050e186806d0bfe1aa40308573000e05540768143154e2a3c2c5928714e20fdc3fb807d0c86100452e88538a3a0df420584b510d6214a200c5ed0bd6) (q (ReplayFast.packedGroup 6 0x1c7442b88cb0fca1fc21d2c3d1035e018403685ed0bfe18141cb859d0ce217341d289c713b624ec4e088a100ce23a42af86451076275a2afc55f117b22f489f82df1fd122f616d82d92065157e2af88bd117e0b647fc83fd202522fe88383fd224522f620383ff22020b647f948a180c206bc1d289db07a224ec18185cd1382020416e86a90ae6221438b92ba91230e6c1dd4885910a397416c8e30910b0b7c16d8e24874b173430285ff00c206bc33883d1010201b42ce8397074a257c5388a4700de1f8c435855f0ffa0b7c4a2486b83e6209e71b83fb1c751ff63758e208fc7201c30a43a58b9a18142ff8061035e19c41e88081074a28dc3f1882710a61ff416d81f120a9209e3f185cd074a0f444a581af00c2020430285ff0ce217b43238a6d10d6288451b47e38b9a0e9451b83d1129615cc12d806d035e0b743548061010218142ff86710b3a14fc3f183010bda1c5c42b88cb0fca209c3238a6d25e221ae0a188f51077093c34d48278c2a04f44bd94c5100e050c47a809903ba27a2403c2d91cad0e9630285ff00c206bc33883d1010201b42ce839704b6192c1d2855d0abe2254226ce2b1cae0b6422643a58ae60b74354864b04b601b40d783d100c2020430285ff0ce2167429f85cd0fc61d944138807128601bc72b83a504ad201e16f86148fc70c0430486050e661f8c0b588070c961d3446587e5104e20ec4b08a4900de214a41dc64b06021c6c4a1806f02be395c12b805928b5209e3fe8e8700de250a403ca3714ea1c6c3fe81f512891ff642981f1212d1f8e3f1894b146e29d44bd871b027a222a3f1c3010c9618543a688c11196233c3f287e312c224d44a185b306461c6ca1d876d21e22be489f47e380de4bc22e6c5cd05d51f6e32588a48b9b0c1430285ff00c206bc338806d07a2167416e86a90bda1c5c39782e306c20cd419985cd13b624ec4ee89671376215c46088cf287619ec45045cd860a06bc03683d10b3a0b8c19983610636492c2af8717000e17fc076860500c219c404083970bda17340fa8895129629c450e89e9031e0bfc37181430f0e08a446688f5248e0354151803b1345173618281af00da0f442ce82e306c2157c2ae87170bfe0b74165860500c219c404086a904b617b42b9844d0ffe0bfc97887e51196173442b8a708b9b19243258826889b185472b8e4b1cda39dc31482570fb639a21e8c609035e01b416e86a900c2096c2b98605061e16642c7816501c60f44212c2e305d60cdc39843d18c0a0fc42ff8671072e182439c83d1147e270451b8a4d0c2a225473685551d0d0f463048007094e18142ff8671072e0f444ed87e308990f4630285ff0ce20fc43048007094e0e5c1e8844d084a225443c8a6a87a30bdc30283f10c12001c25385ff072e271c4e98911139a3f3c7de871d0a420df43a489c31182231c42c886b0966125c4e886290c4603741d189cb0b4611ac1ee844685bb06bc030806d04b615cc30480070bfe181416e830f0b32163c0b280e304ea19c425383f106be0a7c16082bd05c61ce41e889db13a624444e689c113b2265c7e78fbb0e3a148417b86ab038a22421e8c6050c121ce41f88007094e17fc1cb85cd089a1f8c1e88425118e22543e58a6514d6248c4d18fcf1f7614840e1812c8fc718141f88a71154e22540fb8fba889b18141f88853128a11345388aa71f763ef41fd88bc889b192c22645cd8bfe0e5c51b8a4d0ffa225474243d18c0a0fc417983d1084a22543a5844d8e3a29aa212c60507e207dc3258fbb14d50f46179885311ca1cfc4a242dd835e018403685ed0c12001c2ff860501da0afc13a8367060a0f4439c858b010219c416e89db151e29c441d87e285bb0184302806d000e03b415f8275060a18240d783d10e72162c04082dd05de0d9c1ae85ed0bc615cc21288cb0fca4bcc0ae81430b9a01bc51b88f5027a0354226897a8b9b17b42f189c111d204f406a8967089b04bc0c244258c0a17fc03081af00da001c07682bf04ea0c1430483d10e72162c338871705ba0d9c2f686e3100e22fc4e343d185ba1734036800701da0afc13a830505de0d9c1ae81af00c215cc2ff83d1250e109c1cb8425154e274c51f8787157a23f4032931710a61f944a288cb12d10f4616e818f0b9a01b400380ed057e09d418282ef06ce0d740d780610bd6178c2b98609110a4edc2c58aa713a62a2451f87871582017c10d807b25e21f9c1e88989027a0f9444593cf089a12c439f8ff887a317b42f585e30ae606140c3809b025e04441d58a7b152a0f445758a5695831e1c2f18573157a23f40328233262e1f9446588e5158204f44c48185025e043c0e88a27135e0c7415188989583389c2588e28957b063c2f685e30ae60354097803b052606144d78a27131208c418e82a3027a2ae61ad88df8fca0572442c06d000e03b415f8275060a06bc0308081110a237c52681f5144328844a24a4d948e192c51b4a2183e60b6c71a49698e7e23924a2c1f31c8923963a482db1cb1237e44286050bfe01840d7867100da001c07682bf04ea0d9c2f689c713b622fe32288a18d36275a442c6050bfe01840d7867101020b74036800701da0afc13a830506ce17b444289c7139a2704429806711d2035401e89c306fa45bc16d9106910b18142ff8061035e19c4040806d05ba001c07682bf04ea) (ReplayFast.packedGroup 6 0x1f8450386090bfe06bc0ad86d3142a01b42f589bd290207c4447ca130d562342429c30703f91f86003806101d6056c03086090bfe46fc3f0815b00da01842f685e30c0a214c2af8ba30b220db4445883504ca17d48b68e8503e20ff4a8d488b8586020403e824510f300ec0e8485380c2001c2ff8605083619a241ace5703e222fca8d47e18fc201b2415c5230b3906be03681af0fc30184126800703a60b0c075459d855a20d435692bc835f018449f806d0bd6178c30480070bfe18140ad895f035e19a43358591276e162c20c821b048a1b4c4a8895703fa1ac4183873912861f8438e82d9229106be030806d0abe16440d7842586ce0b761b281d2835f018449f815b12be0bf44ad806d0ae6001c07580f1099a0b0c2c48957035e0bac4a1871d227e09948f041af929611d44af86090c0a1c5c39c87310e960cdc464819500d6020449d823f03e224f44478e4a80db018400381af00d90b5618a865f049207fa0d7c59301e1056e2c9859c80db018416e859d0b12056c0368a15127e266c181818f037e07040d782eb00c228543c385730c12181438b87310e960cdc4669247041e087c4ef41af86c21fc2036c15b0b3a16242c8860505ba17fc03681bf038207140ce81af0ce2276c49d89c7031e109419b82d50fe30d9c17144258c12181439882ea85ab0bf42f683370d36087c4eb89bb08ea084c91841af860e0fdc03e824703fe18142ff90d30cd101b6304860500da06bc16a82d7860e109216ac5ff0c0a19c40408e56835f017c0f881af132d056e2ce858905ba018430486050e72056c4cd89b71272267c4d781450e3a3fc4036c26500d9056e2c486050c121ce42c880610bfe06fc0e0815b0ce2020416a819d05ae270216ac9fd137a07c4429415b838206fc2c480610ae6056c50a893f13fa0c0c3f882d305a9056e2c88589037e07040ad82d7102a06b44f142d78b12181430487390ae60bc416a826505b20b6c266903885ab1814304873905aa0b5c3c387f112ae1c743a58d1b27d11fc63c3818f1056230c91986e305be057216bc95f154e063c0a287f11962495216ac2d505ae3fc20adc31b06ba0fdc02f86050c121ce40308879142a257c5238aa705f605140ad8cc905b632c243cc0610ae61e1c44c893f1286255c17e871d0e9623349238d1b05b2331240ac23d043d01b64db893900da234416c805f03e2267c4cb87fd860e0b8c1e8c36103f90e960308a150c1218142c88589141a1ff41e88591060e0fdc02f83a48ffb17fc30280810ce226f430ac1f11c951526334850b84921a621e8c73913fa1c747ee43a585d618242ff86050b221624398833705c60c1c04086711c950b7603082dd074a157c1e884cd21590f4616c85890c0a2e8c1d285ed0bc613341b684bf2172436c867855112ae2a9c9d088d0874b01840038605074a42a413280f1097e12ac5d190d717a6432a1d2c061000e17fc30285490ce2079c1d280f100c217b42f185730c0a2e8c2c490a306da12fc84f90a5247e50d42a883fd10c2255c5538a0d100a0bec97888b928f10e960f3806105b209941d289fd00be06ba16ec0610c12181416e83d10a1615241fb83070b3a162439c8fdd1f960b6c2e6c26513f91676030855f800e03c22a4c061000e106a285c0610bfe181428581f1137a276c13286b1215227342c886708a17018400385ff0c0a392c338841b8b2203c21e8cfd500be17ac2f1821b0102079c7e583a580c215cc1328a15127e0c0c97887e511961b8c16d920b102a078a16ec061000e03c42668fd8835f0c1c1fb40618c1218140d782dd074a162c2ce806080db26dc452893880c3157c1d2858b07a2178c175806100da152420d850b0b9a1c744ab8615027a22844c44615874a162c036850b0b9a1c741e8895700c2157c16e86a90c2a190c452461580be18522e6c3d1074a162c2af82eb00c201b42a4841b00be001c30493b70bc628fc4a185cd10f2106430ac1f50c29173651f8007027e22844ba441b92c22aa452481450e3a106a2a4c06d074a162c175850b0e361c6451f450b8abe018400383a50b160bac30493b70836142c51f81f503e23eec20c90968a1707c416c905c80db01841e883a50b160bac2af81af12be291c553814500da2ad438f841b83e23f22036c1af00da2a3c1d2858b154e001c1e882eb0c124edc523895f028a0f9424b8a9b0abe0184032890300be17fc16e86cb0bda17ac2f186e728e21dfc35d850b06c2046409780d480c3001c1e883a50b160bac2af8609276e06bc03685ff05ba1b2c2f585e30ae601844af8a8f148e2a9c17f814502be0f942e687dd0a92125c38f87e915362ad4373850b0efe1aec07a831b02ee2642030c061000e0f441d2858b05d6157c30493b70bd6178c4a189570e3a1734442821b08363eec16c81f3227d17361d2855f0bd6178c445821b1c6101862e688c7000e0f441d2858b05d6157c30493b705ba1aa403085ed0bd6178c46886430c8e239451f8973027e1ff475381f31f75239638e8aa3131204f43fe883b00f5231e2e683a50b16178c463871d0e36228455448c7874a162c17585e3147e1c6452488a186861e022e6c55f06020b7435485732575157e1d2858b07a20b7435481af00c2276c2af81af074a162c30482dd0c0a167698d8731060a47aa2afc55f05d627022afc9d31276)))) (q (q (ReplayFast.packedGroup 6 0x12c22ccc6d70dc21b6c4fd8a1305760a522cac4770b0602cc3a588c30f6d15ce10882130ae1151e030860b000e01f4266c0e5094512fe0ea806100760b0c09981d30106091423f807e897b00b40e184b183aa266a226c60508220fbc242807c874b001c51f813f12e904e6003813901d90d261e981ed069236c46d983b104bd0d260f681c9207e0ee412fca5b0c6e29620f6c9b3136a18d44d041a9808a24bc490890f0c7636dc01b88dc82cf29fc1cd8a5a80db0d240c340618bfe181403680610b22164c2ca8ba302ce06a4040867104be07b453889db00de38fc226882684bf181403085930bfe16440b381a90ce216540408ba300da252c49d87ff1c7e132c44941ed83da181403085930bfe16440b381a90ce22e8c255806d0bda178c027825f208641dc1b684bf1126419c8418629272241b212fc0610996059c0d4860500c22e8c2c8806d03ea271c20383ff20c107b630280610b2617fc2c88167035219c42ca8081174612ac0368e331c7638fc02e844d1c6e209c0f68e43097a151c71e41ed80da01842c8859502ce06a404086050b2617fc3388e3f17461134413951b03da38ec02e8e351c660b2c1d2825f1132083c13f9244889b132c030441b94921a144f1416780c212fc0b342d78d760d0c27e81848353181403085930b12182416b41678c0a01845d185930b1201b4304873903520d6451f406180c2001c2cd8061000e03c430485ff00da001c30285990b1e0e5c1f884a70836418c82690610e7e059c71b8fb707ee0b642a8867114d647ec449441b8836113430480070b1e129c302859907e217fc1cb80610da601b439f816707ee19c484190951c7e3f04449923e889b18142c7859907e217fc03690770cd219c4124873f0bed106e30480070b1e129c302859907e217fc1cb80610da601b420d907b20e612c4532873f080e209a20dc609000e163c25385ff0b32018436983a500da0fec5388a6b14ca1ac484385511f890e962fa806d00c218240038605074a106c2cc858f07e22834253816723ee3eea20dc061074a157a1acc35920ba0b647e443a580da018430486050b1216541d289fd089a1ce416c82db1f910e9603085910b1228542ff860508360e94338441b80c2165449f8591140201b416e89bd0102192c0378e3e85bb080418382dc8353182430287391f75056e1b082e280db106c0ad806d0c8601842ff86050b2e16342c981a914020fc41cb8201137a07dc435441b82b6018400384cd08362802266c06102b6285403686430bda19143258a1127b226f2133cc1f02b9056e030800708361c8c39f87e100da190c39181a900be056c13082650ae6182430284ab0b121654040807d048e07fc1838739099a0fec1338a712576252a266c4cd0b12056c13284cb22ea07847fd47e180da056c13285ed0bc618143f08ba3099a20d41b6915a906b005c8678837202d1f86391873f80c2001c607472380da07cc0ad82650c86018430480070bfe1814100951b0bea276c32289d70e461cfc1cb86d3106a101c3f0915a906b018400386051cde1f861f8858f01e11cfe321951b0c0a2e8c39f8407099a39ba39fc6430402165449d8605174617b439f8143107623a239fce6f099e397a391c06d0c8608040f9951b02b617d44ed826104ca01842b9826907f61c8c2c4859513a624ec1ee92f113961f9446588570e2e0b6c38c89c113ba0cdca5347238c1217fc1cb86d31cc917d603080070e45056e03080070bea056c391c5930b37166c07845f580da018400381f3137a17d420dc599083517d6321820100c2001c50081a9142a1914508824903fe0c4c183844d0b1203c2226c9fd127e28543048605141a1ce40a2871d1fe109a632181f707fe546a0f0c55502c906a62cd808100fa0c540f0416585be28fa0adc06d00c2001c2ff860502b603c40b281670b32163c1fb839707e206a47299101080e39520d4c1f3138d056e0d4815a84cf01740f983fb0bea29c453588390e3a4ea20d4c5890b2218145d1806d0bda178c266836d097e06a439f8a71154e099c88f85531fc5099e1fd854f220506a6885912722620fec2a78a6a82b718145d1815b0352133489341a983521624255806d0c121814266910b229207cc226415b84d2099c0ad45f5802e4efa0adc06d03e616242ca85910c0a2e8c25585ed0bc615cc304836d097e056c89a911f2206113639c805d002e0b2c0f19413277d056e0ad912485bb01f40f0c24703fd056e0ad909f0c4644220adc05d03e6005c1fd952f277e4f2c4a588390f16063c0ae88050fca078c39181e080db17fc302806d0b32166c0ad86690ce209240b285f6835f20243ec815082b701b42cc86050b1e0fc43048595000e129c2ff839700c2166c369815b02ca080441a82650bea4724742903103e215444e9415b80da1664302858f07e218242ca8007094e01840b28201137a07c4226406d80c2001c078806d035e056c03087e1142a0c0c2b9858905ba0e944de81f125e21f9446586e30e2e0baa16eca0d142a182430289fd0e72051438e903280db056c2ff860500da16442c4867105ba0e96304860505ad0b7603087e1035e056c302806d0b12283450a860913fa1ce40a2871d25320e92036c1af02b61f8403688a1048a223c16e81fc911f018450386090bfe1b4c50a85eb00be520444748a180c2) (q (ReplayFast.packedGroup 6 0x289c5068253147d075e0e28db4822b17fc0eb811495e7375c1d88dd895df07146e183b11b89244e6d9936f1b610b9e5798dae822b06443c981570e0e1c2c3548007058a0b0415d82c7053e0d941b5835f01de131435f8913022a2bdc1738a1b13fe29744798787046e2bbc1718a3295df2bd413542e795ee018400380eb01de0e9c30486050a4a2c24171816900be0b9c39c8aef11e228e423892ee95df2c1c16c8aef038a369a173c061010612ac30480070c0a0a5c17385bb023a2b343998da11b3e365c6c48e911b1904564ce899b134226dc473852505fa00d409687c910360454569c2e3133d244e00380ef098a0e9c35480610c1211a42f38507023a244c0ff81fd28120b8c13685691ffe2b345638ad315ee269c4d0839b13592bde019803911e52b4e6d08d9503c23622489c3a712262bdc4ff922315a52bde1d38af71436270c52988f3033a03f40198d8a95ef149401c812d0f92206c5698ad5033a0be41374ad3807236cc6e281c50fa1244e1d38ad28f27055c383870b000e0b1416082bb058e0d941b5835f01de03ac26284cf0d7e35b41d38793161e179c248848b12252b4e4cd89a115ae2b4c5644913874e18142ff866903fe2bdc3048605122618141f780610ad12c3e6b686090c0a035403982e315ee1ce417387328f27246c48c890f000e0e9c4908b0904a61e4a585c5bf0e612c265808b0315e52bde1728af713f6266c4fe89ff00722bbc5798b07038a0a147014b0785b6375257bcaf7133a26844cf8253160b2c0c6eb8dd907623772581d4af076e0ee487f4b019b5e413c1db905295ef2bdc4e08a191466067401c8daf15ff36f41428dac95ef2bdc56e803904a6270c0ce903c95ef2bbc0ce89bf15eb094c579cdc1038a3772577cdbf1b5d2bae35d808295d304f47954ae5933206744dd4adf8736037256ec99d0072286a327cac915ae00e43274ad7933a03f44d64ad593960e6c4e84ad395aa0e6c4d38ad313952b564d689d115a700e40ce8d8a958f14345668ac9158d2b365668a2501f22612567c00702320e9c2ff839312362484491892712522494485837d0736040c7bd4acd81f603f44b84ac99ef63e141dc8d92958f143456f89a114a62af47a181c31b2529364a389550736253a4b4c5c108d7087c05441578e0e1c2c16282c105760b1c0218049091e293435f846b02ae176626783ce873b2154464415780c20124021848f010600b4003836506d60d7c4a280eb02aa055c4cc89e1122a27dc3c382fd158e0eac2e2845b0bb225ac4b4832704620e72563c9f70c1217fc30285bd0b6a17042df85010e6227c4054896b13f21a6438c80d1266a03e48f180750ce23ea20abc1550d76182430281570b7a16d42e085bf0e620fcc05482e501a24cd45618ac703562b02563cfcf13a6077451f415782aa1aec3048605075616dc2e285c308b6176422a873105ca055c561c99d137a4b8c51341578c0a18243988157158326dc4d7896325b2267a0abc1ab1f9e2aa44958157152911ae03080490086123c041802d053e27ec48c899b142a11ac1e7894513be06ac56083ab1416170c0ab8a169583277c50a86090c0a16f42da85bf140a1cc45068a170d0a1c6487b494586d613061af821e88d71e1c48c819113f6167c0168007071a0f142608a01128a160c08e8a0b01fa146c09587cb157a21fc0d5846b08ea277c502949514212af67ac8f6709b23d72526c2c7000e0b040774a21921e06ac48a49bd937e01cc4a04969937601cc49e49458b82046428648e585a616cc16c82db117f05dc8e1876c911f1e2c11c88288fc316b42d98a9e8f67144c29a853b144628b4357c6af055a1bfa27bc0610bca13dc3f084f70b6e179c03085e5012617142de87b3111e001c45f88e5024217d2472c609000e181414c811b0ffe0ae414a833113c61cec16c82db2075223e003888f1ef2231e09088a58236228619893f28f6713dc2de85c50bce01842f280930b6e10e407a80270532229445f88a11dce223c16582210f6627bc08189e0917f08441098f20914b13dc03085e50fc308648c044f78c12001c41c84f70756229445f85bb02fe12a414c87e10506289450f8a27118e40342a8918a918f136c21e91cc8fc320e445f817f09ee0eac3f048bf89ee0eac41c80a90ffe1cfc27b883901521ffc14c82070146090445280850b3e01741418971248a0c8416c82db02f21fbc46c876d14620d0410f48a589ee20de1d5889289ef20e42da85c10b7e028c0548241040e13dc4508837111f1824302873b111d228607a829900ba18243028283144e25c4518924505961c7c0a5873b207513de41c85c10152028c12085bf0b6a182430284f7106e1cea39fc73f1f11224e314911a89ef16d41758893111e3ecc81d84f705b2473c2a88a3e912716d40f0888f1e760b6c27b8a3f0a9e408a41cc2211071223e8a581e11fdd20e641c862911263bec7738f210a02084c4474893907218a410889eb0882466c8a18501111f17d414c828313c120e631483ab1df6084411089eb0882466a41bc333043d209e3048007104d20d6304800709721292413c5310a561292406c429072d1ffe003811b27ea04823f0c6291f111cfe3148f668e47182400384a50b6a129a35dc609000e13cc1d585b7095117d67b385e38c3a3e8a2cdc1f100262032258c02d0066) (ReplayFast.packedGroup 6 0x19f452c4adf924a00e45274add9582123c0528ad7042e2e7a56bc915006623aa560d0e3039641123e8c08b07791c1e48d8add0066123c47741c7944206ac01c803313ca123c475401582ae015c00382bb058e0dac1af8015023a087c327812505ce248c141821313c100560e3870706d60d7c00a821f13f11c1e2f3835f2af5098e5158cf911dd071e02b81250bce055c1af81ab2af60aec00a8a30824b1c1c6e0401580ae055c15d82c7053e0dac1af85ef05ce1c1c0e281c7186a36ec131864f043e084c48a89e1050600543e581248e0f37441328dac8c9f36e456f8dde82af055c02b870d0c9e0b04162899b00ae0aec163852d0a6e012438342e58be21c320abc64f05820b144cd82c7121e015c15d829f06ca0dac38482e502ae1214240848308fe11a402188e7134226cc137852504761f42172c70905820b144cd82bb133a015c03082c706ca0d7c56b8b2b0092123c0418b2d0ee616e42e3875f05ca2b02596c70900c22b5c16382c5165601242478083134e0b044cd890f0576267402b8609000e181437b84ff0a0617042da83cf12c60fcc4d780f9165a0f744d1838d01dd2cb67c78f4504ca3db2595cad70e12193c16082c51336015c03080070bfe0aec163836b0e0e03bc07586e71656020c06a84ff09ea01d41eb839309a12cae4dc85ef134e17fc248848b091e26cc1c983a7134219e44898af315bf09947034ad7858a269c384864f0582266c02b8061000e17fc30282bb058e0dac1af80430bde03bc38386e715be2b4c2e08083091212341f789a307260e9c4d084d112262bcc2508265135e0f746fb4ad391ce010c4d3890f133a001c08c8963014603e40448d6e8e0f243c003811d15ae362c6c782651b39193e16282c7121e0644160899b0576267402b829f06ca0dac1af87071632193c36b8ad3091e123447389b304761e2c56f86e715ae0b8c4cf8253063a0bc4ab14adf9366239c4d389b90cf2087c4cc80a50116300c7604ad3921e2c644ce85ff074e268401a88e709160e4c581825315a5193e32780570e19206e14287659ed613647b747078c9e015c38682c705760b1402b82c11336193c0ab8061010600b4487836b06be1c1c27f85c107ae268401a88e708d6034a383c9a700c2020c30480070c0a0eac37b89ad07ae1dcc2dc89a107e626bc2548ade82af0184041860901263e1c0ab464f805a0b14163890f000e17fc15d852d0a6e14cc08e8ad713420ea4940864f07660edc7bf4157921e267403080070106024c2e285bd1372046456689ad0dc201e67bc8f5104ca3ec202bc0610c12001c30282c505760b1c1b2835f0e161c1c03c881b0eca015c4ce890f02ae2c6404185b70b8a16f44d784a90232258c56689ad0dc23de47cc88e5092e267c4d482e50d7e1cc258cc48509021d3647384bd806a26820abc2c5058e015c487881b00f2055c383870b00c20aec3a6808308d2121425e84810a4a26823a6c90f133a001c2e285bd02322b344d686e11b3d12f602b82c511ce0b1c487807902ae0a7c1b2836b090611fc4d9823b0fa209be4d189b311ce17fc302807f132e19b403486491ad1015e40d807902ae1c1c38586a900c2001c16282c105760b1c14f836b06be12f458c84690bce1214240848304de2bdc02b874d1246046407784c50a0e08640c34b2595ee23bc50d8a2b046e149431c8db7033a26fc3e8d2c500be07f23a6c2e701ea2c7c2878a1b14560e6431c87d080af12142408af705ce17fc23f83930906179c0039529023a1d344918261159a062404f8b1f144a28ac4f0851b0cf6015a58fc2870506374a58cc061000e020c2e285bd02322c6448d890b12522c760818b169633018404185bd0b8a2b3458b892300662b7447783d708b6034a491c9231b312c5e3c987971247362c0e28d8c8f2704543c98f3f0f93072c7af479383861e4a25ec061000e27ec48c87c9010617142de8119163e282c3708f671ea212f46cf47c9890a12042418af713fe1f24508481b80f2055c383870b058a0aec163835f162e206c0308609000e020c04985b70b8a16f44998a31023212a45668a9f12460f5c55e8a6100720b9c1428d9e924717144ca836b06be116c10f80d313f224140d58087006635d240dc35f05760b14383815700f22c5c2f384850902120c1378af70f0629845578a310f9318e43cb474d9b7a36b44898285143509be03c847f090a11a4163874d1245015e57b812d0f921f3440d867304de015c50d91e91455015e57b879715de071447989e5187a0c9402b4b17a94a26e2587c4a10da52bfe527848f11ed1e4e0e482852121045681e81c30396429a03cc00705820b1c1b2836b0f26045446e892508e21d344918aff122207f403c80ea960300dc4904aff858e04543c9892511ba11c43a68923058a243c16089190576246c0ab87070e1618242ff819d161e1b4c92d83a7124200dc57f8b00961f0b1c1608007161d1d3616382c5121e0b0448c82bb12361aa4003874d161f1afc077474d91ba08dc0c9829f06ca0dac498878705fa160c1ec891103fe07f4321805f0e9a232446687a7248e02cc1928085252624521ecc3f50bfe18140f3819d00d2192c03f86711c7d045608a879302ae1c2c00385ff0c0a0b04163836506d603bc26786bf07b2121c246866903fe01fc5904b07943e28141298a3895eb))) (q (ReplayFast.packedGroup 6 0x1c2c264939497b716f45ed4bff8d4a129c252855b09d2020a5fec05302da136c9354bfb813a2fe25fac265002607c49854bf3856a0a541ae827497df092c0664be590ea23525f1c015051e1bd25edc393250211fc1b64bd597aa0ec49eb4bd5a6b240125e9c12f179b0124021848f079d2efe94680ee977b0d9c1b5827497774ffc0764bb786c6129a5dac52f01d92ece1d5952901252ea635084c509492c561a18b14967b16ac59e4afb8b562bea5d2c87d064216b407d87c70fd205da5d0c10f031122b698b806511592e763c3832127d92e6e03f8168851b0a8c0d5828c973311ec59d411788da045a4b2c63712ca1d025cad271006e18e4a304b918b66024434291ca97170b0c0e84add859a02441958adc97130fc46504b83806a0a94292812a96fb0ea4232477f86821dfa5b8c6291fb92dbe33495250cd92dae2fd84a696c353ac98486ec86af1ee43d387cb11020d5c09542c5858a01aa5adc6a1098a4b7a23ac7850cf611d494d4b59831e161c68086e296af0934a5848878a3a0df44434b53862e4eea421c635108615325a7c2ad0e052d360888184969314cc5a3465b8cb61a6a5a3c6bf0e292d1619081789687197434d4b3d8db61db2388c6bf0e211bae3758e2103ea3f0259dc087167308b405a4ae195c22ce45bd857516f92ce62bb857d17052b862c085850af63092357c0f9054a04aa28fc51f0d5d11c60c6847101122b82592c4970b425582570c5b125b5210609e85ad168d0b1e163853b24810eee570884107752c7e0878b158b8e06122c8c5911623121c041400d89160032580c53b058e1c4257dc6e10ed92b0e5618afb162a040c5884afb81f203ec5f74ac3972a2bec07e8b9092d311d434641178b52045a438c6e726cd1bb623e86ec90c3218483681f51c7121860f981f11cd1211607d812a8e1b11ec155941e8cdf0fd4325837d0cde0e4473147098d4a13d4254446b86ce07421ebd1f11d9d0256a018611108a025457841e5a43e0a5ca8b4125887a084c91340578a9e0b6c91e849d10c22014438939303c9005615d860900ae005409285e50b8616f437b870c85cb09945054125802a018409281578a6e1204041412585820aec09289fb058e246c00a815700c2001c162829f06ca0dac0248691010611a424284831649049600a815700ae01842ff82c505820aec163846b01061214240848308fe0b943838393039e049450883d70c7227fa1ebcdcb128a06ac4ef412585ce01840038125050603bc49184d109fa04720e7caf7160223720e3cb1f05cd00560ab8061000e0aec1638015038e073c4b482e707ae020c384852d163e047449143d7838e055c4b482e7039e005402b82c105760b1c2f28b2d07ae248c1d38283024a371448c922301f217044b64969839e00540ab805700c20b1416082bb058e0dac02180490a6e4cfc0418699165a0d941b5835f12d2087c0688ac31232281450889df0cfa06ac7b180f901fa25b42e08a0a9587087c5618b39167606ac10b8ec704ca3b5a59dc0610bfe18144f98ae513d619e40ff807713f219a43b9875e96734adc30480070c0a06ac51089f30cf227e43b985bf0b720fcc4f884a91f752b0e3fd904520ae0a0c7a647fb8ff607148ec826522711fee3fd90f2839f005402b82c105760dac1af89fb143e073c59a8a2b043e278433e90f3208a1fee13290aa839f0b1c15d8a1f0582071c00a815700ae0184162829f06ca0dac1af8ac30086012429b933f01062cd4515821f13c2073c0e289690cfa1fea4b4c36b06be087c30489690152171c37b4b3586d61a62561c2bb058227ec0e380570c3a17ba44ecac3273e367a400c2390462275a0e7c9fb1456278411c82cd113622743f28801039e06744df81fd00ee017c4de8a1d05f616149784b3393d629f433d8a8295eb18141f98a7b15ea3b72367c0070d9d2cb600381190b820472561cb1f05123782510ca1f035627aa44cca211235071e00a815700ae0184163802d08d6020c0e3889911ba00dc1eb892091330054030846b0106071c016815700ae2bdc1ebc70d07ae12c627f83aa88d7001c1608690838f0dac00a802d01a60b1415d82c706ca0d7c0e3891b08d6171c59641c786d6005401680d3038e25a40ab823901aa12c402b80610c12001c30282c505760a7c1b2835f03222ccc2e385bb01320b8c1f984a90e761d7c5978899158629ec54a89f1155219f45ad4ac39f9e070c7dd489980be28c44f08a2f15860cb444c4b3386d60d7c2354b2f85e20bf452341c786d6005401680d302ae015c16381c7165e00e434c8a58965f0dac34c892c965b182400386050b8216ec04c82e307e612a44958a210e763f3a258c02d002a055c02b806105820b1c1b58919096200e447689ff01a614dc0e3808295bb4b5c0bd496986d60d7c4b441c78a6e1c345f083d6802b071c16382c50e0e17c40ab805700c217fc30282c1002a281459683a713fe2b74248848b14220fbc1c98a010c7237a46f68df306fa488c1ee8a07281e283256ec2c705820b143838015057627ec0ab836b06be2b72596c2c705820b143838015057627ec0ab836b06be123c56ec21f11da28144ef80a50356022c6ba47078086123c02441c7858e0aec16281570e0e0dac1af821f038e2b0456e8adf16562454490867d006e24b424888dc965700e457b89e50922) (q (ReplayFast.packedGroup 6 0x1b1439c931b01061c143c646c5941e1c8451a837706f229041a185c70c7a183c3a7866b0d8a1a7c365861905820c140358243049e2dee0528186958b00dc3504a4181b6162c9294a0f8d3e183c3a786cb0e4218f43358489146a0dd41bc8b35001218641608a0f14822b1439c87330b720cf45d34ac586620a4a507c4890c7a1d3c34f8121141e2b143994a0f867a1ba45078782966b14b457680db0dce4cc2576c58b0b6a020a520c69f0c1e1d3c3658a3514820de41ba850d0a5a311c37380da948329045764b058a6e0f3a576ca3506f20ddc3908aed0b1615a2576c7210c7a183c3a7866b09121864a8f8ac5860a28a2520c7210c7a183c3a7866b09121a7c36586190582179452086f70e252afe26e828914492aee7518ec71d1e03fc764489f913e2b1455d8091157d049674b8e9b1d1e049474a4ac98afe12d495a8744946b1c8431e860f0e9e19ac244869f0d9618340308a3501b6290404187051f3929062f28c6a946b183c34f863d0c1a0184390874f0cd6186451a8733060a290252fd0dd107246a2520c489145128d634f863d0c1e1c843a7866b09121b2c2dc80830e0a3c9434c48b78b1616dc45b470f9f123e4421f8e9c8d7b1b8435e870e9453056c34c4a0f8c7a1d3c34f8a0f0b721ccc182924a941f179406d87732801282601c8be51bd207146e140318062149c501d2e50251279e70581f51d7d1ade16c82650d6e48224c5c611082a500c4c589c893ab055c1d449c9872e0e4c240836c938b541c7ac475181724f0a0a7c23f029d10ce3a787510865126602a8498936304bc02249ab81464ce405249a591aa21d4272411f830e047a387c6e10e1d252623d88308eb30e6c0448efa888f0e6c23684468eab0e6c564465f88f6194e2d58c5a8c0f181c329857f0b022dfa329c60716f6161c61346078afa160c2c28b848c0711cc23b8aec8b2f0264a5b41599292234452f401f98ca007c175865302b116360c987a882b32cd438a401f82b20ddc1b98597189e197c1bc837518ca0f3c63085930eaa272400f80830b1a1d643a8869b1f7a093c50789b113aa011c0ce8be4803f3194630815906ea0dcc1e78a3518ca2724354815906ee0dcc2cb83790b261d5463089c506ea279c3018277003e26943038912934b167c1b98375134a186c6f149a586e60dd40e583b71356269468f8d230ee1007e6f4906522ae4534007801f00ba1e7440b825905b23fda301c15906ee0dcc2cb837918ca164c3aa8c6106ea180c85989cf8c5245324e4c15906e60de463285930012313c32c80ee8b271afc2c984d08b2f165c62f475598ca31844e2815906ea0dcc1e78c4f0cbe1d544e48699049e011c629465f8492197c34d49c98eaa27240ce8a0906fa280a4e4c9cf06fa27223aac9ab06fa2692303c37306ea0edc1dc905e8c07319458287550106271462781590c060de41bb8a410ade28a2301c6070c0631ac39d85b50dee31a2635c77318d32cd43894755938a313c0ac858d145229043aa869494830de41b9837506ee3ef41d880dc9453283c520825314512c160ac89c506ea0dcc63283cf13ce28d6633804693cf0dcc1ba8b04938b05641ba837318ca0f3c51a86990492090c4e281dd13cd319e12793c098cb05640048c4f0d21318e34e8c5298c3093434c4c5b8f0a4a6a0acc159189f0c44627415982b200540038691168e316a62fc65d085931760c6877098b7001c07883170d321a5432e92b32779316650b8a0512da277c5c8c32b17212b4e0ce8c528e9b048c3a68ad298af09340e94c5592ce539c474440b88da1e142d7840a98a72f9448983b9076641aa5f2cdb120ca072481f4b139ac2359c0e28d62910f1e1484448558a3a1494589477188e615f4443440b8afa1474440885508151d761d88d908d67411c6e881cb21c91a7632d8ac11b9d196e0e181c51bfd111644186b282b3196c22286a30d320d9c1b5869d0e2a17ac0ac87628d3b1114329c74f0d29111632d86530d3a111434c470f86521dc235ecbe509c511161b3836b0889194e35e870f02b3194c0ac470f8d360d9c3ae46bd8d7a314a35cce6d03e638ea32dc65b166a1c3c35c8c538c1a194c34a4c518f0a0c8ca2993aa84d70674135465b8d7a196c1b5870e989f0b043608274989b0cbc3b64c4b87de15940ab4c498bce17c42844c3f8912020a30cc69f0c1e4772082c5b70b7602a206dc69f0c7a0412031d4670a0a1a94a4180db00c61c9c30c8c3e961f113c39b48ad8952129c27984bb01051a8611988ac8827104c20684550316550404145218d421cb458741db8a42076a622c3c10105310e240848f0145310622883ee987f536ca634bdb853a2f6c1d34bfb80c20ea4a94946b01052d3e2428bfa923f18ec2918b4f123e4c3a61ec4e7010530ee2da856c986f0ec461acbd51bba03fc6cc4c339afa35bc6bb80ff1ae1000600082db274d30c61ea80d3185b122c33641e587561cdc0f24ad98b762b642b5856f013e162c1f74c29847a07fca0481fc95b316ec9fb482589f212a42528589875654a42db858929b6020a170c2f104a62b6441282e0984b0a9407e81289843160403282ff24c9307e09f815c981f08cc2c388ac832b0ccc0ca427b860a09ea605c72924f930262db847f0105175e35885d72629231629988c4980f54447e64c0386ba0d9c10e470b8d3e) (ReplayFast.packedGroup 6 0x145c54243b5a4fa005430286090e661bdc198814d000e0a4c08d86d70d520eb41d485ff0726181430487330e2e1c842028477088e145c54d89d10c96453c1da916688ef29d4538943b11a6230c42b94271295111e1fc857d0b060efc0728a8e880b17fc1d6839312ce26444c2899512f6192c28b85ab1a521d121fcc473031a1f845a589dd156a192c3a243af875a0ea41d7851710c227421dfc5830b0a257a160c97b14ea268c50089c7031a1f8419782a90462221a053c6d7014e0ea42ff8397000e1a7c252806100121aa438b83bf05821dcc3ba86e90da21b2c15a8c0b0e560a4c08d86010262038c0418ae108d20fe452888f314a6296c52b81930f121e921fccbd50d6a0e961d28145027a2622160c3a9058211dc3298a85130229943018a930a2e16b462684051696235c34a848307f2216c2238a768ca70df428e84af12f6299c47a8a75031a197a23bd1c107624622202c47306fa2a1447c898115162a4c28b81930b5a313432988d7080a19cc49b43bfa83a4542160ca4b14a223cc4bb8a5314c215f40c984770b5a145462d40a78752001c34f84a500c2002409082c10dee1bd43b987750e0a020c05383bf143625dc52981031f3e18747b140a7802a001c0908c570906011c16380a6877f11a400a85ff072e002424986c1077e080403e831300d609140238deb1be230dc6fd43bf802a17fc1cb869f00fe0efc3508045008e038c0e986d306ce4ef2360c02d03aa0b1c0e78b19121d1a860ea89130d3a09ba1dfc0150c1e0b1c1df8047044e074a307c00701d90efe03f8015000e1c5c16380f1008e1b0413981d30c0e08fc17183bf11d223e448188f511c201bc33743bf877e183c49d8b5d127a256c4af89350c8e01a404385948c1f1a840a189c112ce04f471643bf94e2271c607894a858317fc35482c103aa00b402282c324de315c0e986d1044e0914071860f077e29944e388f5129611ec2c086a0877f11cc1df89cd11f22544362c5850d410efe239837d0afa147425a886f10da4b2c36a83bf0c7a02dc0a18069127518f647f8635120118be3c587891555183e52589c314a223cc4bb894714a629642c085ad0a2a19245a842c1800e04841d485ff008e0b0493786d1057e038c92087f70a260804205860f0c32286c4bb8b1d14a518662ff83970a921ad42c2847306fa273456288f88c1f001c090897b14ce2c7450e454998a615240e581c3216515265398de8881726844d189a912c6239c4d689b51272265c23985ad0f123082160c047000e04842ff8397058226844d189a911ce2b0c487837d006a3642160c007024218ba0bac60508ca34ec11240a7808e001c0908acf14aa1d32004c6c502ea0924a8e800880531dbca1d85ab130900260ba86190d8a092434f860f0e9e1b2c160830d00d6260c13d833500524f0400440298d8a00a40ba40098d3e1d3c31e86190d8a0c3430786cb058205d4124806b12de029c0048983066e198432181d30a92183420581fc946b07f42a4840b9346269c4d489a11372017c20549838c7a1d3c34f8a3492df0d041998732814f029c0de869f0c1e1d3c36586190d8a0c340ba86611482001c1fb83a7008e01f407181cf023229a4296896f0a1e1c8c286496f800e046436281750cc2183c1c78619061a1a7c3a786cb05820924035863d0eea248c39982cb130629cc4b78a1b01f22482539caef122529a60038119037a011c5678a55959a17b2520c60f0d3e002492b499395763b3a4c3c5bb2549162e39c85b90e6515260c6819315a10f461988294824b305409241758e9e18f430786690c321b14186869f0d960b040ba87131ee24ca42f2858b0a9210741e887828bd70d0c05445498c321a7c307874f0d960b0436288330be217ac2a4842f066e06922a4c6c50d3e183c3a792df0a9118be0e785ed038e2b3448d45ed839e248a2c5c69f0e9e1b1431e87330bda1a7c30c860f0e9e1b2c16086c50c7a19a40ba8f710e2617ac2f2873301b6214c20e92df0ad105d63a7863d0c1e19a430c86c5061a1a7c3658705130e18bc0ba86190d3e183c3a786cb05821b1431e86690e0a261c317830d00d61dd439980db0ac616d42c54987881e106404185650ee6036a4c1cded1bfe369ca2c8d7e8c5f1a7c307874f0d9618f433480090c5e1ce4399931b22fe16e437384a292fb256c5268947127a253c33e8639232125e60438f1692a7289c511894d8aea1e92468c16b09a62b34081891a9063258449e8b91129d18be2f686c480131864362830d0d3e183c3a786cb0c7a0ddc1ba837306f220c42a4800909a6162c2f6c3610299162e160869f00d609ec19b80db0dee1c4c2f5862e8a9318f439c87330b7215a42f6858b0a9120c65828487255d002636280090ed70cd40a641598b66471c3b540098d3e1d3c30c860f0d961b141bc800906ea0c3432186a90e2e0b8c9258361066e07f406d805f02b249d421180ed166a1bdc937415986f200241ba8979130e06342968c470232038c0ac883115222adc53987850b661dc2418c8d112a620c44a649799306264c4be8979106314741be8ac88e8b1e1c23985831062230c3a24987930e29a454e8a8714aa2a840c685b30f0e1dc24a4c1930a2e252251ac7330eea283e34c85f10e251b1634f860f0e9e1b2c31e87210cd6122451a837706f2283c52085c70686)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x313c4b68061000e1c5c39685b7181225d4041897b06460bc424184850eda263447188d311b608ec0c99233248e0584155893501ca242a053c0af058249f400a86090dee01843058007014e0ce4149811b0a7610142db80830216128c00384770235101630486f70582029c19c86050e760da618582e28217114411040a7a4fa0b0400a86090dee001c053835d0ea6180a053c6090dee492c053927d058202bc36b80610c12001c2ff86050e7616dc0ab83a90216020c6048483090a0e4c05082252942164c23a80af0c0a182439d85b700c2020c2418469181249f40ab82c1002a1bdc36b80070e2e1c543a7836901ea046c148806b048a12fc9de8405153e292455789dd14ea2a4c4b085150f162102202c3d9080a28ec09e8950880b172c5a58515080a294a2e5c5810afa252a23ac7e1031a267c4dc89ad133226844d489b313460c8428b857d08e90da62428483002a175436081d303fe011c137410b989e001c34840a7815e0b0493e810b015e49f403086050c121bdc00a836901ea0a4c198873b0b6e055c1d4831b0baa06f416087e1031a313c36b85ff0e2e172c2f8847f090a1c545a38393008e1d3c05385d703fe1e146268663119e19ec2d745cba4fa018430286090e7616dc62780070e890da693e80af0c121bdc03086050d6a172c05084850f7a1c141b480828f7b02bc35a927d0582172c0508485189e182437b8061000e1d8c92595230b6e1d1634880828d6b02bc93e86090dee018430283a902ae0da62db83688b9749f416080af021606f43f0818d189e005436b80610c0a1c5c11285cb07e205d43968c4b0be212140238715168e175c3c2832f189a029c46c88cf0fde16bca73867b11fd175e2ff839314ea298454985cf86fa15222e5c0af0c121bdc30283e706d3492c39d410b8906007a057c2c10c121bdc30280af017f30ac39d40afa4fa0b0462786090dee1b5c00387170e5a02fc18d835d06c20a4419c80a9015e25d44c2899512fe25b44b585ab0d0a042c4b1822b18a2245c648410b802a074a057c01503a61f840c68c4f02162a7c5248a83142e26e44fc82f1055208ac04883692756491c1ad87e9108e1ef45a2817b027a03ec4b08933254e0b1c072805f005a2a4c0578905007a2d4c530889114e90da663e86231929042e0c68785189a236446787ef021616bc048868506d23b0476a8ee513fa267c13081bf04ba20a22d7c9df1332172c11c823113e60b544dd436981221a145a282d91dc9042e51c8a05134e27ac11593aa817f0b04396927d189e005430486f70dae1c5c14980f50b5e02fc0c687e102160da43c2832f189a236446787ef02f60214110883118b20c5c03582270b962e4451c93ab134d172e4f193ab13310da65248a1712c226e419082f1062e0aa42e582d506d227740ee89f88b972a0c0c68aaf111e1fa40bd8085012208844fc410ba4fa182437b8015052618040ea40bfa4fa0b0462780150c121bdc36b80070e2e25d44c28995126a25fc4b683230b560c5c3b6806b119e02fc4b18245047e259c0ee896a817f089c3c283232756064c05f810b11c6093c4c645af800e182437b927d002a0a4c08d82c1189e055407884778a7600545a34401802a1c52160d27d002a182437b86d700c2001c30287170e661cc4198829301ea046c29d82c118120eac20094270bae11dc2e585af14ba2a6c4c88a810a2e0e6c4d28c4c8b9724d44aa8477149a251c6268517134911de2e584768b5f100403086050c121cc493e80070dee005439983310526046c29d82c118120eac36b87170b0e175c35a84778b9e16ac2d7847714a51ad693e86050c121ccc39886f70662001c00a8293023614ec160806118120eac2eb8587031e10043c280f50dae1c5c32f8c4d11a6230c5e888568cbf26144bf844712ed175e00a86090bfe121c17183050e2a2c141c686d28803018430286090e6249f400386f7002a1ccc1988293023614ec1608c09075603d436b8a9f132a2ad454185ad031a1e1c171814d06ce0bbc182830913ba285c4b08587088e2984243840113720aa40ce865f0bae2a4c1c68b048cbf190c323938b155d111e28b839b08da4c0c41742c18c121bdc302873306621fc416043d98fc20cbc45f42c1858217fc302927d002a182439987310dee0cc40a68671000e0a4c08d853b00c209ec10f865f088e194c2db808302ae54a424283d88d4319243258aac87b317fc1c981d3008e198c1fc867b14ea0f6450b43f987f227a2331c9b314b2275c5698a108ca72ccc6a986850cfa2aba23bca7912fe2a0c28b8b4a87b326e44ee8ab507b224121fcc99913be26ec47583d913ed0ed678e8e17080e3bba160c60524fa005430487330dee0cc40038293023614ec16087150bfe133c1cb42c18e2e49f430286090e661bdc1988015052605341da82c1000e046c29d82e30bfe1814338830901021804a6383d3138629744a3806f0c963a0a160c0150c1217fc302837112f6271c538830108ee1aa4331925905810ed693e86090dee0054302873306620a4c36b87170ca61aa41da83f908ee25ea1fcc14d05c61aa41d683a90bfe0e4c302867106ce0c240e98081077e0ebc1fc860118c6258a32fc653000e2ea2329c60524fa005430487330dee0cc400386038526519408d444780c2181434d93890bce0fbc2b444058a3a) (q (ReplayFast.packedGroup 6 0x46ec95f84050c52460a046c0a700f21814304873b02ba001c030860b011a13dc25141a1875214e4202408d8e2e029c057860900f20574302873b034202347ed41a1834213dc8248fdb001e0b646e98a190c020a620d0c0610c16001c251419f800e18242528f0882bb01e405780a70e2e05740cf82d91432292412c8299065e204c07a87ff02b220148249559002e43bc4c590ba833f17fc7e38013002e38bc90f8ffc82bb02bc0538717011a3f1c7ed815d012e08441ec8f3b0ffe27e20aec6050c121cec053800700f212948118fdb0a7e02bc3f087171d6243ec806815d168a1fbc46c8c4d14620a643ff89f9042640d20aeca492a260f62046c7e105b2016450c8a4904b20a641978c4d102e03d43ff88d90f3a278c3f7808d02f501e605787e1014e1824302871700f20574399819f1462289462688d511b2236c46788ab0fde286447288d101ce27ec178832f0f0a063416c94f9010a068414f82c32526491c10585ae8343039c4fd85350e2228b428c82ad1f8e099437f419f8c0a18240ae873b0a7e1ccc03c84ab015e029c0038717053203d43ff811b057214d414a871106360d741b0819f0342056616c8a4913c6084c108815883431cf482482d90d6e43e43a790ef03fe07cc4e0419f8fc206341ec8177153e27e45248ab30fda1fa43c48519115621d4271849d10ce206412a82f1055a20a437f820904ca41220aec0a7000e231c1658079015e1f840538717053228c462688d90fde02fc0ae94f91fb6065602a87c482bb01e40538299015e289446880e713f614d40ae904904ca43e426284cf21ba03fc85d415d815e05b40538299144a2344518832f0fc2063438b80590c464914103820902b9058612e8261110d057614c8259203a204c402815d133a0b0c92081e3007606840508ec282bb0aa40cf88871d860bbc17d82f9014226fc4de80e0817f1f8414c8a31189a23643f7832f1ece05ec042821102c2278203cc0af0fc20634053800704ee0c9c090815d153e040c7b38ca91ea209e40ca830713ba07a419181ef00f220a41ad8a170fd21f3c05f821102f50c8e7a881f303d232a438b86a906462ad418093e90e8d0c1e7b38307029a0d7c1b0833303fa27e40d5821113723a7423081d086473d44185874f05c63e9c1b081f326bd06561bd8a4882bb12ac3f086090c0a1c5c62688d311aa48cc455815d1ece3d441ec819504f223943998a3d0e7a1adc7d886bf148a146437f415d895603e40818283125241240738a0b04ca098487c84c5099e03941c390bb12aa03fca08858502b9065616587e1189a23643f788d50f96236c3c28327031a3d9c7a883d902f609e402c80850422008c05f816113be01e41309247099e07a47c0942503bd05861998c0305c502fe18280e705c60ccc4f7887d122902be0538717130a265405f829912e20ca457d88d50f9602bc485851b184902be0538995015e260405f840308ee261438b829912e20ca457d88db0dc21e1430486050a6a039c4b682a1032a0a0c19190491a0a43141328261080a0584923873101b6089c0f4830b2739065614c89710542329c7b38f5104c2491c10481e9037e25ac4b3896305860652191c985053225c4370828309b641241918265098a058223bc2cb130a1c5c14c897106522bec46c86e10f0a16ac0038d171ef22b34485853508ea446c26d84d7064652849cc81411fde44a429f872d08d23ee4609899088eb42bc03095290756020c27b84552251100e4c28717132a029c05f829912e20ca457d88db0dc202bc4c087850c12001c302873312ea100c566890b01ce25b417882a104a6345c857905b248e089c0f481bf12ce258c16a8b8b0076263411d88e2880b018433f4403800e25d47bc837b85b23cea05fc0af130226543c289850b56029c30480070c0a1c5c07a87ff0242046c4b58277057214d419683d10e661cec4ba87110a7e263c36d8519167a235446d88ab10ea138c05f90af0426450a05fc49d10ce206412a82ad05e21bfc6718265248e082482440af932a26140538609000e181425584a5017e02bc39d8989092e0c8c452829886472614003812112e21b8489982c1a1ba0a0c7cc40bf932a26140538609000e181438b8733132202fc00a83d1024225c419486e115f6234c46a88c30f960b0435486b124b225b2160c3d112e2264428a84ab0c1217fc0b086d310ae24d40718c25121502fe4c884ab130a182400385ff0d96263c35586db017e0584450812082c3451c87c82991f620a0c4b840bf800e046c4858299159a3ec2057c007130a14544ca87850b56029c38b872d12ea0c8c057898f0db62cf446988d511b248cc43488ab0f96147c4b680bf0236242c14c8acd056604a205fc31100c20afc0718275126a1aa43a7818f05ea16043d492f1096a11a402f840306f610dc4bd40af932a001c4c280a7015e1b844b8829924de046a057cc4f12da001c3968975014e02bc090897104a63de4566926f121502be003872d12ea00540538299052a1ffc08d835d06c225ac580874f03fe07744b340a78c12001c38b86d70dee49f41608c4f015e029c4c289950b561e140b089810a2a02fc396897506461db446c86910b6e0184604808312f611a4242857d0b1a238a05fc6090c0a02fa0b0c0a7132a26142d580af058249f430486f70dae181405f85330f0a) (ReplayFast.packedGroup 6 0x1e438b8299144a097454c82310e52029c16082d905c90b0638b820b04ba2a6403c82310e52029c7bc86271ea9029e51e8a9b05ee0a6451289850c1217fc07c892916021aa416080a7150a1b4c2bf80e30e922554465813d11bd0b064c28299144a0a0c143815d1fb508c614c8a25147a261454a8231069a0be212ec299144a09f41058a3d130a01e4160825d0e522a54118834d82960f7a12ec6f90532289451e86090bfe2a6c1a68a0b0d9a094c356825c869b2a6c4c28299144a03e449486f9147a18242ff80e706462a1436589550d5604f41ef8fec85831be413e820b147a261403c82f90e520d34160832315d22552160ca9b0df218242ff82c114150d3614c8a25147a26141298a0b0646255409e82e4864718242ff830f259a09d217cc299144a28f44c28a950462052c172cf29050a3cea13ec985041628f4190860906be0dac1b28015153209f449482e514160ad415e8a25159a1bd44d6830705f20bd4179895513a207f40398043162d0c1e115821f13dd0be63c4879302e50b9613e8929002a2a643c4836b06be26141058a3d06420bc41728299056e1b5c4d6821f13de08ac36386370c762a5ca588a5285cb096c13e8929002a2a641058a3d00f218242ff8a25159a1bd412982310e522a6c160c6cd1dbd09f600a8a99041628f403c86090bfe0ae415f8a250dea282c12982310e522a6c36686ad1eee09768568289228d08c651e8985152a052c7f78f2b05123f2a105c0790e562a6c12e820b05ca2b344948231002a0afc13e423184ba01e43958a9b04160b9456689290d52496450586ad0cb22a62105c98500f20cdc3978a95060e169c3958a9b0af21c5c1188a99002a0a4c512832727c2282c17e82a1041508c612e898500f20cdc3978a95060e169c3958a9b0af21c5c17c8a25159a0c9c15389290462082c17e83031416038c4aa420b8f0e06343a488c1119a1fa49238179044e021410582c084631e1c0c682bf0586282c4d682fd0e92230446687e9248e05e41158231010a27bc1a789d085f31cac54d8787066e063414c85d505260adc36b827b043e0a7c15c89ad141627bc49482fd065608ac94f873485cb0a642ea86e904f609f654c86ad141509764c28079066e1cbc54a83070e562a6c13e82e5144a1aa412e82f8860f04fc171830912a90be619385a70af21c5c0bb87eb0fda230c4108749069a4cec14542e580f2261413e8a2504ba0cdc17c8f77000e3d543958a9b00c2096c3568a990d222ecc3148f6a84fb1cbc54a872b153615e419b818d0c1217fc38b82990baa0a4c374827b043e0a7c54c8a0b0d9a27bc35682fd06560c8c7b2425d864e09dc3978a950e562a6c2bc8337031a1c5c12e827d04f20b941838a0b05fa0c8c13286231e990c8e3c387491f562334109924713de089c10f43078c12496400a82bf057a1bd454c8929135a3d440e2803085cb169c54d857905ca0be69f08a0a85cb1aa454d8787031a18242ff825b05fa1b343a48015118223343f4924702f6089c1048085058301ac60189ee84fb18240308f670dea005413e87051766271213ecf3f1eca4964172425d800e182439784a90e562a6c16582851e7e3d7412e8f6504ca4824505881724b2485c00a849b0d562a6212ec0070c121cbc2548f5d1e7e1cac16580610bfe097412d86d30d9a14cc5d9904a84bb095c40b8813242e201424d952d095600247b0425993f21b6c4fa425594921b6c5224079a67601e20a8c6db0dbe28c205fcab30dc228b2057c3a90a6e1012053c6a90d7e1b0c0728a9b1416255415082fd103a215a046c0070262046a03cc0af0fc2029c003871700f242bc04681211ef22b3405f810304fa24a454f8c4d11aa22ac0a884751125056682d85ff002e004c88691f91cb505462ff85130a6a14e429d83a92502294c54c911b221a0ec438040bf80f2029c7f780a7015e01e4046800702423de405f87e10e2e28c462688d511562894468860902da3b9c0a88941027e289c39681a1145e446c2c384db09ae2d2c89984690ab205020a8c0610612038c0b482e313f60d7c19987b308c2490205fca2511a2182400386050e7628640d0911b09b644cc2528fef027a03944a0408d814e01e430480070c0a0a6408d82b907a21cec003811b0342461488d4079815e029c0038079011a056446382cb000e182425287e10e2e0a6405f8a31144628944688c4d11b21fbc0a894f904aa136c24b8a27034206548624255832a43720a8c7e10e2e0a645188c4d11a648cc4618a251446001c30484a51e1201641658717092e0964513881710261cb43ec8805145e05442bf83030dc644ec9784159800e182403c84a5015e029c03085ff04ee048416085f501f2040c141892902b203fc0b690bb1db20e5c94083f5090e14e499e808321a2159422c85c882b3029c00382770242225a046c0070c1201e405787e1014e17fc30287170e76023413b83270242225c0ae8f511ece056416c8059040e28f45248a3b0a2a313446a887509ca00ac12a936d0026005c70f921f1f0109567b380610c16001c251819f89ee3e420aec10305b228f2046c6050c121ccc39e8079014e17fc0ae819f011a41f412e8255101e220c17c91b50e9e46ec5fa93cd1ce220348ae42f9a0fa3cd480c425d82ba029c04690d120fa01e430286090e76001c2ff825b04ca))) (q (ReplayFast.packedGroup 6 0x39c36684d1081a27241f742f580f21cbc394800702420cf408d82b9052a1ba407a933b0126023424a94a129060bd41c38403126a257c2d6895d09c62194453947701ce24fa201c00701ca046a1c3c51901ca257217ac0f52a5211a41c382f5080616b409e832102ee1fb443a84e30ba653f2201c18f08d2263c4c887890a32161cab085a912fe11fc2418481090a08944bd898d12ee238c04286450c6a019c67c4387831e25cc5228a470b5a1e2428c85872ac108762ff860508fe120c33440a7810e3052049c08d0c12001c0538121043a0e1c1d480930a76156437a83d10c4e182429d86f5000e15641d483d10bea17fc29a92810c12001c2ac86292316454c3e9911a87a32af420290c509b64372049c3870752001c0538121011a01e403086090c0a020c04987730b721ddc25482ed048202a41e88abd0806101626e84df2179100e2028a5e87a3018403c809301061ddc12080a90c0a16e417680070c1212a43b983870752029c090808d07a2067c27b8a5f09b6460a1e8c0070c1201e403080830b7212a404983870752029c090808d07b225c41e88a1e87b30a14144876487a3018403c809301061ddc12080a90c0a16e417680070c1212a41c383a9014e04840468edd050a286c4f083d10736024455f8ef2870f087400380a70242023403c80610c0a14e41ec8bb30106024c3b985b90eee0bb412080a9070e25c450f89e101220ef41e88403157e137c779440389ee3c121c3c403020625fc76e8283050e0e1c202c4db2189100e55e881b0be90f4603080830126287c4b887770482278405480910583084c74d4241843e088412080a2843b0234053800700f20184304821d002a0b043b980830e0a23145df42c1802a082c00381210c1217fc3c885df0e260ea42998abd250222ec0ea827d058226845818d8e8583075413e899d121e268444e8285158e0ecc7c0421d811a029c10580070242182437a82c1043a07544ce8963136a243c28c86df054e3d9c1e887c702510f462d688650c52139210ec609014e1bd4046820b000e048410e937b1ecd087630480a70dea023410580070242178c01682c10c12029c37a808d0416001c090807907a20f642018765050a25c448d8a2d133a16b428d82b3108a00fc990821c880701841e48bb287b3001c9cc882702810f4605382c107a20234105800702420ea402480450496074c15e83d91ed613647b79399106a05021ecc285123628b450d89fb04ca222431a93c114550f4601686090dea02341058007024201e42ff8f511e823d241428971123628b44ce85ad0a360acc42286fb0f8e3d3c3f4821d049600fc0e983a9057a4d343668f470e524e6210ec97111de539c4f08341297a08fc051821c8583182405386f5011a082c003812100f206f413e804300920b041e88f511e823d241428a2d0c6e28ac12794ce87a306f40038121041609f402486090dea07147d183d90792209c1e88f8487b309f40de80610c1217fc5d98bcd1f0a1b941e8c4d91f290b0600380a70242023403c806105822ecc0418abd0b724e62160c3c9104e2af213ec92307a209f2105c8d1159a242a053c08d00f20184003833d014e0dac14f8015056e0ad415c811b05321b5c3b98083043e144c0038699041608540838048842b0b0434e821512460f460e187c8842b30e431783070456084c10a83d101f6263c4b6898d0c6e429c13086c687a318bc48c892f125a18dc3a090a711660984923430792d603ec48a42c184fa0c1c07d898f12d60b044c64307925e24b448a82c18c6e4234109904084fb248c79f81c91e91082e4b1890f01f6243c4da8007006207b4083c53101dd029e03c833d00c2001c149829502361dcc0988082811b01e40308007014e048408d833d05720a543b98107011a020a083c079000e029c090811b0572082c4c2833d052a1b5c3748a99020e27bc19584690f120634160806b03a20bbc4d682b1060e1e5492387a711660f4454b827d0a9a0f646218a5287a34f04a5888fb14a600dc59d42c193de0b040ea89ad07a20f6617c8211042e2b0217cc2f90392072c75a43d1818602821a6c211042e438a17ccebd03863b42160c9ef2a522614160824b11f602840438d750c5235ea160c9ef2a5226142ff89ad04fa1a4ca4984830912294c53c80a9072629cc0488d7e84fb26b454c8a970c6e37fc12ec2131b95041e2348221029e087c1208243010a310c4d6822711f62a5c52982b1020e148c01b862912c908c611882c11d8d08c6108924c84171804053415d84ba087a053c98500f20184304820b04fa029c3b987750526289437a823101f224a429d82c71766020c17c828302ba301a17cc2f921560d3410f89ef042e3b1c1bdc0c101410d3685580cb04ba02844f782171d8d0be64c280f912520be410f89ef0356084410989ad26223b9217cc0cb04ba27bc05082110583084c772425d8196088411f8c43008d08c613e8079014e1dd41498a25130a082c51e832104623d047aa8f75042627bc10f8815047e090412189d1135a23ec54b81f303de0a8c0e28b548463082c51e82d9041628f430480a704fa01e43ba82930dea28941298a0b189e2a6c17b8787130a0c840c687171e5209e411889551e72161c10989ef043e089c55c4231831a0c3c13a806b01d21aa41138a850afe2e72053c20b147a) (q (ReplayFast.packedGroup 6 0xa7c15a82b9060e1c1c20580fb0a36258c10a8483092212344bf81cf11c625dc1cd808b1af5102e38385ff121e24bc28c821509061224248848d124a0e4c0e781a912420e6c5778dec88070bd40aa80c52676024ca9485f1011a01e414c820b08060b0c92080410076102c0818a1b11de11c42418759143d11c650d8a2d1456074c31a823f21ce3c6c10889e0881725c44c7897718ae263431a847121cd100e14c839d080600b42058971131e0a9c28c822112d606ac115896521ce263431d848d12ed11c6141913c8817040c5168519081608844f0440b856200b42f3822b0f060d84a678a2b0c6e25941088f1a880717c42f3924106be1e0a17ac0c50126179c17a8078873b2674081896282ab031404985e700f2055417ac2ad06820bd20aac221018a4cec04995290e7e05540628093011a01e430487750dea0a4c15b829f05721c1c13e8963121e267c4cc823105b22e920aac0c52676024c03c8609066e0e740aa840313ea102437a8293056e0ae44da870704f910267b382111d39100e110839d812601e419b80c50bce0bd4156434789160e4a17ac6090f06087c2ea86f4855b028424280a882ab0884046851902aa1684049860500f21cbca908609066e1cac062933b2a52179c23482ad05ea11fc243848908121e0c2bc86f50baa0a4c15b827b053e0ae43838215121e07b459842f58a321e242d08a7112f627a42bc818d0656089496d809114c50ab604685190f120554049860500f21cbca908609066e031499d95290aee1cfc37a822505260adc15c870704fa258c4d391bd1331055603c872f066e1cac99d809308d202344c48aa5154e06342d687890a320554535858310fe22aca3b93e11419055604680790e5e26242d68aa501260cdc23f8487091209041ce40c5a676024ca948469011a01e430480070c0a1c5c07a812102360cf415c82950dd2055425480c50e720bd49f08787068e26245528a0d031a16b428c9477055a1ab44588b1b0f52255c2bf80e515110d1e23485a10af20d1c20585190a2a11842018c43091e1f7411089010fd2539c4fa440b831a15e42d087870bc221fc59287e71156100ca3b8a0701ca24fc1818c1e880715e45468a1305fa039460f895c868f263c4b6851905fa51dc35688a8818b1814a90833d08d201842ff87170e56102c062848309021214112862f08c20214050814f102a087c0ae807f0cda0d9c3b193bd0d52100c2d08471068e25ec4bb88e312ce258c23bc06908eb00dc58944718af615dc4a54347831a21fc96d88ab068e0c8437f8a448807262451f8a6b13a621044ab40c588161814a908469048202a42018491091a0b5403f80c5131229ec52b88fd14d6274c1cd808900d23842062c0a9080a03144c7897b12ee25fc47187890aee064c22340c588c203143c48a4502ce052c65b4403880a1814a9084690806123c2388519154a263c52289f514fe29bc555814b07ba19f480a44718c5e11c44c48a7b154627c49168adc88e302a4062897b12fe2634471896b07ba19f40458f02880718bc054840508c211c41ce80c512f625dc4bf898d12d615dc1ee867d1a86111a062c18d018a28e4531814b064215dca0b40c5831a100c4f189e902960312238c0a9154a263c4fa840314fd102e302952108d211fc24384890916090420584618a32145c52d440b8c5e02a42028461154a263c2058a7e88c302a4202839d08c225dc4bf898d11c625ac31a839b01163bd2230c40b147223dc4f58a7d149e052c04386351d59102e20189e311d6052c0448bac88070634195809125b62eb42a285431df90e764c48a7b14ae2a8c20189f0870f25f449c42f58be2179c23486090bfe181439c8aa715624f842d087890a321b3417a847f090e1224120840885eb26440c680610bfe29c42bb8b25151e13444e48241150246f44fb415580f2001c090833d02360ae414a86e901ea4cec04985e708d2023403086050e2e1ca439782f5070e1184205839d02aa15a41f7810b089a120c2408485043a080431784711322291c538884113b511c60aa860708e216b44c0897b12ee238c4b380670cdd11c60c785e116b21eac8f18c550c964b0a205c4610be2179c23480f708fe12242458241080a18bc2048477031a11c42058a8d08ea29fa23bc98111c615fc0c9865e88170634238840b151611d453e447194a2279452788f30afe0cac238440b831a18d420589ed13d611d62bf8446881706341958add14ee23dc2bf808725b510264c88ab114ba2a0455689f7080718d456e439d88c2001c090811b057211a41ce8991151e257c5588a71031a16b42be83230f1221fc50a88ab0a3d0e7623080070242046c15c8403073a16b4202898f126a25ec2418481064626344bb896d0c8a18d42ce439d88061e1ca9485e708d20184302856907b60fbc08584830902121410e8451081618040ea839d12f629bc4f48a6d146e28040c6832b055a08bca1f439d88061e1c2048b2f08ea0e74322805f0e96080446583f9191a1ea2204c7871426281c4b689ff0d5631721cecb2f08ea19143a5839d081111d63c3898d15562964545818d0d5a1dc2205c6090bfe1b2c003812102360ae41918bbd24be18044a589471716186420544618a32145454644058b5a16a44bf44038afe160c53243878bce01842b485f10bce018430485ff0c0a) (ReplayFast.packedGroup 6 0x12fa26ac3430bfe181410e86690cd6122c25fc8150a8501062a28079068617fc30285c90082053433540418b921cbc30484b50dea151403c83432a521c5c020847f090e122c2d744478b52111a08fc2010af62a02020c0070c1212a400a952908d20b74040811f008223d45368a6714e2252c535951b0f16191c0a185a110c239dc26a8b5880830054040811f0c0a54840038609095254a42f18041044a021404f84bf1276257c11986a100d20c042ca44bf828612fc4eb89db047619141818594897f08cc35082ff1d06392c2ca821313ed010600a8081023e1814a9084930082269c49c8997135e0f740a186b88083005400381d503a6010411f811d097d047e1a195290bce123c24285cb09ca199408f803b17dd178e47f890311c223f4474864500de1ae44ac85511ced172630484b50dea151403c83432a5201842ff86050e2e1ce42e4848f0902121c625866900fa181c2ef88e7121a178a2efc6050bfe19a410085df1276253c43086a100d2180a2efc6050bfe19a410081430bbe18664ed8a8110c21a8430145df8c0a17fc33485df010a5312303c6050bfe19a403e820111ea29b45318a711296546c323814310c2180e35c843d1d0517262a280790e2e172423f8485043a01f4a628085013e180451b89e903ba546a300c07d0402178c300893b16ba257c03485ec8c0308040a185df13b6291c35087e28bbf08040a183bf060617b44eb89c10bbe191440345ed84661a842ca45e3840223ac47881dd11d1177e4eb893b028651222ebc8e9006a24422e4c609096a1bd400a85450dae01e41a185e70bfe18142e4848b0cd2172c332811f01ea174c4d989ad1346269c4d089390f1616a41df818f088d174e12588788b9754a406180c1017a074410084e48b9354a403c83430a8a16be2bf85428b3b02dc11d822d13e516364e185a91291160649d8a4d10c115fe2ff8605043e088440a823f272e19ac272457b9536276c1bd8a5c8a8b01e41a184830922135c2a1c0a52989112e3048be2849b124424180a5091217fc24683930c0a0fbca94860925660924349824d073a085427283e113860dc4527844b13c90f8601b854918a62bbc589869d1bda37f46e58df303ee101c1f0451f8c76314c28ac1f31bf913964d68997134e0dec4d044d78486087a147c34306d60a3c10f84bf814a199225ac0790bce193224ec2c3093701140ea447193ae19144ed444b80d2022c202c86b1c290e7647d88e911ee23cc1bdc39b10c10b86a21870282ab28745368a3702aa2802133ca1f14fa28e450281558f16032e18e82e0818b18ec87340a78f4e216c33980b308960ffc49b409384fe5552046c8570b0e099a03cc0930be2055400a871302aa005406280932a52023403c87750dd20e7423880cb06f62434242848108fe11a400385ff0c0a1c5c15682252a421ca43978669014e26344bd899112ea19147b982d91e6d029e24e80a7080a126c4f144058b5a063460a808713ca27a44fb851705ee1012053ca43014e27ca24ec5ad031a23d4479890311e2145c17b88ff080b160c3c586451a021d2a1bdc241055a0dec4bf89eb14fa1e2c117840511ee126e04382c185823a3a202ca1f13d60c940c680ab04962bfc0e8806b0a2e00b401d82ef124a1abc15294fa86f70904156837b10920e1e25a896b0116238a1bdc6051d2a3a3c74d839b087a084c74b89e502bb121c1f740cb812654a4062815500f21dd4374839d08e20234302849b02ba0dec06580470902121c24e83ef05ea12fc1c38405096a3a340e28e98896b024404488ea880b3d6c21f8e8e870f23dc4f58a21010e3a3a065c0c502aa024c046952900f21ba41ce877508e2126c383815d06f6005499d85f10c1217fc302848f0916121406580c7080a01ac38a875304e61aa433486d30402039418c83870e5e063c25a82f5097e488c26b839b15aa28840ce8f3e89af18242ff860514ae29741b889c3027e1f6a25fcf591e8607147c244b5934226cc4d389a30f160efc223449b8bfe0b1c24d848f091612141c9827d13421d544d3449b8c0a126c6218481090e08841f7849d097e135c25a803315ae23dc33e88fe896b36346c984b51b29135e44c889f1d1d12fe7b18f4d0386366a24ec22112c6239c4d989a7133219f40448e9a893717fc2f6890f11ce268424e803508fe36646c983930eb911c6302848309121244246824107de11c4163849b093a073c6c68d931b2a366c25ac43d144112763a6890e8937005462b4471802a315c10a439d80f205543748775002a03140499529011a082c163802d02ba0dec1ce80410076315c238896b12ee238c4c6849b12fe19f41cd808b1df1126e1168469000e181438b847f044a25eca9087290e5e26444ba85830c8a0bdc3a588c90f4e19cc05a821712d111c62348605031a16b408189e11456286c477878b0a2e021c5cc87b50f4e2164440840b143e11fc1128a1d2a42160c3948a2e881719f408b439d86f600b4234839d042a0bd408189e11456102c0238a1b090a145c31c8a1f039a4b24166440b8c0a123c240848711de287c1f780870cfa2d841de8403838a3b0217ac60512e225ac0d582f5091e120424388e312fe0fbc3e842f5931a25dc31c834d1da10856248848d008d0556062933b012654a404680790c12055417a84030eea1bd41108293056e)))) (q (q (ReplayFast.packedGroup 6 0x1c1c05581c1014a09744da88e713662c6411d85108383027c0e0425d810a11a4052848115ee04ac48088ff11e618f411c825d288902ae05e80c30bee02aa12ec08508d202942408af7025623cc475863d04b904ae1578237016a14443dc8a990f96118409541a9925224bc49689250a321204242809f008a237448a81d50476243c0d481cf05621a74109896486f711fc18ccb1904dd02ae2ff86050156123c245848515fe0e4c3368a7f134e272c147c0390a3d09de01c8b2b14b618dca22426b925224841bd8910838329fc4928a7d134e0ac431b8030823f09ac0e08079068617fc18c811f102a080420f83930902150a08fc31904d6070402082770a8a12d403c83432a5211a42ff871708e211fc243840d083e0a3c9408581073a0a4c087804503aa139440081cf05ce531404280a5016a081c10f87b706ce230c2d1857f023e215c354900b0be515fe030857e8b471bac6d1858d95aa270a238c3430bfe0e4c24083cb08e2087c2a1447183aa17fc302866d072e018438b8367249611c42bfc4cf0ec515ee4d98649132d11c630283ef0bfe19b430384710a8e177c23b88e68633070425a804100f20d0ca94831909020f4c1478293021e1c1c0a785428a8f13342d7893a875f3c0477683fd1c290c6613581c1096a01042a280790686001c38b831929424e6458a94c5163e1ca4397844b010a2ea402281d52a52001c2ff860501d6497c5de866b043e10c430088f513460f845254319808201e41a185f100c2001c18c84d10abe0ad4149810f177d0c6602080790686001c18c8b1f01d50c66354826b0382151425a80410dd218bc03c83432a5211a400385ff0c0a1c5c15a8293021e01140ea831904e601ac12880ed0442027c364866b0afe0e742c0811f039e303c2c38857118615ea18cc1c100f20d0c135881504021d3c10e854284d7070403c834300f601f440a847f0a85070603c81c1017a53120e0c5ff096a0104374826b0e521c5c03c86d70a8a070424586050cd21cbc1a1800704020c6458f8b2083831814245848507de17fc3349529091e0e4c31782770686179c2348061000e0ad43fb8293023e080407a810f0b0222ec0c7858703aa1394a628569013212541d78549175207021d7ca5314b6293c28c94ba838308046298b09075e1a7400b85470d6607041098b1b13e9151e98c862110c109ae2ff84b500821ba4247848b072601e41a18609000e1814254826b0e724f842f880610c12001c2ff86cd09a203c2146c2b7117509ae0038609095217fc25a8041091e122c1c98079068617c40308b15298a2c7c22580c300d61d4c2688bbe8083001c020826b0c1212d437a8c4f051a03c2266c4cd00ca1722266c8e100d2252a135c07904d6531225fc8ef04a623c20aac5a3032602dc0aa87b507ba15dc43b426791ee064c1334447844a29f45158a431422094c76e426b896a01e402087290e561514135434b9be237bc3448dec851b00542f88b4684d7182437a801506860c5c03580c3010a089c62786d72a52179c2348061000e2c549de826d01ea017c072812f04d6205493a824503f202943b184810d52111c26684d5032602cc3da87a7103e12fc3c5834b13e60a3451544d58bfe0e5c47a88f30b9e23e2266c5ff072e299c52985cf150912fe2ff839712a612fc4a68a6b0b9e295a25fca3b05a2281a223c8e7136626b44d089a3135226bc0c9878b0b421dc2135c0c3044e182437a8c4f2a5217c42f3846900fe11fc243821b08420294928823f0d52198c3c5826b11ce26b44d489af03262532135c78b04d6152462986390602102e1d981c3217d0c066e586291bd909ae4798a1b138628cc4ff819304d5010630484b50dea005403c83430bce001c3028041298a09b4180840b284e1ce2205c5e700c2182c00386050816122c24283ef0999102e2f380610c16001c1df807f02d20d9c072821f0946114405243bf8bce0184305800708fe029410f836702d21044266430180f253141a185e70c12181440a831300d6091c0a680a508a21ce493a854707ed050e8c783b31bf9010630484b50dea00542a286d700f20d0ca9485f10e2e010426a84bf02862054100805f00fa123c24280bd12fa199438a818f01ea1aa42c68a9b155a29c45408a5d0f160efc22341438e2e01e425a85450c121bd402084bf09aa02041808481090a102c23a81430b9316bc47a4475837a011c23b847117ee11d447a44718d4211c223bce4b1c7e070c6b4440b837a011c04088e11276252c23b894686031c5c03c84b50a8a182437a84bf01021354a94860507de102c24786070b92238449d894f12be218403483010d7210fc2f645c98c0a0fbc30380810b5e186430283ef0c0e16bc04085c910c2192ca3e45c98c0a0fbc30380810e2e23a44eb89cb0bbe19143978e6d07ba274a2d7c14300de23a2205c71700f212d42a286090dea12fc249840b01825312205c71700f2182425a86f5002a151402084bf2a521354040811f0b0217c438a86a90b1a161c35483030e92232433988c110b206f42ff839309260d0ca9494c5010a030c04c806b04e6198c2d789d11396270c20589ba8b5f01bc3239271149516362c38303257512fe26a80152a5217c423f848709161c5435484bf00f60e742c0811f0f0e161c42b88cb11861f9498b857b93a216344e544bf8686) (q (ReplayFast.packedGroup 6 0x4f9418c826c839b09c400a86a906ca0dac0ff86090bfe1b441a483ab0a9a01242a2825d1002005414f857f0a320b343818a9714b229f449688af007211b436a81cc8a3314642918a528aff0eac54c8a5b125e059c01c8dec859b0b345278a0513962b7c0ce891e859b0a7c38188af0ce61b541b5835f08de0b3410f89e513de245401c81cc8a8b005414f890f134e265c4da89b303da11bc11a85270a8a0b822a6c0410a6217622a2c36b06be19f410f8998869317fc020807900c21714385808284bf0d24577825e8a3f24b448886471261139604d953688eb15ec4d143198c1218142dd85c70e75093628f91da814f0114a9484e5039e2c4a020c0a7049a010434b424d848609320dfc6231c9d04ae1b2835f2899010605384830922179c03c86930082047e1af821f16f5010602080a700f2120c248826b0e9e06fc32c86090de2057405f848905aa1d5c34985ff091a0e4c30283ef18ae01ac10a833f014a04ac30b811e837f01e402080a7090612440df826b8c12181439983350a9906fe05384910d26120c2f38079000e06fc1af821f014a01b20dfc0a70912124416a87570e9e123402286930bfe0e4c302848307de0104a9485f100f2182438a806b0de20cec19f80bf014a48b408f40c984d62492053c475008201e40538319037e1214329848f002a54a42f886090e261c5437b85450ea60cec149810f00d622ec12380c9049609dc2724475808201e40538319037e1214329848b091e005430485ff0c0a1ccc3988669130e172c06082778d3a09dc82281c921190c6603c8041014e00542f886090c0a1c4c38a86f706760a4c08785450afe168c399854d284e0534240807d08c222ec23a81d50632243a2d1c57f00f201042f880a7002a1c5430487130dee0cec5a387530082179c03c80610c1618240038605030e4f9439d8c41094515fe03c80410be2029c00a86090e261bdc19d8293021e001c23f854d189e2d1c077454d8c1218143998731130e4f94052854786ce087a2a2c5ff0c0a0efc31286090c0a199c3b587328a870d7460044cd9c8207cc7414461899a151c4e343d380c2182430281690ea60c2439943bf8bfe1814816437b929e23dc0338a6283af120402285ff0c0a19b403f81d504fe073c0eb8db71ace09a46fe427f89021214023837b121d047e03f90911c063a048d78f1b15ce45aa053c04100f2182437880a702ba02fc2ff86050e2e047c230827f0ca60cfc10f881506ce0efc24383ef00fe19b41e983cb0a86424474091af04d247522a1c5ff0c0a19b403f85430d1223fc53689d700d221aa2a1c62321dd144653f863714f90f4e02095290bce018430485ff0c0a0f4c37282e32a690efe03c80410c121bc4053815d017e047c230871704fe194c055833f043e0d9c40a82210c0a124c171873b077e144428f81ed03822acc33c8aaa8a3f188c873451180f6253c47b8a4f14fe29f44e580650c6a3a0213fc6090de2057405f84612a5211fc240827f09bf027c110427f8bfe0e4c05f86090de209fc87390bb218a0ec45308a59096b19ec4f2427f8c3a02fc30486f1227a084c4fc89ef13ea27cc4f089e50b560a9c13f94190a9911c64ee89d70cf626ea230d5290473466c30d91da82570294095415d86764fca095d5290c0a3c848cd90f5042227bc4f5839b087e27940ae91b8817f04ac05f8a98823f12140df8653023e0b0c2e9411f891e18243789529023e09749b991da823f18243788238814f182402086f12a5201e42ff80a7091e122c2428393023e1c1c0df8653035208e64dc89b5135a07b436d91da837f0cfc9c141a98d3a0d24846411f8bce001c08f824b03aa04740e980c11839029e30480410de2179c03c8007014e047c08e80ab035206241af815186c2074a095c151153e1b74512411f86763012055c33f1219029e30480410de254a423486050e2e1c1c0558481090e0fbc095811f1372239c4d989ad134e268c2d5823b0db619e43b4919b2372235c21f80a6823f010438380ab090204ac30486f1037e2abc54b88ff125a1b6c11b8033023e36f40e28dd2837f010438380ab090204ac1d686090de208e431b8471023e24cc0df84611249047e019811e88e3241447d8aff0db6118633c91da82572acc5558901125e26d453f80330cf209da055c707008202ac095825d83822aac31c8a5a838318dc31d8a588257010438380ab039e18243788e03025606fe49489330db624ba095cdb71b9606fca948ded0c1201043788e030f2e11a403c811f1532240451684df06760a5409589450422096208fce030082047c48286db11f5047e6e58e030f2e11a403c811f144a0cec14c829501ea2514288821113dd047ea948ded0082179c234807902a2137c19d8511010a061a055c6090de226e44da88e7135a243c0f689a10db600d47014041aa5201e40308343096a1b5c2a280410dd2047c58a94c5163e03d422581c10e0e02ac21c825d014a087c40a836702d201fc2438411069626d448781ed00630acc018434b839e09dc0eb843d1b8a37b40e28db283af37cc0eb8dc684ef36e432d8dce84bb10e4383952908d2018430485ff0c0a123c24580bd018602641c983ef02d217dc18783170cda198c36685cb04d608e413b84390696488c2f9843d0c9d07060a7884903530294240849a815706a4042952908d2) (ReplayFast.packedGroup 6 0x4ac49ff41f9800e03aa0b3c11f0082063c088860500c202b42e0852b0106121c1f78609000e01f403f831302ce4f9407792b10e75059e02085c100c214ac041848700fe09c40fc807d0626059c08f818f022202b409a834300d60b240c380ab014908be117823b11d509c602085c100c214ac041848700fe01f418980ad04e1059e0c7860500c2010405685c10a56020c24383ef091a059c03e807f06260a7c138c54304e207fa14fc0150082170403086090c0a0efc0d2936710e20cd427e953482cf005402080610b8214ac0418487091a059c1df871482cf0054020818f0c0a018405685c10a56020c24383ef0c12059c1b3829f27ca1cec2b484fd0e250aae4e589d70cf2277214fc16706c201042e0957a82cf01042e0816704d70d0cabd4167840201042e080610a56020c243848d015a059c13580a50ca609b4230831702d109b61008e17099a2ca4726411f80821704030852b0106121c24680ad0bfe181413683bf0cda2ef408f925e84db01042e080610a56020c24380ad04da01fc2a1929104e30b340c3426d8082063c088860500c202b42e0852b0106121c1f78609000e09b4052817d02ce2ef45dd854d25624f72136c041031e044403080ad0b82001c0c394c506ba0d7c135827502d2097e36480ec831f01042e0818f06c206120e0c06910d611da0dfd4910081063e02085c100c202b40b380a50305059e19f821e826b51cc0204107891601ec218407988a60e9a020c04100c204d4041883500f2041c09a804100c2020c0df83690c12001c0b383a90756536c29c853700da1bc487d809b0ad20c640c78789177e12cc35482711252249c46e892b053e24b20c7c60900f2041c09a804100c2020c0df836902ce0ea429b86f10a72536c259892e82cf01e408381350082018404181bf06d21b5c07a85130c12001c2518343298a09b437a8b1f031e12cc29884c902ce1ca40e0853d14b5070601888bb03aa097c0e081ec84bf181426b86950d32093c32e8b890149059e03c84a30686182408381350082018404181bf06d2001c13686f5163e15340c784b3099214c4a6286d701ea144c30287390ad20f6c0b382b3006204a43e788bb03aa22c41558a5d134251dc0e0825f13fd0aae31a863b136626dc34c9477177a266a0b3c0851532296c15581290f8e1f3442c87a702ce137c04d89f5120211ec01a8b3882cf296c53f816708da16a422442ab85560abc50989b5177a074a2a6c00705c60c2418280ea8a7b001c28f921101d5147e030831701d201ac0b48a13044e02ec02f870d120112ce03c83430c12041c09a804100c2020c0df8369000e09b437a8b1f0dae03d428985ff177e1aa4365872909ca2a9454685751532168424b84b289cb0acc5018734831f01e41a18609020e04d40208061010606fc1b4800704da1bd458f86d701ea144c2ff8929031e14c45df89270d521b2c394892b0b42125c2ba84b389c612cc4348872831f0d0c58f8061010614f41b684c9097a24844978049121e18ec584854918a6139448c827524b203a492f8bbd05de0c4410f8699031d13962f782650766464a25ec8bb03a9063e49789151242241c487892d123a147c0c78479063e2cfa136c3430a761ba413644a380f2041c09a804100c2020c0df83690c12001c37b927d021e14cc225c705177d0da6003928f026204720dfc04100c204d404180790c12001c3028b15030a549c399833b067e1bdc1b4844b2942128c25e81bf226642bc88d8f790426136c4f741bf80f2010403081350106549c3028609162a1ccc0c2835d06c20cec39d8369000e112ca50853f09ca4e8c45b84bd09461bdc0df8b9b03ce150c16a83bf10ba01e458a8609026a061419d86f70c46412488290f8837f01f40fe8461037d12f658a80070a99128e003844b29420da4302860900f22c5409a95270e7614fc0c2833b0dee1ccc02080610106128c25e854d82ba02fc2998519989e03ba272cb150c12061419d86f7067e0d840c18061010618144d583ef16a62d0c32984a309ca12f625e903489cb001c0ae80bf0a6603b225ed0f523363eb48e682d92a25128e8a18f75225e2afc855444b80f22c5430481350c0a549c39d804100c2020c41a856886d318143048079162a04d4a93873b0306010403080830c16001ca6d90fb09450d26483891100ca237218cc19303222372166c247047a0292138c04100c204d404186950992002212fcbbd0d31057636b853b02ba02fa09ac0790c1218142dd85c706321cc419a8368825743d441c91b8820f041c1b2835f008201e403093e50632020c09a8184820f00541b2804100f201849f283190106041c29e836d025507360e788e7097a243a095c07906ca4f9418c804100c2020c41a806100f20d949f2831906be061422586090c0a04ac2b494c88257001c03c835f06ca4f9418c826d056a005409581cd0082018404181070a7a2c8425582b700920ea40c2844b06d61824302940909ca1e0c9d986990e7a09c40e7825f1b6e17bc1738e011bf2380c3cf8599142d041e03c835f000e0d949f2831904da0ad40208061020e020a14fc57508fa1e92138c049121e266c4d081ed11ce00d42f741cd8c1217fc3a786cc82570dac020869b06ca0d7c03c80610c1218140e6876302564f9458a873908961e320e6c36506be01e400381cd056e))) (q (ReplayFast.packedGroup 6 0x31c1c983ef2922165ca6292b102221ccc28c812683f30104295852f0be2030c03d85c1030e0d7c1b088bb01a506fe061807b008217040308485010652440c4c4ef08c9059e041852f01a2033c125819882a3030c02085c10c1218140c394c5066a1cea0a1c06102d1038618a80e08187050c02085c101860d0c13841438082030c29585c10a5e14a403080070faa01ec04d80990082030c29585c10bfe17c41b7852d026a049c1278698824f182437983a70ca6050a061c07b0132026c09a80410b82018430480070bfe1814041848f0916124406180bd018201e41c983ef024e194c0a8801505460f4c0b3806b066a05f439982c7189e03aa0b3c04100c218242ff86050ea61ccc39883050a4215a20a8c6090de6050e0ea81a9137226744da81ed0dba0932093c60500f6026c02085c100c2020c24583ef091e17fc1c9809900f2030405e80c3092218241a1957b0c9a075458a811109fa15a409381f90f321ce4188806b01c219b43b186a90a8a128c0d48adf16561b3a093c07b008217040308083091e17fc24583930c1205a4187829f062e1b34268411f84ba050c2a4407b826a01042e080610c12047c03d81110a5e020c093815100f2143c58a86f282a3010403d8111037d049e02085c100f6044408f8015058e011c0a88184816323b467c8a1080f701042e086090c0a01ec0b380e90162313c3cc826a8163047c022816703aa073403d830f04b604d430485ff250202c41af8361068609d4379800907a6150c03f938b024e26740f68796824f0b9c12e82c8816317fc08f9281008a059c0ea81cd00f60c3c12d81350082170403086090c0a0624379879902d206140c3873300be03d404282af0106144c05882e704fe097c34a40b1839a243c4d088e7024e11ec97480b0855f017c2ff9281008a07540e682cd069609fc4d08855055d0d2e24482d500fd09fe02281d5039a073c12e8643059106262ff811f250201140ea81cd00821704030860504fe020c1b4818909461224241842307de0d2c52744a384ba0c020c4c5c100c2020c03c864d0a0a0622211c0410b820184041811f008a07540e681350c0a122424183ef074e29cc6e5834b09ae28821b4c5ff250201042e0806101060b340ea81350c0a26844d48855055e122424183ef13460e9c4d3837d1bca378c21e8dea859b07541738ddd134207b49ea8af2859336dc6f48dfd002e328c6d342af83aa243c4ce89b503da0acc17f8dca84ff01042e08271830a13c43c1425f85aa197403f41cf808a0abc0e7825d0f2e098a0ebc0450926075413f825d03ad059e03d8167062e047c02085c100c2182400385ff0c0a097c9de80ef06aa09c41a1873b2562024c208874f0a8601fa138c0410b82059c003807b062e4ef407783550a52097c08f80610c1217fc302818505921d8c049862b0e7609c426842c9808217040b3800700f603bc1aa811f030e01e40c280f50a52097c02281350d52131435f85070dae075400380ef008a0b2416681cf05ce0da448d891d04a624621b4c82d14b6149428f42cd921e0da44da4167823e01042e086090bfe18143df81670d9a097c135c26b0e65097e19a854c82cf01042e080610a52020c30485ff0c0a024c398873906861532049c52902cd01ee00380eb012601ec03e8061000e0b34333825f26650da629384e4859b010430480070c0a1e643998739298a0b3414b80ec859b108c23f82cd2521024e08f80410b82018430480070bfe18140fc879906d22eec294808301261ce40b3c4a1256213442068392812701042e08061000e07e41b48bbb0a52020c08f8045012604d46278311275e09d4321835f030e059c15781cf04ba2c4c0f88db686d307e4003825f0082170404981e7063207e43cc811f026a18242ff86050e661ce41a183692af61b2c14b92b10893120c24483ee86d3063c3738f708693075416442a3802a52a20b3c48309ae0292049c2a3012504b6030808308fe059a049c093023e011409a80410b82018400389bf138623a42eb82a50a4a11ec09681f903aa265c11b8bbb258a14a4230808309121b640c7412d808a04b40ea8996825b190c47489c308f6149415285d700820184003823717764b14096852908c21f340418673091249c44eb4319808201842ff86050e9e0024390866b0a5230fa151c007054603aa049c11f008a0c6409a87171236248446e89070126244410086430546246415082fb069207f442983650eae24740e88931063a243c3c386e3046e4fa21a4c227048a08f4124890f11322e5449642a3840201042e08061061a4f940fe8361177a08f412481870012547c1df80a509923022049c92111ba11ec4838045063201940ea890f039e0a8c617809285ff0a0c14294b881270bfc1198065016e358c0498d64855f01140ea899d1342243c47381ed136600d49608dcb1bba226c14187cf1705063e02281d50402063c4d0890f132e239c0f68939006a01946b3418f840201140e7880105ce2c4c1a4825d1b9637f40fa89d91386275c4df8479050a188ca2241678bfe001c3028669077e19b43ab81fd177a03aa08fc1670082047c0c7811103f109c627e864c82cf09c40b38041031e044403086090c0a0a7c0b493fd27090a7e030800727fd09c60b3811f0082063c088860500c202b42e0852b0106121c1f7800703f2) (q (ReplayFast.packedGroup 6 0x1ec050805f0e2e0b8c0718137025e01ac149822705ea111c0c6878b034a16743da87a7119e50ec5188a1705a229220d2c8ed15fe12fc76e40c38082018430480070b7e1ca4041848700fa030c07284a6806f01ec050804100c202b42de8047010609dc23f81a505620be410b88eb006e2792158c5ff0726028410e825d002a2d1c14f898d11fe29b452c8aaf151616cc53987850a3a0e641dd429f8c7212d4530421d82a236dc6e58de9002e1fd20d2c061008216f4041846904ee02b403d80a10c0a1ca43c1957b05d21b5c1578225042e0e644f988eb13ca27d401b82b10a46210a059c009062a0b54006805f11ce02cc11e81a503fd02ce4d9847d047601ec4b187171332021c05987b5119e1fa410e872b0e52267c4d785a70296437a10ed40d287626e210dced104263c5a0d2c00905aa26cc473807b12c6003402f804100c2190c3a781a513322054110835f010a028c38a8cf9015a07b20d2c9b311ce01840438cf90ae219f44d380ad054607b2004c00d00be01ec030871704be020c10d84892566120c246807d01460c4c0ff8643044200241af849d299e070c17181a48387028c1108277053e0be40a88d73038a35d20d2c96311ce26644db89a3133e08b404382f70b29002610d800d00c2097c041848900fa0c4c004807b0906028c95981ff0442190c246805f0e2e069419181d3299e08743ba81c312c6239c4cc89b71346266c116808705fa16520e1c0a30442070a10ec00d2566074ca67807d062607fc0d2807b0146088430283ef00821824398873306624ac4379821d038709dc14f82f9038635dc6c38af91ae90876006807d062607fc321807b14690026030825f0106003424492b303fe181424183ef0082182400a8a0f0e2a1b9c00492b10e61086e030825f0106003403d80410c12181410d8543043a092423f80a3069e0c7cabd814d0e650c7e23f830d048a12740e9421d801a097c10d854300c2020c234805f00f6010438b807d062607fc113836b048a08f4135957b06460872135c6090c0a509c399421d84d6028430485ff0d9a0c7c190834b043a29bc500863706690d2e317898d155623fc5088aad031a0cac15880b305fa555210ec6090bfe1b3410e8a151426191431b8f14843b0cd431b8901043a2ac219acee11d7a099478c432193be27cc4fb88eb043a27a218fc6090bfe1b34030838703f20a7c10b80ad13be27cc4fb89e913ea279412e85830c8a20aa0fcc061026a02b40fc426b92c6239c4cc89b7134626cc4cd8087043b0bf43228594843717fc302821b0cd1019e020852f0a521efa006c0670402199c1248041043a0c7c0068bd704d50c7e10e80670402199c124825f00f6010403086090bfe181418f847f05520f9c3988739066e1e0c40a80a105f50876933821c863f01ec051822100ce080433382490cc2010418680150a5a1c5400486c304390926020852b04910c36166813485f711fc23282f189da020a166c04701420a7c1578999136619f44d342a986de10ba10ec20100ce199c12f82a904390abe12e8150855349d4033425f8082182430285b51615087610e80670402199c0308083081e1ff40208609000e181412f873884d70804033866700c2182430282470916214c2c580828493010403086090c0a121c0cb8b0b0105087602080070a5203c2033c20100820184304860500ce0b5412483f710a617dc1ae8365061a162c40a821d09221954041852f0a5622ea10ec6050c121ccc39c858b00f6010403080a104d60fbc10e808308ca13b43c1426b80824ac42af40678402010430485ff0c0a19a418a81fd06c2019c2da85bf27c504fe1c3897f11ee021c4f5412d9e3e3bbc760884b1e19019e10086050bfe19a418a81fd06d60efc0208061000e019c070c08306aa032e2978bbe80cf08041df86050bfe19a418a81fd177a09141b5822706c201ec5b780e10142190c03084690be205340b4813f04d6019c13882af0196238c47588ff11da063419082170f160bc2065c07b070e190c02080610326032c1908087127a277c4f989eb05f60aa40568b550c722792065c07b00821c5c4c6896d12fe1e2c09680cb226e25c2157c2cd03260abc4c6896b12da1e2c10b831f05e30aa4178922f0d190b36471813d11c10abe09e86fc84e325cc478808713c5019e10086050bfe19a418a806102d20d840a680e1038609c47058eb705b2250c4788067146d09c65de82f91aee361416c85cc83873a8c6b881c31d4109ae4b188e71332268c4d9899b133e24e404382f1027a16140339448827f17c403d80a1008201843028047078e02b41f78715027e258c47389a7133e24e4044813d175904fe30283ef00f60284020826b0e521e0c37782f5088e2bd4138813f053f0e1c13fc21713d504fe30283ef027e14441bd8e12827f19f45d6813f127909c605081f9070e2f02135c60500821824003873b04bf4ac4078424d870e3c5c2018ed483f3281428887fb211906fe05080470e2a04d4a06825d02a2085c4ef89e511d600dc2f7415185f235fa09ac047026a097434e908c826b02844b188e7133207b44bc40c38be204bc1e3850880f706fc03d8041018604d40a8860500c217040b3848b07de001ca4892b102222eea09ac1bf018605444c3807b026a01042e080610c12001c2ff860503f2020c247848b0922) (ReplayFast.packedGroup 6 0x18240038605018600f403b9009177a04640249537189230c40aa86e5275e27944cc91e3023d06fe0308041004a01cc03d813f01660e9c05480090c1217fc302835d06ce0d940df8311061e19ac39c87332af6074c061809309162bb42979536812718141f78081029a024c10b89bb13d6110c43041bf80c20104012807300f604fc05981a5001201dc151836506ce074c061803c816714ac247808280e7010430486050b6a49b201ec34d13c62b941299052804b01ec0548009008217fc3028025007a01cc05986530cda0cdc395957b05c60d9c1b28305061202040df932b03a6030c0e48077042e478c572908a83930cd410d89de837f0204054813f08c2383c70c8e0b1c2a538470440b3815202cc0409357027e118421540b380c2001c18482e302d20d7c03f92590922020c2948b9280e7009402085e70b7e097c329830b145100f6012804100c200f42df825f0ca60c2c32e8762807b009401e807b0082018400385ff00e6020c294852f0a560aa405982e3025b0d7c5df40b3800e0c14a3440738916121c2448653066e55ec1718425059900f603d80410c12001c30281fb07de0fcc2b2872f00e6194c2448aec804b01ec05480410c12001c302803d004a07ec1f985650e5e01cc576848b081e04fc78e8eaf1dca3b04a708f1e80e714b429786f302324f22012c03d07ea01cc1d3807b0152010403085ff177204fc245802504be020c15485290a5e01d4307402581520e9c0a68bb9027e02cc030830b0ec60b8c1af836124b201dc012862b01a102ce822862920dd00961329171233246dc00b802480ef277c502809112d900f6039807b0152002403085ff0c0a0fbc03b80b30ec619b4096808126ae00f2096c5ff0c0a01843b1866d05c60d840b493c100fd03369048265088a203a059c07b015201cc30283ef00ee0b8c1af9259066e17fc1c9800900820184304800704be1cc4958855f02d203bc03f852f0106124406382a3024d01de00480070bfe18141ae836706ca0c2c18283090ce20204136846101a24d5c066807701e1024e8ec9029211a53848e84077801217fc30286710082018430480930e621534438803b018647448d68269211901ce004807b00ee0d9c1858309049201ca03bc0410a5601ec0548061000e1814171835f06c20cdc92c8077025a065c1c6859105d2134438486bb016504b6020807b0012018430485ff0c0a0fbc03992b102d21cc403f8763091e2cda059d373025501de03d80a90012018400380f101de05a403b807f091e4a8a03bc3ad00f602a402084d30c12001c03a8249032e4944214813f094e04b2039c0a901024cac01ec13f08c2385a006c2830329002603d804100c218240038605001a0024123807700e602cc056852b091e020c2da85bf04be1cec16a831505ba0b8c1df835f0666497c05480d3007a03aa0d2c971143e02444f040b3801a002403980070166069445d925d00910696006800900e601dc2ff83930166031c0d280b90082018430486050a5e222c04185bd0b6a16fc12f82210e760b5418a924b0ca6030c37990e322723c5c81491db069a2d020d2c04100c2001c00a852d290e020c27a825f0b26313c078414d9dba08c44f540b3801a00240598221017a01cc0208609000e181440a835f0a860ccc1a0896f0e9e1cec92f829701e102ce006800900ee17fc1c9824703ce01ec0a683d501a602cc0ea8485074e05544f289f31332314c31c8549081608720aac21704ee269c0488962829b0034004807300f601040308007055a02a42de8083026f14a45da40b380ee17fc1c98073048e0f540698485089a0e9c5dc80b113ca27ac1de81d5133205440e48a7281630e9c09b80b101660ecc1098ec88167084c76540b194b219f4527400980f6010400485f10a5a14bc2958045016602c209bc2131ae902ce10380a103aa142c09a80c3042e086a058c041001214ac297852d0be202cc022849b039a02c46e540b380820024295852f008a17942ff85f106de14b4289800d00be01ec0ea804503ce18240e680b11b6e37a400b80b3047a205411086990a860ce41a080850c861bcc0e740b1816208f434c80c384ba07b2059c1cd008a36dc05088eb13ca24544cc8d7f046e008c02a870d23dd02c64f289f50c76266203ec2131d6900de1098ed68013002418a82d5001a017c03d804100c2182438b8037048a07540e982b703fe00b41af8015093a0af43218667075a02b40519409069e04fc03e86f30b7e1cac394808308d20f1c22381a515ea08bc2b880b10cfa05544b5814b13c502c64bf8a390296099a03ec07d276a194a03ecbc51da900de00482d5001a017c0f3804100c2182430280b3006e0d7c2a186430e9e199c38a925f00fa02b42de80470c5609740618333067208841a0873b2956021410c80b104c6141c2f784a1022a13541298cf91485030e023827706be1c5412e807b014206fc157821d0e560cf410b8271022a278412989de80fb01ec02080a30386088402380430186194c12681f8806f02cc004831505aa00340f3807b008218243028815006e070c0238043018601f40cb93e280fb205400482d503ce02cc01b800d00f6070c02380430186010403086090c0a01f404185b5029a1cea03ec00d102a002416a8315008e010c0618047078e11a430283ef00fa194c1d68043005a))))) (q (q (q (ReplayFast.packedGroup 6 0x124424289e913e627ac1d386490227044c0949197088245f2094c443087e46c2089c0eb1d7d038615689bb01c24f1c24389eb027e0e9c0758ec11d7610f475c40eb81d607cc77b40eb83e6304478e40e191d626ec2ff807f13d201a426680cd07260f2c0ea40cd80d221ac25640cb847e087c1af81d2818b0b649b64093831a064448540818e56267a035c27d038e03e408a892f12420a1c14180c480cf149c094403b84be0c2c0394037aa8641aa018c48508fe120c0eb40258082001c012803129aa01ac1af82b9010200dc035836b06be009415c82b706ca00c403087630076087c004807b008201842ff860500ce02a4618819900fb0b8c0394067800e16f41aa80ee807701ac1b280610ec600dc1b5835f043e009415c82b700825354018800900f6010c03e865d007616f403380828077028409f8653038600ec7608f1f04ca266a03ec06b06d600dc00485ff0c0a2cda01bc06b06d60d7c10f802505720adc1b280310082195c004807b00c217fc3028707055a024c3b1807d019619b42468483039a04fc0e18d73133600dc4cc40cb8cba121c23f830c812701ac1af8041004a0d94a6a944c80d7010401294d500d60d841b382e3004a0104a6a806b06c20a542ea850300c213c4041811306ce195c004807b0c1217fc30287330e761d8c349807d01d619b4022847f03aa0904186406b804a002402080610c12001c2ff8605012601ac19880730e661cec3b180e1019a032c07583a708fe120c33640eb832e123433640cd8be200c4004804100c2001c2508bbf01e205a49029136819717c462482910a0d02ee2d9817a812700940188041000e0d74149811301260c5c0754093804a0d740208293022600c4003808184d603aa018c0410c1218145de82b517e609ec13a86ef06221cca012c009008201840038025015a16f4066809300fe121404185290a5e00c40778bbf177a0af4a9b4031808200942de806100120334049807f090a020c2978081000e00c418794688063024c0308041004a02b42de8009019a01fc24280830a5e512c05d809d000e01ec08c852d0bfe0e4c3048605019601ac09682bd2a3a153433680c30d9e32f43c186d709da13a4018827d027225dc07c8a1a806326744b189b501f200c209cc039141230d46fc412d804a0024066809300fe01042de8061090a020c297852d0691032e0498061008200942de8009019a01fc24280830a5e001c294812c813b027411040938126032c5de81ec819701040048025019a032c0498061015a17fc1c985bd0c12001c30280eb01e214bc26880830942120c33681390e721cec3b183410a8d04e6199854705c5024e06580610082009406685bd001201ec049802d0286020c2948138828717fc3028469090a120c15684610cda09b409a89bb127a23ac36289e8826b085c1098e0c8127032c0668041004a16f4030800900f6075409a8093010612142418250826b547403080ad0bfe16f4302866d0546050c061848508c204d43118e488287018404180d50a5e063a065c0cb028607520f4c23f098207420eec211208907264b3808711d1053603484048287032c0308041004a02b40038143090a011416181dd03a5050e2de80ad010614a429787ae819701040a694a9000e01840208025029a032c06680ad001201ec2ff860503d207b40508143061e0c5c1fc86712712030c09a8217039107b606680250012018430485ff0c0a525410f866d06ba1d8c4b741e980c207761b38168839f16f404184ed08b9032e2de8485010614a4065414d80c20d940b440cd808200942de8061000e11fc04185290a5e05349ff814d000e010401285bd00c211fc041852f0a5201d45df807b06be0dac60680cc829b010403080250b7a11fc0498082819b01042de80610c124f1c17d83e7083a2bf2049c5290a5e183a012c00900f601040308609000e17fc302802504420904051835d06be0ccc1a0896f00e61cec3b1807d01060a5c065407d892230b203bc2131ddd00de1188265006d00f603e8ec0806f00dc78f403b9d6e08c457289de804b01ec01d802518ce04fa012c03b004a01cc03d80a9001201040308007007a3adc1188ea5137625ac4f1814b03e607c44f88ee31c1e50240a692b10ad20e9c2468146807b009403d80a90012073c01e8077137625ac4f589e10b620c9c0c682f305b23a8c7508c7502f209e40f4936a80ef0b641098ea2807b278c3418a388077009403d80a9001200ec01e8077012603340e7ceaf1daa0b644f181bf836a2862049c07b015200242ff86051d6e3b941188ea5012626ec4b5814b03e627c477187290cd5033604980cd139607744f540cd8c5e03344eb81dd13e5033633e89bb12d627d44f082f3046a06342d88327054e094c1ad8b5f13be1fbc48a817901c604f449e40939486278c33e8a3880ef182432986f31d5e3b9476a8bc91e4100f603d80a90082182430286f9002a21c439986530e7a3abc7728ec11e3e0b64066403b80820a8c0df806100820094039807b027e02cc00480070bfe181401e824b03aa074c01d82bd00ee1d8c3368b5301d501de03d8041001200940308073027e02cc0df803d049617fc0e982bd03aa00ec1d380a90c1218143358739245a018405983a7000e01dc14b80ee80ef018424580c702d2024a01ec5ff074e069409f80a900c2) (q (ReplayFast.packedGroup 6 0xde1d381f3006d011e0ea83d5010e030c78a81f31d7900fe29583a70bca17fc2f8836f0a5e028c02281d5039a00fc09f80871b0207cc6b9403f8a5614b40ea825b0bca17fc2f8836f007b4fe406182c91bb900ee03d803b010a011c01e803f092201ce110813e807f0094004803f0e4200f4023803b010a01ec030808300e602dc41d813e807f00f4012804100c2122457680830b7e036c34a403d808e00ec042803d007e0094004807b00820184302871700fa020c2da85bf04be0ba406d8221133226ec4b589eb13e604fc32989f9100211bca1d88d70ce61a3434786490c6e27a44fa9371002a2d1c627855e80fb011c2f3807c808f00ec042803d007e0094004804100c202b42de808306321214241847f00fe011c1108999137627a44f988eb0c9201a423b403b807a00fc01280090082018401d80ad0b7a020c18c8483090a011c0598221133227cc4f2863902a102ce2ff847f0726120c242804700fe018422882190166265c4e183e111d102ce023807f10c202f405989b31342239c4d1826f076e01a467c40b38bfe0e4c23b8895016502f62ff8393008e01fc23a80b30382192447f40b38bfe0e4c304860506e20f8447a403b807a0094004807b008200ec03e85b50b7e01cc06d80b301520ccc12040b3844226ec3298ec103e63c7203ec03d007e0094004807b00820184041831900fa121c24580470146070c110899880fb01f405480a3188601e412080c1017a0d040598997055609da059c5ff072618141f780b3134e29f45318649112a11da059c5ff072602cc4d18a6d14ea032e33c827681672184059857b0c9221ac52c84070a9102ce44a860280fb18141f78061044226ec4f589e913e619240898737074e0f1c059807c807700f401f8025001201ec03085ff0c0a00ec041831909220854246848901460e4c1f7822100f900ee01280410bce16d42df80730076036c0ad869a818f0054a4340b786662da2058c9e703e207cc70a4087932e270c0a882f914e501f603f8999137627a40e088ea807b021c03e804100c2181401e80830b3e16d42df807305d20b2c01280db00f6081c05480090e2e02c434a865281633b540d680ca807b01ec1038087015201f401e803f004a00242f3831901621224243848b074e011c0e18997134e26cc0f880eb0cfa07ac70b40b18bfe18141f780b700fe031c2478491074e0e4c0588bb8816f00f410380cd0c2e086a043c07d040e00fc012800900f601042698061000e17fc30280ad0b7a020c18c82ad090a120c23f807f072608c401e821b01c2030c0fd82e9010e113c283853f0dce041c14f940c80fb085c042802500120104030860500fa16f42da85bf05d2036c09484ff267604aa03ec21101c6085c012800900f60184041831921d607cc4b381c9012212144e5403f804a002403d804100c2181438b81bd00fa081c05b85e70b3e16f42da85bf00e602a417480db05960a0432980cb027e092c069803f074e04a6071821121d6433486181f3087e272a065c231007a3c0c78e8ed5192201740f9820f0412078c4ee880302c2068a05bc07d040e0094004807b0082134c03080070c0a020c18c82ad046202dc06581fb05d214fc094803d0cee041e78e8f0d020e3aba094c00703f608c402084d3042e038c10891f11fae43ac083c49f25565562071c21703b9032e03d807d040e018404182ad004a002418c80410bfe032c056848508fe01fc1c980e10392085c26681f103ea424a070c207007a033409a81f1138e0ebc1ff84071dd1032e05b807b00fa081c0308083055a009400483190082032c1d680b3090e04fc03f803d019a04d433e89cb15fe01a453140cd9e3a3c0c134826c819702dc03d807d040e018404182ad004a002418c83a7019a038408986490196081c09f8091091625ea070c07b0012009403e806101060c6405b80cd040e038409f82170916298c324821121d5038603d8009004a01f40308083063202dc0668207055a03842458a630c923b4c1098f1c81c301ec03e820700c2020c156802500120c6405b88330d0e08c424981070862075424e804503a604bc071816306c20b8c2ea8b06819b0e9c10382ad12ce272c048867d17620ef205bc07b00fa081c0308083055a00940048319008217fc05b80e1019a2d5c241849107260e9c09f807f007a04a44e389cb076a084c1de412981d6298c0a688f6819b081c15680610bfe26344eb8a6d025202b4242839300fe23fc0668069099904a653e8091007a03ac1d383c703a9038610382ad278e1224243848b14fa275c1d3813f019703ac01e40b7804a002418c8061010601f403d8041000e18140fd82e9010e302405b4087840e0ab403085ff0c0a0fbc056848509060e4c03f898d13ae23fc536808700d204d41da407d804a00240208061000e1814065807d03f60ba42b280830632038422489f281c30184041860505d226ec07089eb181212144f488eb00fe1924034854a81c30184041860508720fbc05bc48709160e9c28489b103a901f603d80cb12d600244dd802500821c5c07085e70b3e16f42da85bf13d6036c4fc832f050227cc329823508de1dbc46b87a70ce601f4a3a864913d101f60ea802d0076097c2f380250866017c05b88eb0496074c1af807c81c3002406589bb004a01ec030808306320ab4070848f0916) (ReplayFast.packedGroup 6 0x9263148fca848b002430485ff048a091e372856e848b08dc30485ff0dca01f41228fe51fc63f842a78a7b087a3faa122c23700120bac0708164847f08dc00482eb1f6a0784828423d8672090211bc0092aad087e30480070ab213ac036811a83ff08f410f835d03fd08d631f8ada84671a945ff8561094d08be2468af0845718440ebc63f2649044e22881128277130c1158391078a075c26180d909e613ec1c8839707820e8c2fd88ad0106163c09d422b898603641cb85fb094908a610b82131d99089e5788696843b084c1eb4215a3e23c320ebc4b70786075c60c838e841f122c5fc409981324fda0fdc4b701b507e60fc82d905be44720fccfe105b6403a0afc487079d05161818579028a1d0c5ba815e83eb04b479341ed878a078c9bf81d707220e542fd93b683cb12ec5b584bb084d078e1e0839108fe1cda0eec4ff05e1076e1e5808283af001494040d5935603549f7836127bd072e31f8419081e2bb417441c989de020a0e3c665006d070e0078908827703c409d80ec81b7158406d41c18832103c04141afa21e06a616f82db1fbd069e16d800c8033006402741a38c3a37a209dc2bf0275066e97f8802832b3264aa8418f848a0b120c5cba30a62020a0b0c28505b20652000c2650001056e00285ff1e4d05560028b8c82a310841c8414d8b822d320a1c52f15d904e6296813589162bb2096c005082e487c8fc812d07da4c14a6d83c108ae11549108082825b00140cd83eb03c9044e22c8082820f04a400283a70962062c041928707d900163458005228100860108027020d00860108e8f003a35ba010c0230042044a095c02700463a5a094c3c32a81047ea4881830b8a0eaa070c0e1226a155488f40e18aa2154c89540df81be4bda002c0050c3a0382089c0191b19041e010801b1ae903361e29340800b0014ab580e0800b0014a7080cc81c3001406680e129c23f4a070c005019a5384ab64005800a184c07090e5000a184c31191d881c30014309861d205d033600286130c22033408f90ec819b001430880e10c3a3f545b6811301c218740028611275a3f54a0e90c104ca17e44088817101e1f0490b87f3019a37341e2829d074e134c24f92e10a7e432cabe83f11da62f7c209816d020e43ba070c113000a184487093fb000a1844a0e918f16ee009c1418811102e1f0490b902702524cdc6fe829d09a60434970816d01c104a600286110251044e002861120b2044a094c05b00a6038607091aa823f001430986110c3a474a089c0050c2253da070c0050c2250748c7957d1e2900060f9800116e50016070861d0009041e26e82870219001600280e10c2e42da079c0cd266e1fe2075d1451171038e311916881c300148b48623216501de07080771d9103861088217216d036e2ad808281a7171403640cd8396003c0d3405780ba015a027c04f0b3502f60c8835681770a9407940b789924afa018c4810061021e04382e4816716ac35e40118022217a046c36508d5021e07a83de80ff0c0c046407d878a2f6a03dc051164d01ae2e382d6809b0cbc05d404186762e8201fc05526f900f629987108077184402640398a621642016c0a9014600b41a393ee806f1bdc3799301189217042968082805b310c9f840258b6e4faa004c02d006e00943048041007614b42ff85290da200242f283190a5617c41b7852f007a2d3c0ea81cd007100f604e80448073096c0ea803c805b00dc0128041007614b42ff80090bca0c6429585f106de14bc2898061000e181401f89bb13ea24544f282b3005a27a4216843707ce017c1c288eb08f608cca0f402d808200ec294803f13da15f429589e506fa14bc48a852d13ea0acc01286a903b600b401c81d5133100fe0128609008200ec29685ff0a5214bc368852b007e0af425e403f80f6010401d852f012614ac29685130bca0094354800900c2066403e84ed09de18c414c822900fe18bc061803f12c626d4487899d06560acc38180f911663d240f79246807f0094004803b0bca0c640408229008214ac297852d00f609dc0358039007d020628a8db680d70a64485806b123501fe01d80090bca009418c85f10d2901f6020803b0a5a17fc295807b0a5e024c01286090a521b2c00485e50632144c2f886a90d2a18bc061807d12c6265c4d089b5121e26cc195822905661c0c23c88b305c2491ca0682f3010101f6003803b0be2179401b845d03f60104296852b0bfe009400483190d2a030c297806103320dbc03d81a900fa11c44e1891129aa046409c407d8456010401d852d0a56030c29785e500c206642ff802500120c642f8836f007e047c0f98c52807f010401d852d0c5e01ec2978093004a18242ff85290d9614ac28986a912ee296452d8921065619ec159870314c222cc395924705e628ca01bc025008200ec29685ff0012179418c852b0be20dbc297807b00c20e9c01b807d007e06640aa89bb13ea24544f2828f133100fe020807b001200ec01285e5063214b42ff86090a521b4401f82bd109101f601b8085044100de020807b001200ec01285e5063214b42ff86090a521b44365873d007e14ac2f8852f006d011e02c82d9035e47b201bc25b0bfe0dbc030803703320af445d4037874e075402380a927f2030c01b918f0c52438201bc1d5074e00dc4cb89c3139a1524629837d0ca1))) (q (ReplayFast.packedGroup 6 0x8dc304860500d601d40b383ef03ee16ec0d4801f0de21ffc14c80bf0339007e033860507de07dc2f285e7075608dc0788243047e007c1d5800905d6075c102423f879e105493441d7801207e409e871b048a2a6a09eca9f07362982078c0e100ce18141f781f70b7615841d58237001218242ff82210482028c1ae8339277630a437b80f10cd622f409e871b155e191c4ee413d800e048454d8a2f12be26441e883d9027a3fba078c015000e313c01e80f08353002403a8167075607e44f583a113dd059e03a806b01c2019c11b800900c2182400385ff0b6e00942b584a502ce27e438d89f7035214cc35f808317d6120c0eb41a980ea27bc03582370c121bc412c819d85be3fba0b3c00901c2019c2db80610ad6042c08ac835010501d603580e100ce08dc00480610c12001c2ff85b50ad6128400181a900ea009405682490216020c11984e709d614b40fc829901ce0ec45308a1b14b618a436e90ae80eb002407080670c0a0fbc0cb83a7022901ae13180e100ce08dc00480610c12001c2ff86050b7215ac11f84a1000606a412683ef032e0e9c0fc806b0efe13a40ce83b101cd01ae11b860901c2018400485b90ad6001c2ff823f0942000c0d4824d00ce18141f78197074e07e44f283b300d602a44f682df059e3a9409f848b02ce04e403a814313ea24f43ef8914849b018400485b90ad6128401287d7015a09264f489ed06fa279211fc0e100c200242dc856b00ce18240038605094a16240fc81f707de1f5c4f7818b073e27920c5c6050902062a0fbc00901c201842b580070c1212942c481f904c6019c1f38039106a07040f5819d117a221410081f715a9067600481c103d622f44428201241905964f589ef07362792070c00905d6038451f826300ce18141f883f3046e018412889d30bba2a9c38d8aa905da170c12640e180120bac11b806702ca06740708079047e0922128c00903e207cc4428bab117909360b280670c0a0fcc0048609000e1deca53935106be091e29987050a762efa0cec60507e60024030860916ca11541d482310442055c4f889e326a21c7c3bd89f882cb019c3029521046e0024175806102ca03845b281dd033905960338079046e0024175824902ca08fe2a98629214903860338079046e00241758fe103f2444c046c553147d01e630480070c0a2edc2544067846e00241758609000e019c04680e1031a01e42f4823f03c23f8211fc609000e129c294800900c22f1c10c819d9f7e08c411089f913e21c7c4f1407980ce0634070808d046e0024175806104be28fc0fc824d015a08fc03c819c847f08dc070825f00ce0634030824d015a295c046800905d628fc0fc824704ce08fc2ff836f03ba020c0d4852909de005c544829906fa289c31381b922662de47f7424d811a00241758067031a28fc0fc824701c2099c11f80612a520ea404180e707920714134424780ce0634070808d046e00241758609000e16f4254825f147e07e422d819d846208844f8418d801201842db856c81c3023400480612222038435d856d04990236890806700c218240038009011a17a42de856d048d0236004856f048e0382033c00900ce15bc07082670c520232070c0090ade0bac7f1819d01c228fa046c23700120bac030826704be28fc0fc83a7075614ac046808303ba189c27b408d878e075404682e7135d019e11b800905d618240038067094e0634126826704a228e451f855507ba3f8451b86bb00720e9a133c23700120bac0f08fca84a31874073424d80120bac3048007214644440ce8727178e3db414c9129051228620c6c067031a0674123c23700120bac0f08248833b08dc16f8fe2831b019c00482eb147e18a411b90a30aaa3f2a033c4950012018429f856d0b7216ec2da86bb0e46019c85186292221019e00482eb00ce28f408ac1f90c36039e11b82df1fcd019e11b84ab0b3e179c08a806700120bac3048007033a1b5c378801516922c1410282450f0e039c4ba8a33031a0e6c28b8fe1209e138402c801710ea538c1c5424580120bac5238a5d073607e2073c00901cd081651c8a830e362a020cec23700120bac0ce820514722a0c38d86e10db62a0450f8a7f057600f2102c3a10409067627b90ae822b019c11b800905d601840d48fdf220228e40f0856f0ada1aeca8c90fe80cf002430485ff00ce091c1264067848a08dc00482eb04a215bc12f823f147e29ec0338a950756039e1d081f8811b075408a89ae80cf08dc12f800905d628fc0ce80e7141a0234553871b155216fc033826a811b0024030875f062a02341334067898e08dc12f8a7b00120bac51f80610bfe18141b68737189207e4283843b087e019c554871b154e1d6c20f9325091a0e4a033c6d701ea0024a3886e7144e2a94150831d0516208c3e787ef02f6262408880671255039e53d800905d628fc030829b154e1c6c55485bf04d6131c1b680e701d211a439b8c491256255c0fc933101ea161c21d86e70f762a92135c0610bfe4a041cb852b1621067600482eb147e08dc03085ff099e20cc1cb852b090e020c2df8aa90e362a9c2ee89d3033a28341398761085207c4442419d833a09a60ea89ae84cf274c0ce89ae84c700241ac425f8a9e15547f2425d8c5207e2128c6090bfe1b92126c23700120bac30485ff1fc60b7c51f86e501c1) (q (ReplayFast.packedGroup 6 0x2bc4ba80030c1217fc10380cf143203e4070805901123d4c7b48e9f00461b9406280171f05038600180071e62021c745843f178e3cba044c00300120bac30485ff00b207847ad812b1e8a031437280171ef901ce04780af003e01cc06480e1019e001c304853f0952129c29480030012018416c82db20363acc7ee8283143e25c41ee843f011228740fc88ef09162baa070c0c90a7e02bc0018009000e0b6416d901b1d663f741418211034a27ac14c8bc7087e07e2064c00305b2000c00482db1e7901ce04780af003e01cc60a80c901b629ec4c48221012227c206dc00900c230ea064cc15000600241d581f904420324221827e8193002416d8fae80e7023c00f800900c203242b686bb0b6a01cc0fc40d1860e27ba039c08f015e007c001800905b20b6c80d8eb31fba084421f807313d6033e2ea955e8193023c057801f0006001c53d892b131203e451382990baa2f1caaf89f101220b645d640af8c12001c60b94910951023e00f800d2922060419d833f00ce012400482eb000e0d4451e8a1913c603f410882c0801b0124004856f00060bac0038067147e25d4006808f0aaa154c7c681a71df9023e04785511e2605b47cd408f9e0e05b47c9400d80120bac2b78a3f0092000c0478f3d001a3aca047c08f1d56069c799408f8a9e3cc40068ea880cf012400180090bfe0b6416d83591e7a3acc04b8017001e06bc6d5807d04b90126004856f00060bac7e78a3f05b2445200fc00300120bac0308609000e18141f9801f0ad64a842dc85bb0756046c02486f700ce0f4451e8a2505b2021a033c0490012181400f92a1000e0fcc030856b0b76046c001807300cd012602480090c0a007c950800707e601842b585bb02360eac2dc85e50bce14fc1f780030c120a642ea86f12abe08fc3298065027e034420b8b0480cf002430292a107560fcc29f822100120bac033821313d6278c0fc84431829019e001800905d601947d782db0422278a024c0090c0a007c950800707e601842b585bb02360eac2dc853f000618240248067011e08843298065014e0a3437b81a500e60a147d640a78006002487b8fd7218643647b182db17f9023e30283ef00ce01141f980610012007c2b585e70092092c068841d0d2901ce566828304162c8a035c00313263c4477887d31d39019e0ea804880cb002477c8f231e1a3a6c76a82db2a2501260048605003e4a8400383f300c215ac2dd811b0b7217942f383ef0c12012403280cf07aa083ca9b841706d6175437b8713024d01960e680490012181400f92a1000e0fcc030856b0b76046c1d5853f00ca025403380731865019e0018009035e378c6e18d912a26379a032c60507e616ec2dc85e70d2a0884329813f1b05007e30283f307de158400f80f700c2020c245804503d6070410083a7000e2eec25084c500da032408d806516420d741b3836518060a4c0e8813f159a07346b7406584020e9c07485810802080424583a7073a011424481d5014e073406180650b1a37b200fc60507e615841f7800900c2001c2f88827043e060c41a813709722eec077852d02c64eec20e80450ba20c8c0ea869525260c32001c0030462007c07080610012000c10381050ad6019c0358835022501ae00f80e100c200240018207020a15ac033860507de0294015c48b0229007e001820701c2019c0048061000e16d42b5801f07ce00ac05480a5026a13ac0c2835d00734eec09b402b8462000a00fc06701c2018400485b50ad6000c015808309d6139c30283ef040e05d400f951d06c2093c9e1401f80ce038403080090b6a15ac2508007000600ac1198fbf0c0a0fbc04184e702ea13ac14c86090ab202b400f820705d600e404d834500d6030c0ea8751177501ae11b800905d6039c89e91390ece292201cc04503aa030c0e68ddc80571814015401f8b6a0184302852d0106007c015cc410461007e10383e702720294118400381c2019c00482eb0c0a007c01c85b500060fbc015852d039607ac06d402b803e002417580e10072019c302800307de065c51985b5148a00ac0e58aed03d612241008a43138218d404790528057000c070803900ce18141f78197074e018400485b50ad60bac00f89e309d213ac3bf82991492286436e8fef215e446c0ac805900564db2001c00905d6007c070803900c216d42b584a11476182400385ff0006278c0338025015a042c51b8a3301060df4273909f0c5243fa01cc00905d6007c4f180e100ce0184304800700d600e42db810b0ad6176c041403980120bac00f80e100d602bc033860507de00e42438b05082e105406dc2011382023c9c79054811f07cc0f88e568073007c00482eb1472019c30283ef147a00e452485ab0f0a038403580af13c608dc30480070bfe28cc28b839b08da34347f090a1209e42c4404883d242e036c94084a5147643fc56c9113070212bc4ba9229065e023c01392da81b70fd4255853329ba505488990ff081a036a01cc0e100d602bc00482eb003e28f44f1806700c2182400386050b721f5c2b583ef1472129401c8533146607040f5839b10c201d610089c080d70024175801f13c6038403585b917d901ae00482eb003e28f44f180e100ce018430480070de2095403585b7021615ac04184a503f6209ca6d910d1466213488d406b906e42ba00fc0e100ce) (ReplayFast.packedGroup 6 0x17fc23f8393090612140c6800905d6010406d8088808300340c6800300120bac16c8a43147e02c451b4031802200342428481008a120c2f885e7031a002430480070306061c1af8361067608940e884350e4e073438980310186079c6f98df91c0a03ac6d34011801a001c03a85c5030601040888bfb044a01d4a628609001a17140c1811100821bdc0038bfb27ee022c03085ff0c0a02bc02a809700e6020c1f885350a72057409983f5250240347fe80111b51025e02a80090c0a120ca90853f012e3f5c7ee809110163f6a04bc00905d608444f189f313f219d40704075844201d4045800d000600240308609000e02bc0728091016625ac04b8559003e020c227825c812f000c169800906b202441ed860500ca01cc1f8825113e226ec2d385dd24ea27dc49e8743028a21ec00987ab012e05da072c00905d6278c10882171fad02be045800300120bac7598ea305b603944f14075811600241758221015e278c03a8ea301cb084c75740758442002417580af13c600341388211090a012400f8074815f182400680070012022c11080af00ea120423f80db0bd2134c24a85ff072606bc048818d0246000c16d835905a602cc759902b002e27c44b589e9004615dc2ab82830211036e00485ff072606bc048800307ca0b6c1ac80b31d66005c4f289e9004618a4a4d837d20f207e2057c009001a0244001801f0b86019c05980f50c4e02ba059c2db04223aca057c00312d623944fc40918006002488a408b80120bac00182d9012200340c68a3f011601d42428483148612042ff847f072628dc05780b191e2002411089e304e201dc07383fd07f615542b98eda815f00340458091000e060c020811117f60892048c08b00060b64006800905d6018430480070bfe02bc24a855900f2020c01284830902042c1c98a37148628cc4f1807706fa28ec2508a3d0a2e02c4a6280910cf62922058c00305b20024175800d00c2022c3048007015e15640418481146601e40128a370bfe0e4c08589e300ee0df451d84a10906121413880b116b61962058ca331486291431a821a815f022c006806100ca020c297853916f90246045800305b2002417594c50306010452480f50165022e00182d9001a002417585bd0b6e171400f8a3d147e0e944a1822113c6022c24b808f81ca28ea045c21d042901d6030808308be14bc29c83a880e716dc05740658012018430285e70ad6548200fc609000e528a006c07300ca002400681f900060b6c5b8400d80ea007c35d83ab0b821404006407580ca000c16c80750012007c032800305b63acc80d844101c101d6004801f00ca000c039807500920b6c0458eb280eb0184004801f0ada01cc53d80650006182400384a7095201d47598fdd0117084411089ea80eb0024003871f0e3a2a0c54094710f1e0e0c1298a0480e7019416c8002803f019400f80030c0a0fbc1f9807300ea02bc208840f0402272c16c86ea80eb01cc30283f300ca000c00485610b7216ec2da8a8312fe0eac53c81f9044227ac070821d09b6136447240738c0a0fcc1f78065003e00240398143015e0eac2f285b903f20884070865300ea0f3c04a949280eb04f4342816480e718141f7806500121044244840f090e0e9c0fc822100e6080403289bb01c2110c05840738402019407084430cfa02c44eb4065803e00241758605147201cc1f783f30442278c0478065015e1044207808b00e9019600482eb003e28e4039860507de0fcc11089e3011e28f41d5853f0006001c2b085b90b76292420d897501223be40328f0d01ea13645c840af8012018430480070ad61564041408b83ce0eac30283ef0822122c207848701160e72047c1430a5e072c208848b040223c44e0808b811602c2039c221011e0184004856d0b72007c06d81a1000e0bac03989751472278c20d80911771023e003800905d601cc4ba8a39003e018451f80af0a5e023c2df80830442278c048877b0f021b9c1af836101ce0f7451b84890916121c0e9830c81cf08a4781408f80120bac003807312ea0884047403d80120bac51f80030c12001c3b792370e321b5c14286dd148e3f3c522803d094d02be110800905d6001c30484a9009202264f18213011101ce00482eb1472007c001860901ee01cc02480af023e52440c08a3d067628640e3828307b21c3a057c00905d603dc51f801f00e653145248a390c12044408783ab147a1bdc50c80dd0dc2039c0579119239d039e758843f203102be0f08553235101ce3048007015e0444254401f80120bac003801f00e603a4078822101ce28e44ba89e3083603dc51f8fd1011300241758211011103de00480610b7615b2073c01f01cd03c60048007298a046ca38811881d301cc00f8009000e05ac08d811901b651c4110808f01cf0384001800905b20b6c80d8fdd1d66084c22089ea81c3000c00482d905b640da047c00905d628e44f1841b012202267578f0303c23c8a039c01f00120bac0308007011e02bc0398351147225d40448a3f0ada036c35d8a3d01f608844f18091024902ce0598a18811300241758a39000e02bc4ba808913c6024429f80e701d2286407c80e103c23a5a074c00905d628e400380af12ea278c048860909520a64a388bc708362eb40f08f0281cf28e44f1809100123b6c1098f22811314fc003800905d6)))) (q (q (ReplayFast.packedGroup 6 0x14cc9a8402b800e18242548561001a0184302802a804b03d400482eb002228f400680610c0a00940188039007a00ae1f7802b135500f600880070c1203d40128039094a00241758a3d001a018408985590a660d449a880fd0532286201cc00d002200241758a3d0062001c3028b6500c218241e8856b00ca0fcc0419351002a091a018c60516ca182422c83f30ac216ec2dc810507a24a5c120402580120bac0088a3d001a01843048007009217a4254856d01ee04144ba824102060ce450c401180120bac00889e3004a179c2de85c10b7e28e41208a4906c200c433c8699148500c600482eb0022278c01285bd0b82090419c8a1906be16fc524800712ea0cbc2da8a3f0bca181403082e90b3e00340428003007a3f4446c82830fde0132012c00905d600444f1800d00c22fb45248025010600c451c80390922030452181e90cf209dc4cf403980120bac0188a390022278c5f68a49001a01844d580a302fa02ac08884d70332267c0658a4280630184012808308d20024175801113c62fb45248785001a02140038113015a1214241847f09be15b451988f1148628dc4ba8a3f032608ec2bb832f0b6600c448e803725ba4c1c3da87e902f20e944a1851d011d00de51b85ff0c0a017c0348b6f03fe2702018c1930a4a00d42f092cb0dd9009600482eb0022278c5f68a490006001c289852f0a5a14ac1a88a4514660acc0188a190652009401b809d09be23c40228975292a00d40ea80f901860bfc6c6403780120bac003852f06a200444f18bed149200c450c8329004a182429686f30a520034030860513564f2404c84a7048215b41ae803907dd00c600482eb0022278c19c803080230034042800905d6001c103801128e251cc5248975008e144c297852d06a229141598037053203d40268be90fd900de008800d040e51cc054804700620d7400480070a5e14a42de80a1055a018430284e9039e15ac1f893bb01d900c6294852f000e00dc0188292806f14a4297800709e20a54018c2b501dd0046103800d00120bac0308011123a14bc01880470b8205340418343006d011e03080a9055a16f4041403180120bac0df401180120bac50c8325040e003400180610c12001c0918191054a004408c8b2d02fa42645248785004a020c01880370ada0a140d58a3f133e169402084fd0de63eec1098209246e236c92382ef03de063c4e040418012010410991e50aaa40d2020c2132371009607a800300120bac030851309de13c427585290a5a14ac2b5826b148a28cc51f86dd004a011c0208ffd22ee154c8b14047a01a467c2a9918a80830a941d983b105fd009605d90bb07664312008c00905d628640018061000e004407c8283050e25d458a85c11492009401b808309d21a0487a403780120bac5248207001a0184018856d147e3f4420d867b1472120c52140318c0a3104228848b0149009658a800d0c1218140248b65006e1432008c325000606d47948f3f1ec608340128f3f054a06440918003000e181412d826504c23d940ca801101de1b5c024872506c500961528191029207bc30f81948023001c12d84c501dd003600482eb000e004402080252922011c1a88975001a286407c822113c60b0410b821127a10036023800905d6010406789e3053200340308025015a28cc2de80310bfe181417d83f1072628dc2b584a100ee0df451d4047804a0104018800d0006002403080c905b2022c04882830c5207e422781dd04423942012c0410022003401285c50442011c05880c8808f003401880250442115400f85c50082004400482eb015e278c16082170422029a012c04100620044006800300120bac30480070bfe01b40498067012e125403c84a50a7e00940c5839300d60d4451e8975146e02bc519851b0b5a11cc05f8f2d1eae3a4c64e8211008e058405940bf8082000c1bf8009073e3a547c592011eb102ce2c2956080d70044003806d0082032403580cf01630344045c00300120b6404540af800e02bc1a84097801a019c018806508c901d63048007118a1bd400a844a80d72b34105892880cf001c008806d008200c4006800905d6018430485ff089e0ea411082230106055ca8a84a51f421dec14c80bf00d6019c1a889e3159a1022033c2210082004406480e1042e0342020c011001a001c04b8031001a01842de8041089e0722020c011001a16f40308041033202b40188067090a120c03281cd09fa031c03a406797ce0032020c00d0b7a004400380670232061c1b0835f00c202b40e88045090a0102033c00d00c202b4018801100ce17c42428483089e019402284fd01620adc0e88361180902c602281cd280201d6061830080cf00342de8061008306240414031844200440068061000e00c40338049008201d404bc0d3023501d62de81c908bd019e006800900c21824003801f0bd230f422f404180620034912800905d600340088031008201d40018283012e182400385e900cd025e003835114320a6404b85bd0b8a02be51e80fb12e9025e030860908be07744ea86f080eb00340c6800905d603244f18a3f04223a5c74585551d3d010600680310b86118a018c031001a12042ff847f0726120c242818d000600241758609000e089403a8727178e0a64020808714322784045c0b30121022631180e080eb0124018800d0902) (q (ReplayFast.packedGroup 6 0x480a021c6a70085001e5ec80070062560c311800f00da54fc30e80cd1bfd01b600b861d22d1001e3148bd9000e2eba035c86309560e5c1fa8b7880cf0b6484040078062001c01880672b05001e02980232b0215443d0885124361874003406780a6019a00fc6a3003d019e01193b880633c3c0188cf080bf015401182110f6100c63148030807f004c0078b66807318740714031aa7e00fc1018031002e003c01c86231bd6105c1e184c7072100e660d805f0006188c777917302c24422018d53f0c822d9402c953f007e080c01c8067006201ac036879d0c461fe47778d831e2e02549a58f1c80db00740018d7880d7016401182110f3a202430e84990c4645a404a91d08063016432080310c46360c78b801d0772070ca95938d03ce07cc31683f51e3a1c8478f40318c820ddc8ce862d02b6187401b80310d3e189c8ef406798363b1202fc4570bca0f2402f403faa7e43ec01f80170026003c033806916cd00fea9f90fb007e01ac00e8023037501aea9f90fb00b21e7440486230c3a2e7c9ad81f11cf900fea9f90fb00d200fc0118bae80d30ddc03e8005001500fea9f90fb007e019e30e8066807f00e4a9f90fb00b21e74404952b107e219c1c48069170e084430e8e7f03e200fa034c64106ee1a7c0aa803080cf39840308eea807f00fc0ef82d922710196311953c80c3004c8e2405fa8ba4d0a026c61d229900e6311861d232247042b38039000a2f1c31391da8093078c0a340478d46130c96f922b09ea13a42ae814100120542022c1f126ed010e2ae93a4807b184c01e404188524b52001c00303e900f60018b8e8073000c1a940378006465201ac003242500ce00193268017000c005403180061832015c02b036606e45f8402b802e47cc0d89354805318a461140258276130c06c807d053a078c0f68c1909e62bb40f28082803f000c586401580064922008c6a5104900360018f2680130f340ed400783b2001c8d6843f2321001e221844122f5000e0018089000d000e003800305b20242003c00d00120bac0038011147a009400f83ab005200ac3bd8a49002a00c450c81210dc21cfa00ac00905d600a4015877b1492004451e803304aa1b8400a928f143100ce014800900561dec008801f07560bac51c800d006605f411c8a49083619e426b8a42806700a4004802b0ef60bac00f8a39004a3eb40c2833f083500ae014801f004a00241758011147a00340018609000e00ac50c803314921b8401a85bb02fe12a451f80871f66154c7cc403580120bac0088a3d003e00ac50c800d005200cc52486e10756009400381210e7d00ce00485c70efa0d040544029803e00440068609005200ac37b85c70ef20904054402b801a00c40bf803880531b5c00482eb003e28e4008800d010a1824003802914921bdc3788031067600e40878351005602640a784d711e2267c0218a43006619e46e78db9038a2d82015c00905d6003400f80291492004451e8a390b52021403089e3014a106c196923711ae216c08b8a33091e14dc041402980121e045f685ea803f0044006800900c21824014801f26a21bdc3eb85c3294e0d0c15680830a7601d200fc00905d600a450c8025002228f40068007006a2924370802b08b2171400f80490242067a015c00905d6004451e8029143200d452486e10b561e14015800d010a01840ab8a330a2e01040898083031a00f42348485090611fc51f89e311e2290c51b8037032608ec2bb92dc808300241758a19004a004400180610c12001c29d8533023a12940438fb31f3215ac04640358b861dea015c00905d600a4522802b123a004451e8a190dbe00340308007006a048404f89e3007a04c4089403d802200241758609000e06342f48049008228fa01ac00905d6004451e802914321b7c01285f4805700241758011147a286436f8025000e048c08e85f48053009400482eb002228f40068003000e00a404f809b067600e44f188f1294e043c1168a4906a21e14196802b052a301400a82b5133e010c522825513fa00cc0b982611b7900ae00482eb002228f400380290072043c1a8851b001a027c4f1833b294e292419685ab013623c411685c5004a021403086090dae4d440ab8a3308f600d405a87b5017a233c432876d09c612542a0856b147d00a6012800905d6004451e800d010a0184304800712ea16b401494a714920cbc02687ef11b200ac36b9351246e0054149811b0a76044c2f48623009100ae003935d053100a600482eb002228f400389750b5a009400680850c120c6c1b0833d067205ec52489e3055a1fbc46c802b0532046c03984a9147e04c4006800900c2044c10c804901ba010410984d90052407c2aa91a48057292451e85ad0dae48dc33d951d1485009600482eb002228f4006800300c2182400380f5004a0a0c50c82990baa00ac01c80af00620ae421c818d0bd24d441498a3f0a760b1c1ae83391f7608644f180a101ba084c05c84db03fa05a473c91a51382250c0378ae280730a643048b1506761bc400a8292806308f4054402b80120bac00180250506286400680610c0a00ac01883f30ad616ec11e8104806303d400482eb000600941418a190532004400680610c12044c9a880150a760a4c19d80ae805703d400482eb000600941418a190532004400680610c12001c252802b0226) (ReplayFast.packedGroup 5 0x10402884ab2ace00c48a0854f05b6187402b921904ca4762005c00b17c2018a00ed53f003a00a478780030c3a188c5cf80611cf9007602480471e1e18740219539007607cc04091d72356007401a403b808e070c70280eb1be500d600793468057105496380228053115c0068069000600ac01485c1170100ae1b98035161e016a012cb0f020d008e025802b004a008c1b392fa804700ec117802280c704a404140238046142c01d40518852014202cc005001e0162027c00504ae486440b84ab109e013a02fc7a32ab1016e22b80690006035202cc01b00d5014e00a8005250254542138be11889014626792d4809f4f141f14019842e0062004c0130011013603f8070808f54e402680472b0501368648047809203348a08039002235ac00a40398072011a024c01117b2228c008c011007d011e85b8617216500ce06c80328087017402c9010807f00fc762863321c500fe311861f16c500c630e88b4805b373c30b8dca805710541154029800a00b2013c0d700290096a5882268047105411a4017800a47f2008c0d90021002e2298736800f18740128023000e005c1bc800b01b2005e0078013002e37e48b080291cea02e4013800501be4dfa013c629230d009631480250c3a00c48bd802323421a9c06c882520e90096314861d2282008ca9c8025004e51bc015806d002a461a015d46f002a3e12012c2d900ba0092014c03322c1008ea9c80230052017c00382830aa2016c16c900b25ce4da46ae40298c3a188c89c40238c3a41c401980230c52187402140238c3a008c00a89ce804718a4015802301fe54e2011c02b00be001c02380150046099412d805d1cce3e148c980350d3e17f405b80491bda007401f8028809304bc5e9944b01de06f41d6815f0956119a023c00900bd010e00b8015229900ae31480151a79008e02e802a80130144004879d0ff2008a01fc2d9004b1e7406288172429008e02781ad159500260db81b3033601ea003d539001203640034009975e18a4011800f0012001c01281010986054c0a38421007d009600b800f0345008e314914100a6008c00480070c460194313879b240e18748ed806309f23e7c5ad8b7723b100263148031000e012402f80670026005c021805300461a9c0368627009a130c91584a50a7e158c2698009004a0e441fa804702da0a0c08693d30f85011e7c480471c3501363538623009a20948b9406d86f200d2033c04900a6008c033405f8062560a024c62900be01b4003806f09860122037c017007101b602f8013002e001c026861d1cce011c0b8405f8062560c02f861d088244e202fc02300a6084402f936d0296))) (q (ReplayFast.packedGroup 4 0x3e006955b001e004c01892c70032559c1f480248033004c002807d000e3e5c8a0912d2a7201645e1805f1b99003e002801300fa00340038f97225a262cab3868b2a7201645cb400da676004c0038f9702de0014859904121ce01f46e5800f2ace003409690e3173e0064724400f800e3e5c00e90e920820014009816f216601f46e5800f225a006c02e9346803b004c99d80071f2e439c820816f2166001400f803721c20024ab34013800e507485f8007283a185c8614007800e00747cb40118a9e0b6c0274009a2820024aac953880130f6c02388030fe600440048048802337049a590a68013200c44687f31012213c3d683db008e07cc321805d007e000c9ba83ff0026002497a802f179e0132005c1f30c2900261328044800700ac0138bdd0056000c00481f3005a003c0058021005200d2005c00b0996014a004c02b002200247b190b700664362004c02b000600249b181f32a724f9c30b801b1ebd00a601093e700763a8a004c0111b92370c0b780148007011c0048003005100ee02a93da806b4f9c7eb403381fe3f5a018c375007900ae015941b218500ae9168621217d00a65e58038803b05bc01c400d88ae00940064009801a011a003c009000e3c3a004c033001200ac00e400997b23c3c00e80292ace1874004955c8053) (q (ReplayFast.packedGroup 2 0x1c0078fc30026001403e80170046559c345800d000e45047cb912d04ca017407980111ba90006003800f1f860014009807d0032000c005914104ca004c003912d000a441400e80010036358c6ea947b006e0024842401ba2820994003912d003651ec711401d800e3f52001c0070006450200cd55b0019) (ReplayFast.packedGroup 0 0xab280151f2e05bc01c803f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42278 : (runProg 6 (evenMask 217) (s42278,get4 s42278 0) p42278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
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
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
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
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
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
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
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
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h57 h66 h67 h69 h74 h77 h82 h83 h85 h89 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s42278 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3515,(R Z7453 u77 77),(R u1 Z4 1)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4434,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1936,Z5592,Z1936,Z1936⟩,⟨(R u113 Z2515 113),(R Z6871 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3759,(R (R Z7546 u82 82) u116 116),(R (R Z298 u66 66) u69 69)⟩,⟨Z1372,Z4642,Z1372,Z1372⟩,⟨(R u112 Z2061 112),(R Z6126 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u51 Z2805 51),(R Z7025 u116 116),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z530,Z4038,(R Z7689 u89 89),Z530⟩,⟨(R u32 Z1534 32),Z4924,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2233,(R (R Z6436 u83 83) u119 119),Z2233,Z2233⟩,⟨Z3077,Z7147,Z3077,Z3077⟩⟩,⟨⟨(R Z771 u77 77),Z4226,Z7773,(R Z771 u77 77)⟩,⟨Z1727,Z5167,Z1727,Z1727⟩,⟨(R u48 Z2361 48),Z6743,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3261 u119 119),Z7360,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3575,(R Z7471 u77 77),(R u1 Z99 1)⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z4484,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z1963,Z5757,Z1963,Z1963⟩,⟨(R u51 (R u49 Z2587 49) 51),(R (R Z6932 u77 77) u82 82),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3847,(R (R Z7579 u83 83) u89 89),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1414 32),Z4692,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2110,(R Z6272 u116 116),Z2110,Z2110⟩,⟨(R u113 Z2927 113),(R (R Z7068 u77 77) u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z564 u67 67),Z4082,(R (R Z7706 u89 89) u116 116),(R Z564 u67 67)⟩,⟨(R u32 Z1575 32),Z4985,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2255 48),Z6534,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7168 u119 119),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z900,Z4274,(R Z7797 u116 116),Z900⟩,⟨(R u51 Z1782 51),Z5223,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2402 48),Z6778,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3327,(R Z7385 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z187,Z3654,(R (R (R Z7495 u82 82) u83 83) u116 116),Z187⟩,⟨(R u96 Z1235 96),Z4536,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1993,Z5990,Z1993,Z1993⟩,⟨(R u113 Z2724 113),(R (R Z6955 u82 82) u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z386,Z3873,(R Z7600 u83 83),Z386⟩,⟨(R u96 Z1452 96),Z4740,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2170,(R (R Z6334 u77 77) u119 119),Z2170,Z2170⟩,⟨Z2985,(R (R Z7091 u82 82) u119 119),Z2985,Z2985⟩⟩,⟨⟨Z626,Z4142,(R (R Z7727 u89 89) u119 119),Z626⟩,⟨(R u96 Z1607 96),Z5063,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2301,Z6610,Z2301,Z2301⟩,⟨Z3165,(R (R Z7309 u82 82) u89 89),Z3165,Z3165⟩⟩,⟨⟨Z991,Z4326,(R (R Z7819 u116 116) u119 119),Z991⟩,⟨Z1845,Z5258,Z1845,Z1845⟩,⟨(R u112 Z2434 112),(R (R Z6807 u83 83) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3424,(R (R Z7406 u77 77) u82 82),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z258,Z3701,(R Z7523 u82 82),Z258⟩,⟨Z1312,Z4586,Z1312,Z1312⟩,⟨(R Z2026 u119 119),Z6066,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2776,(R Z6995 u116 116),Z2776,Z2776⟩⟩,⟨⟨(R u74 Z491 74),Z3978,(R (R Z7618 u83 83) u116 116),(R u74 Z491 74)⟩,⟨Z1489,Z4779,Z1489,Z1489⟩,⟨Z2210,(R (R Z6386 u82 82) u119 119),Z2210,Z2210⟩,⟨Z3018,(R (R Z7122 u89 89) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R Z697 u10 10),Z4186,(R Z7748 u116 116),(R Z697 u10 10)⟩,⟨(R u96 Z1645 96),Z5110,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2332,(R Z6717 u82 82),Z2332,Z2332⟩,⟨Z3208,(R Z7327 u83 83),Z3208,Z3208⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4374,Z7847,(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5298,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u48 Z2471 48),(R Z6837 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3454,(R (R Z7435 u77 77) u89 89),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3524,(R (R Z7457 u77 77) u119 119),(R u65 Z32 65)⟩,⟨(R u21 Z1149 21),Z4444,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1948,Z5694,Z1948,Z1948⟩,⟨(R u113 Z2519 113),(R Z6886 u77 77),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z309,Z3763,(R Z7551 u82 82),Z309⟩,⟨Z1380,Z4654,Z1380,Z1380⟩,⟨(R u112 Z2070 112),Z6142,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2841,Z7035,Z2841,Z2841⟩⟩,⟨⟨(R Z536 u9 9),Z4052,(R (R Z7693 u89 89) u119 119),(R Z536 u9 9)⟩,⟨(R u96 Z1548 96),Z4932,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2237,(R Z6446 u83 83),Z2237,Z2237⟩,⟨Z3088,(R Z7152 u116 116),Z3088,Z3088⟩⟩,⟨⟨Z775,Z4234,(R Z7778 u119 119),Z775⟩,⟨(R (R Z1736 u33 33) u50 50),Z5183,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2375 112),(R Z6764 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7368,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,(R (R (R Z7475 u77 77) u116 116) u119 119),(R u1 Z103 1)⟩,⟨(R u32 Z1203 32),Z4496,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1969,Z5879,Z1969,Z1969⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6939 u77 77),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3859,(R (R Z7583 u83 83) u89 89),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1424 32),Z4706,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2135,Z6287,Z2135,Z2135⟩,⟨Z2946,(R Z7074 u77 77),Z2946,Z2946⟩⟩,⟨⟨(R Z588 u10 10),Z4098,(R Z7710 u89 89),(R Z588 u10 10)⟩,⟨(R u32 Z1579 32),Z5001,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2269 112),Z6549,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3134,(R (R Z7294 u77 77) u83 83),Z3134,Z3134⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4286,Z7801,(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5235,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2406 48),(R Z6791 u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3337,Z7391,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3661,(R (R Z7499 u82 82) u83 83),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1242 96),Z4550,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1999,(R Z6006 u116 116),Z1999,Z1999⟩,⟨Z2750,(R (R Z6965 u83 83) u116 116),Z2750,Z2750⟩⟩,⟨⟨Z395,Z3877,(R (R Z7606 u83 83) u116 116),Z395⟩,⟨Z1463,Z4756,Z1463,Z1463⟩,⟨(R u74 Z2178 74),(R Z6347 u77 77),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2991,(R Z7097 u83 83),Z2991,Z2991⟩⟩,⟨⟨Z633,Z4152,(R Z7731 u89 89),Z633⟩,⟨(R u32 Z1630 32),Z5067,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2307,(R Z6630 u116 116),Z2307,Z2307⟩,⟨Z3181,(R (R Z7314 u82 82) u116 116),Z3181,Z3181⟩⟩,⟨⟨Z999,Z4336,Z7824,Z999⟩,⟨Z1853,Z5262,Z1853,Z1853⟩,⟨Z2453,(R Z6811 u83 83),Z2453,Z2453⟩,⟨Z3433,(R (R Z7410 u77 77) u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z263,Z3708,(R Z7531 u82 82),Z263⟩,⟨Z1325,Z4600,Z1325,Z1325⟩,⟨Z2030,(R Z6086 u119 119),Z2030,Z2030⟩,⟨Z2781,Z7004,Z2781,Z2781⟩⟩,⟨⟨(R u74 Z504 74),Z3990,(R (R Z7622 u83 83) u116 116),(R u74 Z504 74)⟩,⟨(R (R Z1516 u77 77) u85 85),Z4814,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2218,(R Z6410 u83 83),Z2218,Z2218⟩,⟨Z3032,Z7129,Z3032,Z3032⟩⟩,⟨⟨(R Z721 u77 77),Z4196,(R (R Z7755 u116 116) u119 119),(R Z721 u77 77)⟩,⟨(R u96 Z1650 96),Z5138,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2343 u77 77),Z6726,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3232,(R Z7331 u83 83),Z3232,Z3232⟩⟩,⟨⟨(R u21 Z1096 21),Z4386,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1900,Z5304,Z1900,Z1900⟩,⟨(R u112 Z2476 112),(R Z6842 u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3460,(R (R Z7439 u77 77) u89 89),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3555,(R (R Z7462 u77 77) u116 116),(R u1 Z39 1)⟩,⟨(R u21 Z1160 21),Z4454,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1954,Z5720,Z1954,Z1954⟩,⟨(R u113 Z2554 113),Z6892,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z320,Z3823,(R (R Z7555 u82 82) u116 116),Z320⟩,⟨Z1405,Z4668,Z1405,Z1405⟩,⟨(R u112 Z2076 112),(R Z6153 u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2866,(R Z7057 u89 89),Z2866,Z2866⟩⟩,⟨⟨Z545,Z4062,(R Z7697 u89 89),Z545⟩,⟨(R u96 Z1558 96),Z4940,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2241,(R Z6502 u89 89),Z2241,Z2241⟩,⟨Z3101,Z7156,Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4246,(R (R Z7783 u116 116) u119 119),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1760 u66 66),Z5196,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2385 112),Z6769,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7375,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z152,Z3618,(R Z7480 u77 77),Z152⟩,⟨(R u32 Z1212 32),Z4510,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1973,Z5958,Z1973,Z1973⟩,⟨(R u51 Z2637 51),(R Z6945 u77 77),(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨Z375,Z3863,(R (R Z7587 u83 83) u89 89),Z375⟩,⟨(R u32 Z1431 32),Z4722,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2144,(R (R Z6307 u77 77) u89 89),Z2144,Z2144⟩,⟨Z2965,(R Z7080 u77 77),Z2965,Z2965⟩⟩,⟨⟨(R u74 Z595 74),Z4114,(R Z7715 u89 89),(R u74 Z595 74)⟩,⟨(R u96 Z1599 96),Z5007,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2279 112),Z6566,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3152,(R Z7299 u77 77),Z3152,Z3152⟩⟩,⟨⟨(R u51 Z945 51),Z4296,(R Z7808 u119 119),(R u51 Z945 51)⟩,⟨Z1821,Z5247,Z1821,Z1821⟩,⟨(R u48 Z2410 48),(R Z6796 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3385,Z7395,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3670,(R (R Z7514 u82 82) u89 89),(R u1 Z201 1)⟩,⟨Z1250,Z4562,Z1250,Z1250⟩,⟨Z2007,Z6038,Z2007,Z2007⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6970 u83 83),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z403,Z3881,(R Z7610 u83 83),Z403⟩,⟨Z1476,Z4768,Z1476,Z1476⟩,⟨Z2183,(R (R Z6358 u82 82) u89 89),Z2183,Z2183⟩,⟨Z2996,(R (R Z7101 u83 83) u116 116),Z2996,Z2996⟩⟩,⟨⟨(R Z643 u9 9),Z4162,(R Z7737 u119 119),(R Z643 u9 9)⟩,⟨(R u32 Z1634 32),Z5071,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2313,(R (R Z6658 u116 116) u119 119),Z2313,Z2313⟩,⟨Z3190,(R Z7318 u82 82),Z3190,Z3190⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4346,(R (R Z7833 u116 116) u119 119),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1866,Z5266,Z1866,Z1866⟩,⟨(R u48 Z2460 48),(R Z6815 u83 83),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3439,(R (R Z7416 u77 77) u83 83),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z272,Z3716,(R Z7536 u82 82),Z272⟩,⟨(R u74 Z1349 74),Z4614,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2039 48),(R Z6109 u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2785,Z7014,Z2785,Z2785⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4006,(R Z7626 u83 83),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1520 32),Z4906,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2225,(R Z6419 u83 83),Z2225,Z2225⟩,⟨(R Z3046 u115 115),Z7135,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z737,Z4206,(R Z7763 u119 119),Z737⟩,⟨(R u96 Z1658 96),Z5144,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2347 u77 77),(R Z6733 u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3236,(R (R Z7347 u89 89) u116 116),Z3236,Z3236⟩⟩,⟨⟨(R u21 Z1101 21),Z4402,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z1922 u69 69),Z5368,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u112 Z2481 112),(R Z6852 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3467,(R (R Z7443 u77 77) u89 89),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3561,(R Z7466 u77 77),(R u1 Z89 1)⟩,⟨Z1167,Z4470,Z1167,Z1167⟩,⟨Z1958,Z5743,Z1958,Z1958⟩,⟨(R u51 (R u49 Z2577 49) 51),Z6898,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨Z334,Z3830,(R (R Z7561 u82 82) u119 119),Z334⟩,⟨(R (R Z1410 u83 83) u89 89),Z4682,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6243 u83 83),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z7062 u116 116),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨(R Z559 u67 67),Z4070,(R (R Z7701 u89 89) u119 119),(R Z559 u67 67)⟩,⟨Z1570,Z4957,Z1570,Z1570⟩,⟨(R u48 Z2248 48),(R Z6526 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3108,(R Z7160 u116 116),Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4258,(R Z7791 u119 119),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,Z5208,Z1765,Z1765⟩,⟨(R u112 Z2389 112),(R Z6773 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3321,Z7381,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z161,Z3635,(R Z7487 u77 77),Z161⟩,⟨(R u32 Z1219 32),Z4522,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1977,(R Z5977 u83 83),Z1977,Z1977⟩,⟨Z2647,(R Z6950 u82 82),Z2647,Z2647⟩⟩,⟨⟨Z380,Z3869,(R Z7594 u83 83),Z380⟩,⟨(R u96 Z1445 96),Z4733,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2166 74),(R Z6318 u77 77),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2973,(R Z7086 u82 82),Z2973,Z2973⟩⟩,⟨⟨(R u74 Z606 74),Z4126,(R (R (R Z7719 u89 89) u116 116) u119 119),(R u74 Z606 74)⟩,⟨(R u96 Z1603 96),Z5058,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2286 112),(R Z6586 u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3156,(R (R Z7303 u77 77) u119 119),Z3156,Z3156⟩⟩,⟨⟨(R u51 Z956 51),Z4310,(R Z7813 u119 119),(R u51 Z956 51)⟩,⟨Z1834,Z5253,Z1834,Z1834⟩,⟨(R u112 Z2430 112),(R (R Z6802 u82 82) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3394,(R (R Z7402 u77 77) u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3680,(R (R Z7519 u82 82) u89 89),(R u21 (R u1 Z211 1) 21)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4574,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2018,(R Z6050 u83 83),Z2018,Z2018⟩,⟨Z2769,(R Z6989 u89 89),Z2769,Z2769⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3885,(R (R Z7614 u83 83) u119 119),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u21 Z1483 21),Z4773,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2203,(R Z6370 u82 82),Z2203,Z2203⟩,⟨(R u51 Z3004 51),(R Z7105 u83 83),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z680,Z4172,Z7743,Z680⟩,⟨(R u32 Z1639 32),Z5093,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2319,Z6686,Z2319,Z2319⟩,⟨Z3201,(R Z7323 u83 83),Z3201,Z3201⟩⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z4358,(R (R Z7837 u116 116) u119 119),(R (R Z1040 u83 83) u116 116)⟩,⟨(R Z1870 u116 116),Z5280,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u48 Z2466 48),(R Z6830 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3447,(R (R Z7420 u77 77) u83 83),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z293,Z3735,(R (R Z7542 u82 82) u119 119),Z293⟩,⟨Z1362,Z4626,Z1362,Z1362⟩,⟨(R u48 Z2047 48),(R Z6114 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2795,(R Z7018 u119 119),Z2795,Z2795⟩⟩,⟨⟨Z518,Z4022,(R Z7630 u83 83),Z518⟩,⟨(R u32 Z1530 32),Z4916,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2229,(R (R Z6428 u83 83) u116 116),Z2229,Z2229⟩,⟨Z3052,(R Z7141 u119 119),Z3052,Z3052⟩⟩,⟨⟨Z748,Z4216,Z7769,Z748⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5152,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2351 48),Z6738,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3256,(R Z7351 u89 89),Z3256,Z3256⟩⟩,⟨⟨Z1137,Z4418,Z1137,Z1137⟩,⟨Z1929,Z5501,Z1929,Z1929⟩,⟨(R u113 Z2507 113),(R Z6863 u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3495,(R Z7448 u77 77),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3517,(R Z7454 u77 77),(R u1 Z8 1)⟩,⟨(R Z1145 u85 85),Z4436,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1937,Z5603,Z1937,Z1937⟩,⟨(R u113 Z2516 113),(R Z6872 u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z299 u66 66),Z3760,(R Z7547 u82 82),(R Z299 u66 66)⟩,⟨Z1374,Z4646,Z1374,Z1374⟩,⟨(R u112 Z2064 112),Z6130,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u51 Z2806 51),(R Z7027 u119 119),(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨Z531,Z4042,(R Z7690 u89 89),Z531⟩,⟨(R u32 Z1535 32),Z4926,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2234,(R Z6438 u83 83),Z2234,Z2234⟩,⟨Z3078,(R Z7148 u119 119),Z3078,Z3078⟩⟩,⟨⟨(R Z772 u77 77),Z4228,Z7774,(R Z772 u77 77)⟩,⟨Z1730,Z5173,Z1730,Z1730⟩,⟨(R u48 Z2362 48),(R Z6744 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3262 u119 119),Z7361,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,(R Z7472 u77 77),(R u1 Z100 1)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4486,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1966,Z5759,Z1966,Z1966⟩,⟨(R u51 (R u49 Z2588 49) 51),(R (R Z6933 u77 77) u83 83),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3848,(R (R Z7580 u83 83) u89 89),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1418 32),Z4694,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2131,Z6274,Z2131,Z2131⟩,⟨(R u113 Z2930 113),(R (R Z7069 u77 77) u83 83),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z565,Z4086,(R Z7707 u89 89),Z565⟩,⟨(R u32 Z1576 32),Z4996,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2259 48),Z6535,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7169 u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4278,Z7798,(R (R Z905 u17 17) u50 50)⟩,⟨Z1796,Z5224,Z1796,Z1796⟩,⟨(R u48 Z2403 48),(R Z6784 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3328,(R Z7386 u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3656,(R (R Z7496 u82 82) u83 83),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1236 96),Z4538,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1996,Z5994,Z1996,Z1996⟩,⟨Z2734,(R Z6956 u82 82),Z2734,Z2734⟩⟩,⟨⟨Z389,Z3874,(R (R Z7601 u83 83) u119 119),Z389⟩,⟨(R u96 Z1456 96),Z4742,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2171 74),(R Z6338 u77 77),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2988,(R Z7093 u82 82),Z2988,Z2988⟩⟩,⟨⟨Z627,Z4146,(R (R Z7728 u89 89) u119 119),Z627⟩,⟨(R u96 Z1608 96),Z5064,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2302,(R Z6613 u119 119),Z2302,Z2302⟩,⟨Z3175,(R Z7311 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z992,Z4330,(R Z7820 u116 116),Z992⟩,⟨Z1846,Z5259,Z1846,Z1846⟩,⟨(R u112 Z2435 112),(R Z6808 u83 83),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3425,(R (R (R Z7407 u77 77) u82 82) u119 119),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z260,Z3703,(R Z7524 u82 82),Z260⟩,⟨Z1314,Z4590,Z1314,Z1314⟩,⟨(R Z2027 u119 119),Z6070,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2777,Z6996,Z2777,Z2777⟩⟩,⟨⟨(R u74 Z497 74),Z3982,(R (R (R Z7619 u83 83) u116 116) u119 119),(R u74 Z497 74)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z4782,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2212,(R Z6393 u82 82),Z2212,Z2212⟩,⟨Z3026,(R Z7123 u89 89),Z3026,Z3026⟩⟩,⟨⟨(R u74 Z714 74),Z4190,Z7752,(R u74 Z714 74)⟩,⟨(R u96 Z1646 96),Z5122,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2333,(R Z6718 u83 83),Z2333,Z2333⟩,⟨Z3210,(R (R Z7328 u83 83) u119 119),Z3210,Z3210⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4378,Z7848,(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5299,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u112 Z2472 112),Z6839,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3455,(R (R Z7436 u77 77) u89 89),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3525,(R Z7458 u77 77),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u21 Z1151 21),Z4446,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1950,Z5695,Z1950,Z1950⟩,⟨(R u113 Z2520 113),(R Z6887 u82 82),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z310,Z3764,(R (R Z7552 u82 82) u116 116),Z310⟩,⟨Z1383,Z4658,Z1383,Z1383⟩,⟨(R u112 Z2071 112),(R Z6146 u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2844,(R Z7053 u77 77),Z2844,Z2844⟩⟩,⟨⟨Z537,Z4054,(R Z7694 u89 89),Z537⟩,⟨(R u96 Z1549 96),Z4933,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2238,(R Z6494 u89 89),Z2238,Z2238⟩,⟨Z3094,Z7153,Z3094,Z3094⟩⟩,⟨⟨Z777,Z4236,Z7780,Z777⟩,⟨(R (R Z1737 u33 33) u50 50),Z5184,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2376 112),(R Z6765 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7369,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R (R Z7476 u77 77) u116 116),(R u1 Z104 1)⟩,⟨(R u32 Z1206 32),Z4498,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1970,Z5951,Z1970,Z1970⟩,⟨(R u51 Z2633 51),(R Z6941 u77 77),(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z353,Z3860,(R (R (R Z7584 u83 83) u89 89) u119 119),Z353⟩,⟨(R u32 Z1425 32),Z4710,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2136,(R (R Z6293 u77 77) u82 82),Z2136,Z2136⟩,⟨Z2958,(R Z7075 u77 77),Z2958,Z2958⟩⟩,⟨⟨Z590,Z4102,(R Z7711 u89 89),Z590⟩,⟨(R u32 Z1580 32),Z5003,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2273 112),Z6550,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3135,(R (R Z7296 u77 77) u89 89),Z3135,Z3135⟩⟩,⟨⟨Z941,Z4288,(R Z7803 u116 116),Z941⟩,⟨(R (R Z1817 u67 67) u115 115),Z5236,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2407 48),(R Z6792 u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3339,(R Z7392 u119 119),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3665,(R (R Z7500 u82 82) u83 83),(R u1 Z195 1)⟩,⟨(R u96 Z1244 96),Z4554,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2001,(R Z6014 u119 119),Z2001,Z2001⟩,⟨Z2754,(R Z6966 u83 83),Z2754,Z2754⟩⟩,⟨⟨Z398,Z3878,(R Z7607 u83 83),Z398⟩,⟨Z1466,Z4757,Z1466,Z1466⟩,⟨(R u74 Z2180 74),(R (R Z6349 u82 82) u83 83),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2993,(R Z7098 u83 83),Z2993,Z2993⟩⟩,⟨⟨Z634,Z4154,(R Z7732 u89 89),Z634⟩,⟨(R u32 Z1631 32),Z5068,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2308,(R Z6638 u119 119),Z2308,Z2308⟩,⟨Z3182,(R Z7315 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z1005,Z4338,(R Z7827 u119 119),Z1005⟩,⟨Z1857,Z5263,Z1857,Z1857⟩,⟨(R u48 Z2456 48),(R (R Z6812 u83 83) u116 116),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3434,(R (R (R Z7412 u77 77) u83 83) u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z264,Z3710,(R (R Z7533 u82 82) u116 116),Z264⟩,⟨(R Z1328 u10 10),Z4602,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2032 48),Z6090,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2782,Z7009,Z2782,Z2782⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3994,(R (R Z7623 u83 83) u119 119),(R u74 (R Z506 u66 66) 74)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z4854,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2219,(R Z6413 u83 83),Z2219,Z2219⟩,⟨Z3035,(R Z7131 u116 116),Z3035,Z3035⟩⟩,⟨⟨Z724,Z4198,(R Z7757 u116 116),Z724⟩,⟨(R u96 Z1652 96),Z5139,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2344 u77 77),Z6728,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3233,(R Z7344 u89 89),Z3233,Z3233⟩⟩,⟨⟨(R u21 Z1098 21),Z4390,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1911,Z5305,Z1911,Z1911⟩,⟨(R u112 Z2477 112),(R Z6844 u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3462,(R (R (R Z7440 u77 77) u89 89) u119 119),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3557,(R Z7463 u77 77),(R u1 Z41 1)⟩,⟨(R u21 Z1161 21),Z4458,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1955,Z5727,Z1955,Z1955⟩,⟨(R u113 Z2556 113),(R Z6895 u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z322,Z3826,(R (R Z7557 u82 82) u119 119),Z322⟩,⟨(R (R Z1407 u83 83) u89 89),Z4670,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2079,(R Z6154 u119 119),Z2079,Z2079⟩,⟨Z2882,Z7058,Z2882,Z2882⟩⟩,⟨⟨Z548,Z4064,(R Z7698 u89 89),Z548⟩,⟨(R u96 Z1559 96),Z4945,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2242,(R (R Z6510 u89 89) u116 116),Z2242,Z2242⟩,⟨(R Z3103 u116 116),Z7157,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4248,(R Z7784 u116 116),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1761 u66 66),Z5197,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2386 112),Z6770,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7376,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z158,Z3619,(R Z7482 u77 77),Z158⟩,⟨(R u32 Z1215 32),Z4514,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1974,(R Z5970 u77 77),Z1974,Z1974⟩,⟨(R u51 Z2638 51),(R (R Z6946 u82 82) u83 83),(R u51 Z2638 51),(R u51 Z2638 51)⟩⟩,⟨⟨Z377,Z3864,(R (R Z7591 u83 83) u116 116),Z377⟩,⟨(R u32 Z1432 32),Z4726,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2159 u10 10),(R Z6310 u77 77),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7081 u77 77),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z600,Z4118,(R Z7716 u89 89),Z600⟩,⟨(R u96 Z1600 96),Z5043,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2280 112),Z6574,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3153,(R Z7300 u77 77),Z3153,Z3153⟩⟩,⟨⟨(R u51 Z946 51),Z4298,Z7809,(R u51 Z946 51)⟩,⟨Z1822,Z5248,Z1822,Z1822⟩,⟨(R u48 Z2411 48),(R Z6797 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3388,Z7397,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3674,(R (R (R Z7516 u82 82) u89 89) u116 116),(R u1 Z205 1)⟩,⟨Z1255,Z4566,Z1255,Z1255⟩,⟨Z2010,(R Z6042 u77 77),Z2010,Z2010⟩,⟨Z2762,(R Z6982 u89 89),Z2762,Z2762⟩⟩,⟨⟨Z404,Z3882,(R Z7611 u83 83),Z404⟩,⟨(R u21 Z1477 21),Z4769,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2189,(R Z6361 u82 82),Z2189,Z2189⟩,⟨Z2997,(R Z7102 u83 83),Z2997,Z2997⟩⟩,⟨⟨(R Z644 u9 9),Z4164,Z7739,(R Z644 u9 9)⟩,⟨(R u32 Z1636 32),Z5072,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2314,(R (R Z6660 u116 116) u119 119),Z2314,Z2314⟩,⟨Z3191,(R Z7319 u82 82),Z3191,Z3191⟩⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z4350,(R Z7834 u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨(R Z1867 u116 116),Z5267,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u48 Z2461 48),(R Z6816 u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3443,(R (R (R Z7417 u77 77) u83 83) u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z287,Z3718,(R Z7539 u82 82),Z287⟩,⟨(R u74 Z1352 74),Z4616,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2041 48),(R Z6110 u77 77),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2786,Z7015,Z2786,Z2786⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4010,(R (R Z7627 u83 83) u119 119),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1521 32),Z4907,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2226,(R Z6422 u83 83),Z2226,Z2226⟩,⟨(R Z3047 u115 115),Z7138,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z738,Z4210,(R Z7764 u119 119),Z738⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5145,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2348,(R Z6734 u82 82),Z2348,Z2348⟩,⟨Z3249,(R Z7348 u89 89),Z3249,Z3249⟩⟩,⟨⟨(R u21 Z1102 21),Z4406,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z1923 u69 69),Z5455,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u112 Z2483 112),(R Z6857 u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3488,(R Z7445 u77 77),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3564,(R Z7467 u77 77),(R u1 Z90 1)⟩,⟨Z1173,Z4474,Z1173,Z1173⟩,⟨Z1959,Z5744,Z1959,Z1959⟩,⟨(R u51 (R u49 Z2578 49) 51),Z6923,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨Z335,Z3831,(R (R Z7562 u82 82) u119 119),Z335⟩,⟨(R Z1411 u83 83),Z4686,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6254,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2892 u116 116),(R Z7064 u119 119),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R Z560 u67 67),Z4074,(R Z7703 u89 89),(R Z560 u67 67)⟩,⟨Z1572,Z4971,Z1572,Z1572⟩,⟨(R u48 Z2249 48),(R Z6529 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3109,(R Z7161 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4262,(R Z7792 u119 119),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1770,Z5211,Z1770,Z1770⟩,⟨(R u112 Z2390 112),(R Z6775 u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3323,Z7382,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z184,Z3637,(R Z7488 u77 77),Z184⟩,⟨(R u32 Z1221 32),Z4526,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1988,(R Z5978 u83 83),Z1988,Z1988⟩,⟨Z2648,(R Z6951 u82 82),Z2648,Z2648⟩⟩,⟨⟨Z382,Z3870,(R Z7595 u83 83),Z382⟩,⟨(R u96 Z1446 96),Z4734,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2167,(R Z6322 u77 77),Z2167,Z2167⟩,⟨Z2978,(R Z7087 u82 82),Z2978,Z2978⟩⟩,⟨⟨Z616,Z4130,(R (R Z7720 u89 89) u116 116),Z616⟩,⟨(R u96 Z1604 96),Z5059,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2287 112),Z6594,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3157,(R Z7305 u77 77),Z3157,Z3157⟩⟩,⟨⟨(R Z957 u17 17),Z4314,Z7815,(R Z957 u17 17)⟩,⟨Z1840,Z5254,Z1840,Z1840⟩,⟨(R u112 Z2431 112),(R Z6803 u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3395,(R (R Z7403 u77 77) u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3684,(R (R Z7520 u82 82) u89 89),(R u1 Z212 1)⟩,⟨Z1307,Z4578,Z1307,Z1307⟩,⟨Z2021,(R Z6058 u89 89),Z2021,Z2021⟩,⟨Z2771,(R Z6990 u89 89),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z447 65),Z3886,(R Z7615 u83 83),(R u65 Z447 65)⟩,⟨(R u21 Z1484 21),Z4774,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2204,(R Z6374 u82 82),Z2204,Z2204⟩,⟨Z3005,(R Z7106 u83 83),Z3005,Z3005⟩⟩,⟨⟨(R Z692 u10 10),Z4174,Z7745,(R Z692 u10 10)⟩,⟨(R u32 Z1642 32),Z5097,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2326,(R Z6694 u119 119),Z2326,Z2326⟩,⟨Z3205,(R Z7324 u83 83),Z3205,Z3205⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z4362,(R (R Z7838 u116 116) u119 119),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1871,Z5286,Z1871,Z1871⟩,⟨(R u48 Z2467 48),(R Z6831 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3449,(R (R Z7421 u77 77) u83 83),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3741,(R Z7543 u82 82),(R (R Z294 u66 66) u69 69)⟩,⟨Z1363,Z4630,Z1363,Z1363⟩,⟨(R u48 Z2048 48),(R Z6118 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2796,(R Z7022 u116 116),Z2796,Z2796⟩⟩,⟨⟨Z519,Z4026,(R Z7631 u83 83),Z519⟩,⟨(R u32 Z1531 32),Z4921,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2230,(R Z6429 u83 83),Z2230,Z2230⟩,⟨Z3054,Z7143,Z3054,Z3054⟩⟩,⟨⟨Z749,Z4218,(R Z7770 u116 116),Z749⟩,⟨Z1712,Z5158,Z1712,Z1712⟩,⟨(R u48 Z2352 48),Z6739,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3258 u119 119),Z7353,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z1141,Z4422,Z1141,Z1141⟩,⟨Z1930,Z5524,Z1930,Z1930⟩,⟨(R u113 Z2508 113),(R Z6865 u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3500,(R Z7450 u77 77),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3521,(R (R Z7455 u77 77) u116 116),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4438,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1941,Z5658,Z1941,Z1941⟩,⟨(R u113 Z2517 113),(R Z6873 u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z300,Z3761,(R (R Z7548 u82 82) u119 119),Z300⟩,⟨Z1375,Z4650,Z1375,Z1375⟩,⟨(R u112 Z2065 112),Z6133,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2807,Z7028,Z2807,Z2807⟩⟩,⟨⟨Z532,Z4046,(R (R Z7691 u89 89) u116 116),Z532⟩,⟨(R u96 Z1546 96),Z4928,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2235,(R Z6441 u83 83),Z2235,Z2235⟩,⟨Z3081,Z7150,Z3081,Z3081⟩⟩,⟨⟨(R Z773 u77 77),Z4230,Z7775,(R Z773 u77 77)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5176,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2363 48),Z6745,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7364 u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3591,(R Z7473 u77 77),(R u1 Z101 1)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z4490,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z1967,Z5797,Z1967,Z1967⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z6935 u77 77) u89 89),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3854,(R (R Z7581 u83 83) u89 89),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1419 32),Z4698,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2133,(R Z6278 u119 119),Z2133,Z2133⟩,⟨(R u113 Z2933 113),(R (R Z7071 u77 77) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z586 u10 10),Z4090,(R (R Z7708 u89 89) u119 119),(R Z586 u10 10)⟩,⟨(R u32 Z1577 32),Z4998,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2260 48),Z6538,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3132,Z7171,Z3132,Z3132⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4280,(R Z7799 u119 119),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1812 u115 115),Z5229,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2404 48),(R Z6785 u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3333,(R Z7388 u119 119),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3658,(R (R (R Z7497 u82 82) u83 83) u119 119),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1238 96),Z4542,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1997,Z5998,Z1997,Z1997⟩,⟨Z2748,(R Z6958 u82 82),Z2748,Z2748⟩⟩,⟨⟨Z391,Z3875,(R Z7603 u83 83),Z391⟩,⟨(R u96 Z1457 96),Z4743,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u74 Z2172 74),(R Z6345 u77 77),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2989,(R Z7094 u82 82),Z2989,Z2989⟩⟩,⟨⟨Z628,Z4148,(R (R Z7729 u89 89) u119 119),Z628⟩,⟨Z1624,Z5065,Z1624,Z1624⟩,⟨Z2304,Z6617,Z2304,Z2304⟩,⟨Z3179,(R Z7312 u82 82),Z3179,Z3179⟩⟩,⟨⟨Z993,Z4332,(R Z7821 u116 116),Z993⟩,⟨Z1848,Z5260,Z1848,Z1848⟩,⟨(R u112 Z2436 112),(R Z6809 u83 83),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3427,(R (R Z7408 u77 77) u82 82),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z261,Z3704,(R (R Z7525 u82 82) u116 116),Z261⟩,⟨Z1316,Z4594,Z1316,Z1316⟩,⟨(R Z2028 u119 119),(R Z6078 u116 116),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2778,Z6998,Z2778,Z2778⟩⟩,⟨⟨(R u74 Z498 74),Z3984,(R (R Z7620 u83 83) u116 116),(R u74 Z498 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z4802,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2214,(R Z6398 u82 82),Z2214,Z2214⟩,⟨Z3029,(R (R Z7124 u89 89) u119 119),Z3029,Z3029⟩⟩,⟨⟨(R u74 Z715 74),Z4192,Z7753,(R u74 Z715 74)⟩,⟨(R u96 Z1648 96),Z5127,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2335,(R Z6720 u89 89),Z2335,Z2335⟩,⟨Z3211,(R Z7329 u83 83),Z3211,Z3211⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4382,(R Z7851 u119 119),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5302,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u112 Z2473 112),Z6840,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3456,(R (R Z7437 u77 77) u89 89),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3540,(R Z7459 u77 77),(R u1 Z36 1)⟩,⟨(R u21 Z1152 21),Z4450,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1951,Z5697,Z1951,Z1951⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z6888 u83 83),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩⟩,⟨⟨Z317,Z3810,(R (R (R Z7553 u82 82) u116 116) u119 119),Z317⟩,⟨Z1385,Z4662,Z1385,Z1385⟩,⟨(R u112 Z2073 112),Z6149,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2864,(R Z7054 u82 82),Z2864,Z2864⟩⟩,⟨⟨(R Z538 u9 9),Z4056,(R Z7695 u89 89),(R Z538 u9 9)⟩,⟨(R u96 Z1556 96),Z4934,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2239,(R Z6497 u89 89),Z2239,Z2239⟩,⟨(R Z3099 u116 116),(R Z7154 u119 119),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4238,Z7781,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1749,Z5185,Z1749,Z1749⟩,⟨(R u112 Z2377 112),(R Z6766 u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7370,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z141,Z3616,(R (R Z7477 u77 77) u116 116),Z141⟩,⟨(R u32 Z1209 32),Z4502,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1971,Z5954,Z1971,Z1971⟩,⟨(R u51 Z2634 51),(R (R Z6942 u77 77) u119 119),(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z354,Z3861,(R (R Z7585 u83 83) u89 89),Z354⟩,⟨(R u32 Z1426 32),Z4714,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2138,(R (R Z6298 u77 77) u83 83),Z2138,Z2138⟩,⟨Z2959,(R (R Z7076 u77 77) u116 116),Z2959,Z2959⟩⟩,⟨⟨(R Z591 u10 10),Z4106,(R (R Z7712 u89 89) u116 116),(R Z591 u10 10)⟩,⟨(R u32 Z1581 32),Z5005,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2274 112),(R Z6554 u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3141,(R Z7297 u77 77),Z3141,Z3141⟩⟩,⟨⟨(R u51 Z943 51),Z4290,(R (R Z7804 u116 116) u119 119),(R u51 Z943 51)⟩,⟨Z1818,Z5241,Z1818,Z1818⟩,⟨(R u48 Z2408 48),(R (R Z6793 u82 82) u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3378,(R Z7393 u119 119),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3666,(R (R Z7512 u82 82) u89 89),(R u1 Z199 1)⟩,⟨(R u96 Z1245 96),Z4556,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2002,Z6029,Z2002,Z2002⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6967 u83 83) u119 119),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z400,Z3879,(R (R Z7608 u83 83) u119 119),Z400⟩,⟨(R u21 Z1474 21),Z4762,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u74 Z2181 74),(R (R Z6350 u82 82) u83 83),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2994,(R Z7099 u83 83),Z2994,Z2994⟩⟩,⟨⟨Z638,Z4156,(R Z7735 u116 116),Z638⟩,⟨(R u32 Z1632 32),Z5069,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2310,Z6645,Z2310,Z2310⟩,⟨Z3184,(R (R Z7316 u82 82) u119 119),Z3184,Z3184⟩⟩,⟨⟨Z1014,Z4342,(R Z7828 u119 119),Z1014⟩,⟨Z1859,Z5264,Z1859,Z1859⟩,⟨(R u48 Z2457 48),(R Z6813 u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3436,(R (R Z7414 u77 77) u83 83),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z265,Z3712,(R Z7534 u82 82),Z265⟩,⟨(R Z1330 u10 10),Z4606,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2035 48),Z6098,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2783,Z7011,Z2783,Z2783⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3998,(R Z7624 u83 83),(R u74 (R Z507 u66 66) 74)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z4861,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2223,(R Z6414 u83 83),Z2223,Z2223⟩,⟨Z3037,Z7132,Z3037,Z3037⟩⟩,⟨⟨Z735,Z4202,Z7760,Z735⟩,⟨(R u96 Z1653 96),Z5141,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2345 u77 77),Z6730,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3234,(R Z7345 u89 89),Z3234,Z3234⟩⟩,⟨⟨(R u21 Z1099 21),Z4394,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1919 u69 69),Z5306,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u112 Z2478 112),(R Z6850 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3463,(R (R Z7441 u77 77) u89 89),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3559,(R (R Z7464 u77 77) u119 119),(R u1 Z42 1)⟩,⟨(R u21 Z1163 21),Z4462,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1956,Z5733,Z1956,Z1956⟩,⟨(R (R Z2574 u82 82) u116 116),Z6896,(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩⟩,⟨⟨Z323,Z3828,(R Z7558 u82 82),Z323⟩,⟨(R (R Z1408 u83 83) u89 89),Z4674,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2083,(R Z6155 u119 119),Z2083,Z2083⟩,⟨(R (R Z2887 u116 116) u119 119),Z7059,(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨Z550,Z4066,(R (R Z7699 u89 89) u116 116),Z550⟩,⟨(R u96 Z1560 96),Z4946,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2243 48),(R (R Z6518 u89 89) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3104 u116 116),(R Z7158 u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4250,(R Z7786 u116 116),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1762 u66 66),Z5202,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2387 112),Z6771,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3317,(R Z7377 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z159,Z3620,(R (R Z7484 u77 77) u119 119),Z159⟩,⟨(R u32 Z1216 32),Z4516,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1975,(R Z5973 u82 82),Z1975,Z1975⟩,⟨Z2645,(R (R Z6948 u82 82) u89 89),Z2645,Z2645⟩⟩,⟨⟨Z378,Z3866,(R Z7592 u83 83),Z378⟩,⟨(R u96 Z1440 96),Z4730,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2162 u10 10),(R Z6314 u77 77),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7082 u82 82) u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z601,Z4122,(R Z7717 u89 89),Z601⟩,⟨(R u96 Z1601 96),Z5046,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2281 112),(R Z6578 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3154,(R (R Z7301 u77 77) u116 116),Z3154,Z3154⟩⟩,⟨⟨(R u51 Z954 51),Z4302,Z7810,(R u51 Z954 51)⟩,⟨Z1826,Z5249,Z1826,Z1826⟩,⟨(R u112 Z2428 112),(R Z6798 u82 82),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3392,(R (R (R Z7400 u77 77) u82 82) u89 89),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3675,(R (R Z7517 u82 82) u89 89),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4568,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2014,(R Z6046 u82 82),Z2014,Z2014⟩,⟨Z2763,(R Z6984 u89 89),Z2763,Z2763⟩⟩,⟨⟨Z405,Z3883,(R (R Z7612 u83 83) u116 116),Z405⟩,⟨(R u21 Z1480 21),Z4770,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2191,(R Z6362 u82 82),Z2191,Z2191⟩,⟨Z2998,(R (R Z7103 u83 83) u119 119),Z2998,Z2998⟩⟩,⟨⟨Z671,Z4166,Z7741,Z671⟩,⟨(R u32 Z1637 32),Z5083,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2315,(R Z6666 u116 116),Z2315,Z2315⟩,⟨Z3192,(R (R Z7321 u83 83) u89 89),Z3192,Z3192⟩⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z4352,(R Z7835 u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨(R Z1868 u116 116),Z5271,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u48 Z2462 48),(R Z6817 u83 83),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3445,(R (R Z7418 u77 77) u83 83),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z288,Z3719,(R (R Z7540 u82 82) u116 116),Z288⟩,⟨(R (R Z1355 u82 82) u89 89),Z4618,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2044 48),(R Z6111 u77 77),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u51 Z2792 51),(R Z7016 u116 116),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z512,Z4014,(R (R Z7628 u83 83) u119 119),Z512⟩,⟨(R u32 Z1522 32),Z4910,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2227,(R (R Z6425 u83 83) u116 116),Z2227,Z2227⟩,⟨(R Z3049 u115 115),(R Z7139 u116 116),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z740,Z4212,Z7767,Z740⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5146,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2349 48),(R Z6735 u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3250,(R (R Z7349 u89 89) u119 119),Z3250,Z3250⟩⟩,⟨⟨(R u21 Z1105 21),Z4410,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1924,Z5459,Z1924,Z1924⟩,⟨(R u112 Z2485 112),Z6858,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3491,(R Z7446 u77 77),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3566,(R (R Z7468 u77 77) u116 116),(R u1 Z91 1)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4478,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1960,Z5745,Z1960,Z1960⟩,⟨(R u51 (R u49 Z2579 49) 51),Z6927,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨Z336,Z3832,(R Z7565 u82 82),Z336⟩,⟨(R (R Z1412 u83 83) u89 89),Z4688,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6255,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2921 113),Z7066,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z562 u67 67),Z4078,(R Z7704 u89 89),(R Z562 u67 67)⟩,⟨(R u32 Z1573 32),Z4973,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2253 48),(R Z6530 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3115,(R Z7163 u119 119),Z3115,Z3115⟩⟩,⟨⟨Z894,Z4266,(R Z7793 u119 119),Z894⟩,⟨Z1772,Z5213,Z1772,Z1772⟩,⟨Z2399,Z6776,Z2399,Z2399⟩,⟨Z3325,(R Z7383 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z185,Z3639,(R (R (R Z7490 u82 82) u83 83) u89 89),Z185⟩,⟨(R u96 Z1229 96),Z4530,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1989,(R Z5979 u83 83),Z1989,Z1989⟩,⟨(R u113 Z2712 113),(R Z6952 u82 82),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z383,Z3871,(R Z7598 u83 83),Z383⟩,⟨(R u96 Z1450 96),Z4736,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2168,(R Z6324 u77 77),Z2168,Z2168⟩,⟨Z2983,(R (R Z7089 u82 82) u116 116),Z2983,Z2983⟩⟩,⟨⟨Z621,Z4134,(R (R Z7721 u89 89) u116 116),Z621⟩,⟨(R u96 Z1605 96),Z5060,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2292,Z6602,Z2292,Z2292⟩,⟨Z3158,(R Z7306 u77 77),Z3158,Z3158⟩⟩,⟨⟨Z989,Z4318,Z7817,Z989⟩,⟨Z1843,Z5255,Z1843,Z1843⟩,⟨(R u112 Z2432 112),(R Z6804 u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3397,(R (R Z7404 u77 77) u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3697,(R (R Z7521 u82 82) u89 89),(R u21 (R u1 Z213 1) 21)⟩,⟨Z1309,Z4582,Z1309,Z1309⟩,⟨(R Z2024 u119 119),Z6061,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2774,(R Z6991 u89 89),Z2774,Z2774⟩⟩,⟨⟨(R u74 Z486 74),Z3974,(R Z7616 u83 83),(R u74 Z486 74)⟩,⟨Z1485,Z4775,Z1485,Z1485⟩,⟨Z2205,(R (R Z6378 u82 82) u116 116),Z2205,Z2205⟩,⟨Z3006,(R Z7119 u89 89),Z3006,Z3006⟩⟩,⟨⟨(R Z694 u10 10),Z4178,Z7746,(R Z694 u10 10)⟩,⟨(R u96 Z1643 96),Z5100,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2327,(R Z6698 u119 119),Z2327,Z2327⟩,⟨Z3206,(R Z7325 u83 83),Z3206,Z3206⟩⟩,⟨⟨(R u21 Z1044 21),Z4366,(R (R Z7839 u116 116) u119 119),(R u21 Z1044 21)⟩,⟨Z1873,Z5287,Z1873,Z1873⟩,⟨(R u48 Z2468 48),(R (R Z6833 u89 89) u116 116),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3451,(R (R Z7422 u77 77) u83 83),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3756,(R Z7544 u82 82),(R (R Z295 u66 66) u69 69)⟩,⟨Z1368,Z4634,Z1368,Z1368⟩,⟨(R u48 Z2050 48),(R Z6119 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2797,(R (R Z7023 u116 116) u119 119),Z2797,Z2797⟩⟩,⟨⟨Z522,Z4030,(R Z7632 u83 83),Z522⟩,⟨(R u32 Z1532 32),Z4922,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2231,(R (R Z6433 u83 83) u119 119),Z2231,Z2231⟩,⟨Z3073,Z7145,Z3073,Z3073⟩⟩,⟨⟨Z767,Z4220,Z7771,Z767⟩,⟨Z1723,Z5160,Z1723,Z1723⟩,⟨(R u48 Z2359 48),Z6741,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3259 u119 119),Z7354,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4426,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1931,Z5526,Z1931,Z1931⟩,⟨(R u113 Z2509 113),(R Z6869 u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3510,(R Z7451 u77 77),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3522,(R Z7456 u77 77),(R u65 Z31 65)⟩,⟨Z1148,Z4442,Z1148,Z1148⟩,⟨Z1943,Z5666,Z1943,Z1943⟩,⟨(R u113 Z2518 113),(R Z6878 u119 119),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z308,Z3762,(R Z7549 u82 82),Z308⟩,⟨Z1376,Z4652,Z1376,Z1376⟩,⟨(R u112 Z2067 112),Z6138,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2840,Z7030,Z2840,Z2840⟩⟩,⟨⟨(R Z533 u9 9),Z4050,(R Z7692 u89 89),(R Z533 u9 9)⟩,⟨(R u96 Z1547 96),Z4929,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2236,(R Z6442 u83 83),Z2236,Z2236⟩,⟨Z3082,Z7151,Z3082,Z3082⟩⟩,⟨⟨(R Z774 u77 77),Z4232,(R Z7776 u116 116),(R Z774 u77 77)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5178,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2364 48),Z6746,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7366 u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,(R (R Z7474 u77 77) u116 116),(R u1 Z102 1)⟩,⟨Z1201,Z4494,Z1201,Z1201⟩,⟨Z1968,Z5800,Z1968,Z1968⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6936 u77 77),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R Z351 u67 67),Z3858,(R (R (R Z7582 u83 83) u89 89) u116 116),(R Z351 u67 67)⟩,⟨(R u32 Z1420 32),Z4702,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2134,Z6285,Z2134,Z2134⟩,⟨(R u113 Z2936 113),(R Z7073 u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z587 u10 10),Z4094,(R Z7709 u89 89),(R Z587 u10 10)⟩,⟨(R u32 Z1578 32),Z4999,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2261 48),(R Z6546 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3133,Z7172,Z3133,Z3133⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4282,Z7800,(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5230,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2405 48),(R (R Z6787 u77 77) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3335,Z7390,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3660,(R (R Z7498 u82 82) u83 83),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1241 96),Z4546,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1998,(R Z6005 u116 116),Z1998,Z1998⟩,⟨Z2749,(R Z6961 u83 83),Z2749,Z2749⟩⟩,⟨⟨Z392,Z3876,(R Z7605 u83 83),Z392⟩,⟨(R u96 Z1458 96),Z4751,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2177 74),(R Z6346 u77 77),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2990,(R (R Z7096 u83 83) u89 89),Z2990,Z2990⟩⟩,⟨⟨Z632,Z4150,(R Z7730 u89 89),Z632⟩,⟨(R u32 Z1628 32),Z5066,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2306,Z6618,Z2306,Z2306⟩,⟨Z3180,(R Z7313 u82 82),Z3180,Z3180⟩⟩,⟨⟨Z996,Z4334,(R Z7823 u119 119),Z996⟩,⟨Z1851,Z5261,Z1851,Z1851⟩,⟨(R u112 Z2437 112),(R Z6810 u83 83),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3432,(R (R Z7409 u77 77) u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z262,Z3706,(R Z7526 u82 82),Z262⟩,⟨Z1322,Z4598,Z1322,Z1322⟩,⟨(R Z2029 u119 119),Z6083,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2780,(R Z7003 u116 116),Z2780,Z2780⟩⟩,⟨⟨(R u74 Z501 74),Z3986,(R (R Z7621 u83 83) u116 116),(R u74 Z501 74)⟩,⟨(R (R Z1515 u77 77) u89 89),Z4804,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2217,(R (R Z6406 u83 83) u89 89),Z2217,Z2217⟩,⟨Z3031,(R Z7126 u89 89),Z3031,Z3031⟩⟩,⟨⟨(R u74 Z716 74),Z4194,(R Z7754 u116 116),(R u74 Z716 74)⟩,⟨(R u96 Z1649 96),Z5133,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2338,(R Z6725 u116 116),Z2338,Z2338⟩,⟨Z3222,(R Z7330 u83 83),Z3222,Z3222⟩⟩,⟨⟨Z1095,Z4384,Z1095,Z1095⟩,⟨Z1899,Z5303,Z1899,Z1899⟩,⟨(R u112 Z2474 112),Z6841,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3458,(R (R (R Z7438 u77 77) u89 89) u116 116),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3553,(R Z7460 u77 77),(R u1 Z38 1)⟩,⟨(R u21 Z1159 21),Z4452,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1953,Z5712,Z1953,Z1953⟩,⟨(R u113 Z2553 113),(R Z6890 u89 89),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z318,Z3813,(R (R Z7554 u82 82) u116 116),Z318⟩,⟨Z1396,Z4666,Z1396,Z1396⟩,⟨(R u112 Z2074 112),Z6150,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2865,(R Z7055 u83 83),Z2865,Z2865⟩⟩,⟨⟨Z544,Z4058,(R Z7696 u89 89),Z544⟩,⟨(R u96 Z1557 96),Z4935,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2240,(R Z6498 u89 89),Z2240,Z2240⟩,⟨(R Z3100 u116 116),Z7155,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4242,(R Z7782 u116 116),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1759,Z5186,Z1759,Z1759⟩,⟨(R u112 Z2378 112),(R Z6768 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7374,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z146,Z3617,(R (R Z7479 u77 77) u119 119),Z146⟩,⟨(R u32 Z1210 32),Z4506,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1972,Z5955,Z1972,Z1972⟩,⟨(R u51 Z2635 51),(R Z6944 u77 77),(R u51 Z2635 51),(R u51 Z2635 51)⟩⟩,⟨⟨Z374,Z3862,(R (R Z7586 u83 83) u89 89),Z374⟩,⟨(R u32 Z1430 32),Z4718,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2141,(R (R Z6306 u77 77) u89 89),Z2141,Z2141⟩,⟨Z2962,(R (R Z7078 u77 77) u119 119),Z2962,Z2962⟩⟩,⟨⟨(R u74 Z593 74),Z4110,(R (R Z7714 u89 89) u119 119),(R u74 Z593 74)⟩,⟨(R u32 Z1582 32),Z5006,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2275 112),Z6558,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3147,(R Z7298 u77 77),Z3147,Z3147⟩⟩,⟨⟨Z944,Z4294,(R Z7806 u116 116),Z944⟩,⟨Z1820,Z5242,Z1820,Z1820⟩,⟨(R u48 Z2409 48),(R (R Z6795 u82 82) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3384,(R Z7394 u119 119),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3668,(R (R Z7513 u82 82) u89 89),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1247 96),Z4558,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2004,Z6030,Z2004,Z2004⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6969 u83 83),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z401,Z3880,(R Z7609 u83 83),Z401⟩,⟨(R u21 Z1475 21),Z4763,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u74 Z2182 74),(R (R Z6357 u82 82) u89 89),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2995,(R Z7100 u83 83),Z2995,Z2995⟩⟩,⟨⟨(R Z639 u9 9),Z4158,Z7736,(R Z639 u9 9)⟩,⟨(R u32 Z1633 32),Z5070,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2312,Z6646,Z2312,Z2312⟩,⟨Z3189,(R Z7317 u82 82),Z3189,Z3189⟩⟩,⟨⟨Z1015,Z4344,Z7832,Z1015⟩,⟨(R Z1865 u116 116),Z5265,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u48 Z2458 48),(R (R Z6814 u83 83) u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3437,(R (R Z7415 u77 77) u83 83),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z267,Z3715,(R (R Z7535 u82 82) u119 119),Z267⟩,⟨(R Z1333 u10 10),Z4610,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2038 48),Z6105,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2784,Z7013,Z2784,Z2784⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4002,(R Z7625 u83 83),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1519,Z4904,Z1519,Z1519⟩,⟨Z2224,(R Z6418 u83 83),Z2224,Z2224⟩,⟨Z3044,(R Z7133 u119 119),Z3044,Z3044⟩⟩,⟨⟨Z736,Z4204,Z7762,Z736⟩,⟨(R u96 Z1655 96),Z5143,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2346 u77 77),Z6732,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3235,(R Z7346 u89 89),Z3235,Z3235⟩⟩,⟨⟨(R u21 Z1100 21),Z4398,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1920 u69 69),Z5357,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u112 Z2480 112),Z6851,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3465,(R (R Z7442 u77 77) u89 89),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3560,(R Z7465 u77 77),(R u1 Z45 1)⟩,⟨(R u21 Z1164 21),Z4466,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1957,Z5738,Z1957,Z1957⟩,⟨(R u51 (R u49 Z2576 49) 51),(R Z6897 u119 119),(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩⟩,⟨⟨Z326,Z3829,(R Z7560 u82 82),Z326⟩,⟨(R Z1409 u89 89),Z4678,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2084,(R Z6237 u82 82),Z2084,Z2084⟩,⟨(R (R Z2888 u116 116) u119 119),Z7060,(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨Z557,Z4068,(R Z7700 u89 89),Z557⟩,⟨(R u96 Z1561 96),Z4955,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2247 48),(R Z6525 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3105,(R (R Z7159 u116 116) u119 119),Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4254,(R Z7787 u119 119),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1763 u66 66),Z5203,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2388 112),Z6772,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3319,(R Z7379 u119 119),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z160,Z3632,(R (R Z7485 u77 77) u119 119),Z160⟩,⟨(R u32 Z1218 32),Z4518,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1976,(R Z5974 u82 82),Z1976,Z1976⟩,⟨Z2646,(R Z6949 u82 82),Z2646,Z2646⟩⟩,⟨⟨Z379,Z3868,(R (R Z7593 u83 83) u119 119),Z379⟩,⟨(R u96 Z1444 96),Z4732,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2164,(R Z6315 u77 77),Z2164,Z2164⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7084 u82 82) u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4124,(R (R Z7718 u89 89) u116 116),(R u74 Z605 74)⟩,⟨(R u96 Z1602 96),Z5057,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2285 112),Z6582,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3155,(R Z7302 u77 77),Z3155,Z3155⟩⟩,⟨⟨(R u51 Z955 51),Z4306,(R Z7812 u119 119),(R u51 Z955 51)⟩,⟨Z1828,Z5250,Z1828,Z1828⟩,⟨(R u112 Z2429 112),(R (R Z6800 u82 82) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3393,(R (R Z7401 u77 77) u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3679,(R (R (R Z7518 u82 82) u89 89) u119 119),(R u1 Z207 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4570,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2016,(R Z6048 u82 82),Z2016,Z2016⟩,⟨Z2764,(R Z6987 u89 89),Z2764,Z2764⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3884,(R Z7613 u83 83),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u21 Z1481 21),Z4771,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2198,(R Z6366 u82 82),Z2198,Z2198⟩,⟨Z2999,(R Z7104 u83 83),Z2999,Z2999⟩⟩,⟨⟨Z679,Z4170,(R Z7742 u116 116),Z679⟩,⟨(R u32 Z1638 32),Z5091,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2318,(R Z6670 u116 116),Z2318,Z2318⟩,⟨Z3193,(R Z7322 u83 83),Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z4354,(R Z7836 u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨(R Z1869 u116 116),Z5272,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u48 Z2464 48),(R Z6829 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3446,(R (R (R Z7419 u77 77) u83 83) u119 119),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z289,Z3733,(R Z7541 u82 82),Z289⟩,⟨Z1360,Z4622,Z1360,Z1360⟩,⟨(R u48 Z2045 48),(R Z6113 u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u51 Z2794 51),Z7017,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z517,Z4018,(R (R Z7629 u83 83) u119 119),Z517⟩,⟨(R u32 Z1523 32),Z4912,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2228,(R (R Z6426 u83 83) u116 116),Z2228,Z2228⟩,⟨(R Z3051 u115 115),Z7140,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z747,Z4214,Z7768,Z747⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5147,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2350 48),(R Z6737 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3253,(R Z7350 u89 89),Z3253,Z3253⟩⟩,⟨⟨Z1114,Z4414,Z1114,Z1114⟩,⟨Z1925,Z5464,Z1925,Z1925⟩,⟨(R u112 Z2487 112),Z6860,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3493,(R (R Z7447 u77 77) u116 116),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3572,(R (R Z7470 u77 77) u119 119),(R u1 Z92 1)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z4482,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z1962,Z5746,Z1962,Z1962⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6930,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z346,Z3842,(R (R Z7578 u83 83) u89 89),Z346⟩,⟨Z1413,Z4690,Z1413,Z1413⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6270 u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2924 113),Z7067,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z563 u67 67),Z4080,(R Z7705 u89 89),(R Z563 u67 67)⟩,⟨(R u32 Z1574 32),Z4979,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2254 48),Z6533,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3121,(R Z7167 u119 119),Z3121,Z3121⟩⟩,⟨⟨Z897,Z4270,Z7796,Z897⟩,⟨(R u51 Z1773 51),Z5217,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨Z2401,Z6777,Z2401,Z2401⟩,⟨Z3326,(R (R Z7384 u116 116) u119 119),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z186,Z3641,(R (R Z7491 u82 82) u83 83),Z186⟩,⟨(R u96 Z1232 96),Z4534,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1990,(R Z5986 u89 89),Z1990,Z1990⟩,⟨(R u113 Z2713 113),(R Z6954 u82 82),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z385,Z3872,(R (R Z7599 u83 83) u116 116),Z385⟩,⟨(R u96 Z1451 96),Z4737,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2169 74),(R (R Z6326 u77 77) u116 116),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2984,(R Z7090 u82 82),Z2984,Z2984⟩⟩,⟨⟨Z622,Z4138,(R Z7726 u89 89),Z622⟩,⟨(R u96 Z1606 96),Z5062,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2295,(R Z6606 u116 116),Z2295,Z2295⟩,⟨Z3163,(R (R Z7307 u82 82) u83 83),Z3163,Z3163⟩⟩,⟨⟨Z990,Z4322,(R Z7818 u116 116),Z990⟩,⟨Z1844,Z5257,Z1844,Z1844⟩,⟨(R u112 Z2433 112),(R Z6805 u82 82),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3399,(R (R (R Z7405 u77 77) u82 82) u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z247,Z3699,(R Z7522 u82 82),Z247⟩,⟨Z1311,Z4584,Z1311,Z1311⟩,⟨Z2025,Z6062,Z2025,Z2025⟩,⟨Z2775,Z6993,Z2775,Z2775⟩⟩,⟨⟨(R u74 Z489 74),Z3976,(R Z7617 u83 83),(R u74 Z489 74)⟩,⟨(R u21 Z1486 21),Z4777,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2209,(R Z6382 u82 82),Z2209,Z2209⟩,⟨Z3009,(R Z7120 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z695,Z4182,Z7747,Z695⟩,⟨(R u96 Z1644 96),Z5104,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2329,Z6713,Z2329,Z2329⟩,⟨Z3207,(R (R Z7326 u83 83) u116 116),Z3207,Z3207⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4370,(R Z7840 u116 116),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5293,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u48 Z2469 48),(R (R Z6835 u89 89) u119 119),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3452,(R (R Z7434 u77 77) u89 89),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3758,(R Z7545 u82 82),(R (R Z296 u66 66) u69 69)⟩,⟨Z1371,Z4638,Z1371,Z1371⟩,⟨(R u112 Z2058 112),(R Z6125 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u51 Z2804 51),(R Z7024 u116 116),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z529,Z4034,(R Z7688 u89 89),Z529⟩,⟨(R u32 Z1533 32),Z4923,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2232,(R (R Z6434 u83 83) u119 119),Z2232,Z2232⟩,⟨Z3075,(R Z7146 u116 116),Z3075,Z3075⟩⟩,⟨⟨Z768,Z4222,(R Z7772 u119 119),Z768⟩,⟨Z1725,Z5163,Z1725,Z1725⟩,⟨(R u48 Z2360 48),(R Z6742 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3260,(R Z7356 u116 116),Z3260,Z3260⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4430,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1934,Z5537,Z1934,Z1934⟩,⟨(R u113 Z2510 113),(R (R Z6870 u116 116) u119 119),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3514,(R Z7452 u77 77),Z3514,Z3514⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42278 ok42278)
