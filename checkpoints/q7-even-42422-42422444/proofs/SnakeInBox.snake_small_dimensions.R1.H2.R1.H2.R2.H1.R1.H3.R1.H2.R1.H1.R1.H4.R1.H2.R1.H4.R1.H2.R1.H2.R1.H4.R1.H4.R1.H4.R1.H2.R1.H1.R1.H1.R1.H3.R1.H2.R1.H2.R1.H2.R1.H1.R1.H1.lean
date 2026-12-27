import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s34421 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3457359) (lf 7231862345302922264590) (lf 1138821)) (node (lf 11879686309) (lf 7600878297068635340824) (lf 1126015366570065956) (lf 11879686309)) (node (lf 12249052440094493409292) (lf 9298113870836938735660) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 65978214719560) (lf 882786899482673172) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 7527046280383705464964) (lf 954870333587488792) (lf 909808493555564564) (lf 7527046280383705464964)) (node (lf 1098979476296204436) (lf 7895981168451274506268) (lf 9002920942854914785348) (lf 1098979476296204436)) (node (lf 16174948553) (lf 9298077846437966217268) (lf 16174948553) (lf 16174948553)) (node (lf 13577380161131920359472) (lf 945846087204503585) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 7822230220957683957892) (lf 954876383787122766) (lf 1098968476816801814) (lf 7822230220957683957892)) (node (lf 16980091053) (lf 7379472335485979164702) (lf 16980091053) (lf 16980091053)) (node (lf 122609976631495) (lf 8043708259921224646714) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905641238745) (lf 945864784204152902) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1319069) (lf 9298113855443775946768) (lf 16777625626) (lf 1319069)) (node (lf 954875284611965122) (lf 8043618178033072422952) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16980353237) (lf 88520082333708) (lf 16980353237) (lf 16980353237)) (node (lf 3514795) (lf 1098955282677186572) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 9076563774274997141518) (lf 13221798021)) (node (lf 16040452267) (lf 7896107267041817853976) (lf 7748524317148222898218) (lf 16040452267)) (node (lf 1695823) (lf 9371765740242601426990) (lf 1695823) (lf 1695823)) (node (lf 1925291) (lf 93469293232150) (lf 1925291) (lf 1925291))) (node (node (lf 96217938911371) (lf 1144021518205829148) (lf 891794094777843732) (lf 96217938911371)) (node (lf 3825639465) (lf 9297969746852769595420) (lf 9002956972751445442630) (lf 3825639465)) (node (lf 8043744303020015894674) (lf 9371927873127721943092) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867061) (lf 891806189405683745) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10330573028833030774804) (lf 6198790635077291409424) (lf 134148203626518) (lf 10330573028833030774804)) (node (lf 17114325179) (lf 6863008537417445982238) (lf 17114325179) (lf 17114325179)) (node (lf 8120901717) (lf 7896161336625625464904) (lf 8120901717) (lf 8120901717)) (node (lf 138004481663163) (lf 1044946175029739594) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 12215238824) (lf 9150287705672744402968) (lf 1107996566926999578) (lf 12215238824)) (node (lf 1646665) (lf 9371900844932887904296) (lf 1646665) (lf 1646665)) (node (lf 14967070935) (lf 882782497342234636) (lf 14967070935) (lf 14967070935)) (node (lf 3391773) (lf 9002893890470824935436) (lf 3391773) (lf 3391773)))) (node (node (node (lf 109961364504708) (lf 3375485) (lf 9002902898769591320590) (lf 109961364504708)) (node (lf 7583703057) (lf 9371900836136794882072) (lf 1126034058670669866) (lf 7583703057)) (node (lf 113813078204559) (lf 9150539919346505515054) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980222125) (lf 135250735710230) (lf 16980222125) (lf 16980222125))) (node (node (lf 10035389090458612408332) (lf 900827139401121836) (lf 9076689878363098628116) (lf 10035389090458612408332)) (node (lf 1531963) (lf 9150422815860589019164) (lf 1126034060818153546) (lf 1531963)) (node (lf 134705007206611) (lf 9371846809433940754486) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982617780) (lf 107756703334433) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 85835946946058649289785356) (lf 7379400270195359711248) (lf 1107996566926999574) (lf 85835946946058649289785356)) (node (lf 466977) (lf 7822320294045380313118) (lf 466977) (lf 466977)) (node (lf 52232909905995) (lf 9298140910026889052236) (lf 52232909905995) (lf 52232909905995)) (node (lf 139105067049149) (lf 141304023105618) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1908905) (lf 9297870665461944008728) (lf 7305676355290286866468) (lf 1908905)) (node (lf 14564270279) (lf 8043591158634331406380) (lf 14564270279) (lf 14564270279)) (node (lf 761937) (lf 141296773840910) (lf 761937) (lf 761937)) (node (lf 3391789) (lf 6272559595874242691086) (lf 3391789) (lf 3391789)))) (node (node (node (lf 41784394874893) (lf 878294295977984016) (lf 1126034056791621646) (lf 41784394874893)) (node (lf 29140480991253) (lf 7600770212876601507868) (lf 137452510068786) (lf 29140480991253)) (node (lf 5436465225) (lf 9371765743541136310324) (lf 5436465225) (lf 5436465225)) (node (lf 132507191861423) (lf 141303619682330) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 86321931657363) (lf 1135014320695902262) (lf 107756703137814) (lf 86321931657363)) (node (lf 4094124061) (lf 9371900838335818137628) (lf 4094124061) (lf 4094124061)) (node (lf 9003002018649834291348) (lf 9298122883533751631926) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805995245751) (lf 945863679390810145) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 52228882915343) (lf 9297870661063897497616) (lf 909817289648668698) (lf 52228882915343)) (node (lf 2105529) (lf 9372080983420424912926) (lf 2105529) (lf 2105529)) (node (lf 1810525) (lf 8043744303011894837332) (lf 1810525) (lf 1810525)) (node (lf 140204310388927) (lf 7453124193896525578252) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1053944578930204810) (lf 7600842268271616311320) (lf 8560172045895129923620) (lf 1053944578930204810)) (node (lf 120410416455883) (lf 9371783753541599313964) (lf 120410416455883) (lf 120410416455883)) (node (lf 1810593) (lf 1157540562485264398) (lf 1810593) (lf 1810593)) (node (lf 3408193) (lf 909805195020648462) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597579) (lf 3539285) (lf 8781388847497343172622) (lf 1597579)) (node (lf 12684992653) (lf 9297978751853001097240) (lf 882798990016790570) (lf 12684992653)) (node (lf 121509793849541) (lf 9371909854331165917228) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803273) (lf 1044916484390002708) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2080514063) (lf 878297595318222876) (lf 7231862348601457147924) (lf 2080514063)) (node (lf 65424633258007) (lf 9371720694350722990108) (lf 8781596042767016542276) (lf 65424633258007)) (node (lf 50033618231379) (lf 8855364995867386429492) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175145169) (lf 1157555957124677668) (lf 16175145169) (lf 16175145169))) (node (node (lf 47830836387863) (lf 981901280086278228) (lf 882798990016725014) (lf 47830836387863)) (node (lf 4228341815) (lf 8043555122140730982430) (lf 4228341815) (lf 4228341815)) (node (lf 9076798002144061571270) (lf 9371900854828492554298) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812360888) (lf 1157552660871446598) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 29140078370853) (lf 6346382606463792283672) (lf 1098986069003108378) (lf 29140078370853)) (node (lf 954875284410613892) (lf 8043681228427855724584) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16980353181) (lf 16778535041) (lf 16980353181) (lf 16980353181)) (node (lf 3408145) (lf 7305676342096147333132) (lf 3408145) (lf 3408145)))) (node (node (node (lf 144040721039374) (lf 3408241) (lf 909805195020877838) (lf 144040721039374)) (node (lf 16040452239) (lf 7600977376260437671960) (lf 1126008769902854186) (lf 16040452239)) (node (lf 52232104534031) (lf 8855337970971087274030) (lf 52232104534031) (lf 52232104534031)) (node (lf 16846250187) (lf 107762944606230) (lf 16846250187) (lf 16846250187))) (node (node (lf 783713206245908618) (lf 878304192522305566) (lf 137448885993492) (lf 783713206245908618)) (node (lf 8120639529) (lf 7527091322972686172188) (lf 9003056051943247773766) (lf 8120639529)) (node (lf 1744981) (lf 9372080995515052818484) (lf 1744981) (lf 1744981)) (node (lf 139104933028083) (lf 909820594022334506) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 32437673631771) (lf 6862873421732043227152) (lf 945863679390810134) (lf 32437673631771)) (node (lf 12819226783) (lf 9297978755151535980574) (lf 12819226783) (lf 12819226783)) (node (lf 8120901657) (lf 9150548940839411433544) (lf 8120901657) (lf 8120901657)) (node (lf 9298289549712696230074) (lf 1098989367538040865) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1384489) (lf 6346391613663047041048) (lf 1108000964973576218) (lf 1384489)) (node (lf 57729796874309) (lf 9371909852132142661672) (lf 57729796874309) (lf 57729796874309)) (node (lf 14967038159) (lf 891801246301208588) (lf 14967038159) (lf 14967038159)) (node (lf 3522845) (lf 8781541968785162420236) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597722763) (lf 3473789) (lf 8560199055398266290190) (lf 9597722763)) (node (lf 16174686383) (lf 9298140881439586730008) (lf 945863679390810162) (lf 16174686383)) (node (lf 131406606491847) (lf 9298140893534214635566) (lf 131406606491847) (lf 131406606491847)) (node (lf 138554170245292) (lf 90162369667098) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 11879456909) (lf 900827139535339566) (lf 9002920916466635718676) (lf 11879456909)) (node (lf 11584834534455804051482) (lf 7896107269240841109532) (lf 9076897078030818508882) (lf 11584834534455804051482)) (node (lf 134704738771141) (lf 9298077847537477845046) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440148023) (lf 141300800766002) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 103914386137229) (lf 8043483056850111528976) (lf 1108000964973576214) (lf 103914386137229)) (node (lf 96718788214909369626001440) (lf 8043708244528061857822) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 121510733439179) (lf 9372081008709192351820) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980353213) (lf 141304023285864) (lf 16980353213) (lf 16980353213))) (node (node (lf 31888924573739) (lf 9371702677753190219800) (lf 9002776810074652622884) (lf 31888924573739)) (node (lf 128107668906181) (lf 9371756731943835041836) (lf 128107668906181) (lf 128107668906181)) (node (lf 729121) (lf 765700456868823054) (lf 729121) (lf 729121)) (node (lf 3522861) (lf 7453151216593801478158) (lf 3522861) (lf 3522861)))) (node (node (node (lf 95118293049483) (lf 900827137522073616) (lf 765693303332192276) (lf 95118293049483)) (node (lf 64324987297813) (lf 8855148809891132719132) (lf 1108000964973576242) (lf 64324987297813)) (node (lf 7583965261) (lf 7896044232040197341236) (lf 7583965261) (lf 7583965261)) (node (lf 140203773255855) (lf 17249026074) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117108525670547) (lf 981891933633462330) (lf 130849265893398) (lf 117108525670547)) (node (lf 8389107765) (lf 9150566931048665137180) (lf 8389107765) (lf 8389107765)) (node (lf 65427317907539) (lf 9372026953419035902006) (lf 65427317907539) (lf 65427317907539)) (node (lf 1117028513516011702) (lf 1157552660737228868) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 86441664369572614550765582) (lf 7600842263873569800208) (lf 1107975676205760538) (lf 86441664369572614550765582)) (node (lf 9445588753034933305504) (lf 7600842277067709333544) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869853) (lf 9298140914424935563348) (lf 6241869853) (lf 6241869853)) (node (lf 2105473) (lf 1125977981563551756) (lf 2105473) (lf 2105473))) (node (node (lf 11068316686594672508964) (lf 6715425574329711493144) (lf 7748524313849688014884) (lf 11068316686594672508964)) (node (lf 8043708269824413548682) (lf 9298059827641410191404) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2105553) (lf 1098966829294845966) (lf 2105553) (lf 2105553)) (node (lf 3522881) (lf 137448483110926) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1220741) (lf 3359067) (lf 765690005334343694) (lf 1220741)) (node (lf 11142328850567662002218) (lf 7822257240352062128152) (lf 1107978974740758570) (lf 11142328850567662002218)) (node (lf 121509793849485) (lf 9372026947921477763116) (lf 121509793849485) (lf 121509793849485)) (node (lf 136355549880520) (lf 1098966829697499156) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 43433863553039) (lf 900827138327379996) (lf 9002749779680795328532) (lf 43433863553039)) (node (lf 16577405111) (lf 6862999529118679597084) (lf 1126027463345635396) (lf 16577405111)) (node (lf 120410953392339) (lf 7896161325630509187124) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846332147) (lf 137449960644644) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838725143) (lf 1135024766928781398) (lf 1071950177184858134) (lf 5838725143)) (node (lf 4228309023) (lf 8043564129339985739806) (lf 4228309023) (lf 4228309023)) (node (lf 1108007568621101254) (lf 9150566947541339553850) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204713140467) (lf 1098987171535028294) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 3490021413) (lf 6862891440528599253016) (lf 1044943972181000218) (lf 3490021413)) (node (lf 5839069255) (lf 7896125290236420390952) (lf 5839069255) (lf 5839069255)) (node (lf 8523604059) (lf 76968028717068) (lf 8523604059) (lf 8523604059)) (node (lf 3522833) (lf 882782497342373900) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11342651525) (lf 3506545) (lf 137448483340302) (lf 11342651525)) (node (lf 3288719401) (lf 9371864807339775852568) (lf 9076707904856236048426) (lf 3288719401)) (node (lf 100949364644900102929465414) (lf 9371864819434403758126) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175161549) (lf 111055640731670) (lf 16175161549) (lf 16175161549))) (node (node (lf 927837191354310794) (lf 963877533244899358) (lf 9002893894868871446548) (lf 927837191354310794)) (node (lf 12416639129) (lf 9297978754052024352796) (lf 9076897071433748742214) (lf 12416639129)) (node (lf 64327135158293) (lf 7896044233139708969014) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028053) (lf 1157552658992398378) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 49481915793435) (lf 8043465042451602014224) (lf 945864778902454294) (lf 49481915793435)) (node (lf 516153) (lf 7600896314765679738910) (lf 516153) (lf 516153)) (node (lf 14564384921) (lf 9372026963314640552008) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025498824769596) (lf 137452510781514) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 11879653541) (lf 7379409281792660979736) (lf 137454523580442) (lf 11879653541)) (node (lf 12101532535098593321028) (lf 7600842279266732589100) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 14966972575) (lf 1157559254048997388) (lf 14966972575) (lf 14966972575)) (node (lf 3473695) (lf 8560235083095773691916) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13624270987) (lf 3383707) (lf 1126010967047094286) (lf 13624270987)) (node (lf 11879653521) (lf 6198817663272125448220) (lf 909835981346619442) (lf 11879653521)) (node (lf 8781650092566125297862) (lf 9372062977818008420398) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574767) (lf 107762944606234) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14094074003) (lf 918841538447507508) (lf 1126015365496324116) (lf 14094074003)) (node (lf 1126004373065261226) (lf 7896125283639350624284) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 121510330671253) (lf 9150512902146787754038) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204444672243) (lf 141303619682354) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 990879889489035404) (lf 6346391609265000529936) (lf 137454926282774) (lf 990879889489035404)) (node (lf 1564833) (lf 9298113863140357341214) (lf 1564833) (lf 1564833)) (node (lf 138003676356811) (lf 9150548944137946316878) (lf 138003676356811) (lf 138003676356811)) (node (lf 14093889002893308837950) (lf 141304023335022) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 102816082665643) (lf 7527046284777389129752) (lf 891802890870865956) (lf 102816082665643)) (node (lf 15638143177) (lf 8043600165833586163756) (lf 15638143177) (lf 15638143177)) (node (lf 1827037) (lf 882794047180668942) (lf 1827037) (lf 1827037)) (node (lf 3391797) (lf 9076464695083194810382) (lf 3391797) (lf 3391797)))) (node (node (node (lf 95118293082253) (lf 1135014318145765392) (lf 909808493555531796) (lf 95118293082253)) (node (lf 93091568025198314593222676) (lf 6862945485923151052828) (lf 137455328985138) (lf 93091568025198314593222676)) (node (lf 7583965201) (lf 7822320306140008218676) (lf 7583965201) (lf 7583965201)) (node (lf 1144046262788145326) (lf 90168610930724) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 99516071190661) (lf 963880284506996808) (lf 765702099425329174) (lf 99516071190661)) (node (lf 12685107381) (lf 9372080982320913285148) (lf 12685107381) (lf 12685107381)) (node (lf 65426780905495) (lf 7896107285733515526202) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393817) (lf 1157559257807093828) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 999903581619609742) (lf 9371756716550672252944) (lf 137450362322970) (lf 999903581619609742)) (node (lf 1728707) (lf 7527082322370501181480) (lf 1728707) (lf 1728707)) (node (lf 8389369933) (lf 9298140915524447191126) (lf 8389369933) (lf 8389369933)) (node (lf 1056881) (lf 76967558955020) (lf 1056881) (lf 1056881))) (node (node (lf 97318390292621) (lf 7822230218754297856024) (lf 9076689887159191650340) (lf 97318390292621)) (node (lf 1679437) (lf 8043699245025388494892) (lf 1679437) (lf 1679437)) (node (lf 1925315) (lf 137449759162382) (lf 1925315) (lf 1925315)) (node (lf 3457353) (lf 882783596853805070) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 11074117765) (lf 3375457) (lf 7748398200965493506062) (lf 11074117765)) (node (lf 97318524510351) (lf 9297996766251510611992) (lf 7748515309948968140842) (lf 97318524510351)) (node (lf 14832738501) (lf 7896017207143898185774) (lf 14832738501) (lf 14832738501)) (node (lf 1117024664621220008) (lf 90162369667094) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 113809185431691) (lf 963877533110681628) (lf 9002776801278559600660) (lf 113809185431691)) (node (lf 3825655861) (lf 7822230220953321111580) (lf 8560199086184591867974) (lf 3825655861)) (node (lf 120410953375891) (lf 8043744285419708792884) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 141298653085738) (lf 16846315731) (lf 16846315731))) (node (node (lf 48932092846101) (lf 1144046259834699888) (lf 107756703334422) (lf 48932092846101)) (node (lf 8523341855) (lf 7527082316872943042590) (lf 8523341855) (lf 8523341855)) (node (lf 5973401673) (lf 9371864833728054919240) (lf 5973401673) (lf 5973401673)) (node (lf 139105067163867) (lf 1157560357452955718) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 94569275629700) (lf 7822122132363240767512) (lf 137452241600538) (lf 94569275629700)) (node (lf 963883583378350274) (lf 8855364989270316662824) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 6376054815) (lf 738678858970333196) (lf 6376054815) (lf 6376054815)) (node (lf 3473689) (lf 1098955282677383180) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13490135185) (lf 3449251) (lf 1126007668512161806) (lf 13490135185)) (node (lf 3288702993) (lf 9371873814539030609944) (lf 9076743933653255077930) (lf 3288702993)) (node (lf 114912858300559) (lf 9298086850338686091310) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772262573) (lf 141301337702422) (lf 15772262573) (lf 15772262573))) (node (node (lf 10035244966473436872716) (lf 918841537642201128) (lf 7748524305053594992660) (lf 10035244966473436872716)) (node (lf 16711622837) (lf 7600896313666168111132) (lf 9002956974950468698186) (lf 16711622837)) (node (lf 102762974726248130400632852) (lf 7822320307239519846454) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135043461982863572) (lf 1157559256062263338) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 33537051025429) (lf 5829873768000938803216) (lf 137452241600534) (lf 33537051025429)) (node (lf 499769) (lf 8855274911780210950174) (lf 499769) (lf 499769)) (node (lf 16711885001) (lf 8043735291414593568844) (lf 16711885001) (lf 16711885001)) (node (lf 139105067245789) (lf 1157559258746617938) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1450153) (lf 7895918115857467949080) (lf 1108019656671526938) (lf 1450153)) (node (lf 13490512069) (lf 7527082324569524437036) (lf 13490512069) (lf 13490512069)) (node (lf 778321) (lf 725160913396727822) (lf 778321) (lf 778321)) (node (lf 3424553) (lf 1126030758122471436) (lf 3424553) (lf 3424553)))) (node (node (node (lf 42333143965709) (lf 3506559) (lf 1126015365093670926) (lf 42333143965709)) (node (lf 3624304691) (lf 6715326497336932417564) (lf 137452241600562) (lf 3624304691)) (node (lf 8781650092566125265038) (lf 7600878312461798129716) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735787) (lf 111059332055066) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801155093) (lf 1135014320561684532) (lf 1126035156705918996) (lf 46732801155093)) (node (lf 137451705688234) (lf 8043708243428550230044) (lf 137451705688234) (lf 137451705688234)) (node (lf 8117540287063797563540) (lf 9298113876334496874550) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204444672183) (lf 891820489163980868) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 17044242358287) (lf 7379409277394614468624) (lf 765702099425329178) (lf 17044242358287)) (node (lf 1548449) (lf 9150566932148176764958) (lf 1548449) (lf 1548449)) (node (lf 1126021967399051474) (lf 9298239990318203011150) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 140204578889951) (lf 137455463571574) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 129204361715851) (lf 9297933715856727310360) (lf 137449959735332) (lf 129204361715851)) (node (lf 49483258363979) (lf 7896044227642150830124) (lf 49483258363979) (lf 49483258363979)) (node (lf 1826977) (lf 1157533965415399438) (lf 1826977) (lf 1826977)) (node (lf 3424567) (lf 765690004797308942) (lf 3424567) (lf 3424567)))) (node (node (node (lf 112711552835717) (lf 878297595049787416) (lf 137448885764116) (lf 112711552835717)) (node (lf 134702322458773) (lf 6862963500321660567580) (lf 8781541999571487998020) (lf 134702322458773)) (node (lf 14027448465) (lf 9371846808334429126708) (lf 14027448465) (lf 14027448465)) (node (lf 62129856913457) (lf 891802896977936420) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6641530511650192507012) (lf 963882483530252364) (lf 909817289648668694) (lf 6641530511650192507012)) (node (lf 12685058221) (lf 8043537107742221467678) (lf 12685058221) (lf 12685058221)) (node (lf 103367511432038939215052822) (lf 7896125300132025040954) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775554793) (lf 141304022990916) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270365) (lf 8043618164838932889616) (lf 115454224252954) (lf 270365)) (node (lf 5100863557) (lf 7379517376979811090472) (lf 5100863557) (lf 5100863557)) (node (lf 14832853197) (lf 9372026973210245202010) (lf 14832853197) (lf 14832853197)) (node (lf 2105585) (lf 909804095509020684) (lf 2105585) (lf 2105585))) (node (node (lf 11611234469) (lf 9371756720948718764056) (lf 1126010968523489316) (lf 11611234469)) (node (lf 44535388872717) (lf 9371873825534146887724) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642313) (lf 738678859507204116) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457357) (lf 1107963581577773070) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 1204357) (lf 3539279) (lf 7305649321597894688782) (lf 1204357)) (node (lf 11879686285) (lf 7822239225953552613400) (lf 9003083054849314373668) (lf 11879686285)) (node (lf 114912724082885) (lf 9371900847131911159852) (lf 114912724082885) (lf 114912724082885)) (node (lf 65978214719528) (lf 891801246838079508) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 7527046286980976582794) (lf 963877532842246168) (lf 1098959680723697684) (lf 7527046286980976582794)) (node (lf 1098981675319459988) (lf 8043555121041219354652) (lf 9076707919149887209540) (lf 1098981675319459988)) (node (lf 14027399313) (lf 9371864822732938641460) (lf 14027399313) (lf 14027399313)) (node (lf 16175194345) (lf 1157540563961659428) (lf 16175194345) (lf 16175194345))) (node (node (lf 7822230220957885309060) (lf 963883583041880142) (lf 1107975676205760534) (lf 7822230220957885309060)) (node (lf 16980091037) (lf 7527046288075924013086) (lf 16980091037) (lf 16980091037)) (node (lf 135804653068499) (lf 7896161328929044070458) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905641238713) (lf 1157540566243360838) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1319065) (lf 9372026932528314974224) (lf 891820483057057818) (lf 1319065)) (node (lf 7822338331541218279556) (lf 7600959370658021179432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832803997) (lf 10805583898) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 137448348925964) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188431) (lf 3514795) (lf 1125993374860787726) (lf 188431)) (node (lf 131403384971407) (lf 8043681219631762702360) (lf 8560181056392919564330) (lf 131403384971407)) (node (lf 61028331806795) (lf 7600896323561772761134) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846282987) (lf 141298653020182) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124955787) (lf 878294296917508126) (lf 945837291111596052) (lf 113810124955787)) (node (lf 3825639449) (lf 9371756723147742019612) (lf 9076743949046417866822) (lf 3825639449)) (node (lf 8929188018558074372242) (lf 9150666023434607001652) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528305913909) (lf 891806195512819754) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12416393365) (lf 6346364587667236257808) (lf 16777625622) (lf 12416393365)) (node (lf 12819292335) (lf 7527091324072197799966) (lf 12819292335) (lf 12819292335)) (node (lf 5973385241) (lf 9298113886230101524552) (lf 5973385241) (lf 5973385241)) (node (lf 9372081034555501134042) (lf 1157552661139882058) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1425576) (lf 9297861658262689251352) (lf 137452510068762) (lf 1425576)) (node (lf 48933166964805) (lf 8043744278822639026216) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967070927) (lf 882794047046451212) (lf 14967070927) (lf 14967070927)) (node (lf 3440925) (lf 1126007668377944076) (lf 3440925) (lf 3440925)))) (node (node (node (lf 109962438246532) (lf 3391869) (lf 9076689875064563744782) (lf 109962438246532)) (node (lf 11879702701) (lf 8043744270026546003992) (lf 1126035158182314026) (lf 11879702701)) (node (lf 131406606491851) (lf 9298113871936450363438) (lf 131406606491851) (lf 131406606491851)) (node (lf 138554573144268) (lf 141303753916438) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 9731956877) (lf 918841537910636588) (lf 1126008768426459156) (lf 9731956877)) (node (lf 34638576115755) (lf 9297996768450533867548) (lf 9003056058540317540434) (lf 34638576115755)) (node (lf 134704470319301) (lf 7600977392753112088630) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 141300398063666) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736280084) (lf 7600761199080276983824) (lf 137452510068758) (lf 85837127663781805736280084)) (node (lf 1056825) (lf 8043681222930297585694) (lf 1056825) (lf 1056825)) (node (lf 50033349713947) (lf 9371927886321861476428) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980549853) (lf 1157555961688080488) (lf 16980549853) (lf 16980549853))) (node (node (lf 15637749925) (lf 9371657641756916432920) (lf 7453250307880231714852) (lf 15637749925)) (node (lf 15638012103) (lf 8855247897879028072492) (lf 15638012103) (lf 15638012103)) (node (lf 1056861) (lf 738668406630522894) (lf 1056861) (lf 1056861)) (node (lf 3440941) (lf 666610813532012558) (lf 3440941) (lf 3440941)))) (node (node (node (lf 86321394720907) (lf 878296495001272336) (lf 1126035156303265806) (lf 86321394720907)) (node (lf 64324987412517) (lf 7822131141761518780444) (lf 1044950569250865202) (lf 64324987412517)) (node (lf 7583965263) (lf 7379535397975390371892) (lf 7583965263) (lf 7583965263)) (node (lf 140203773485263) (lf 135250735710234) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 99516071190675) (lf 1144021519950659638) (lf 108856348983318) (lf 99516071190675)) (node (lf 8389107771) (lf 8043744272225569259548) (lf 8389107771) (lf 8389107771)) (node (lf 1761367) (lf 9371909859828724056118) (lf 1761367) (lf 1761367)) (node (lf 140204310192311) (lf 945863684692525124) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 52231030431771) (lf 6641602564839673528336) (lf 945846087204503578) (lf 52231030431771)) (node (lf 1450145) (lf 6641602578033813061672) (lf 1450145) (lf 1450145)) (node (lf 6241869909) (lf 9150548947436481200212) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099733975230) (lf 7748272099076415275020) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1053944579064422538) (lf 7895990173451506008088) (lf 9002893903664964468772) (lf 1053944579064422538)) (node (lf 113813212455051) (lf 7822320301741961707564) (lf 113813212455051) (lf 113813212455051)) (node (lf 1777873) (lf 1157552657113350158) (lf 1777873) (lf 1777873)) (node (lf 3440961) (lf 945833992576483342) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597587) (lf 3359063) (lf 9002749776382260445198) (lf 1597587)) (node (lf 6936768500368374268044) (lf 9371765728147973521432) (lf 891806189405749290) (lf 6936768500368374268044)) (node (lf 13758980293) (lf 8855419034664868462636) (lf 13758980293) (lf 13758980293)) (node (lf 136905372803241) (lf 1157552657516003348) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5301739535) (lf 878300893853155356) (lf 7305649324896429572116) (lf 5301739535)) (node (lf 11437512784544570728498) (lf 6862972507520915324956) (lf 9002956971651933814852) (lf 11437512784544570728498)) (node (lf 5772050515) (lf 9150512901047276126260) (lf 5772050515) (lf 5772050515)) (node (lf 16175145137) (lf 1098968476816801825) (lf 16175145137) (lf 16175145137))) (node (node (lf 3691192343) (lf 1135023667417153620) (lf 891806189405683734) (lf 3691192343)) (node (lf 4228341807) (lf 9297933719155262193694) (lf 4228341807) (lf 4228341807)) (node (lf 999917878962176198) (lf 8043744288718243676218) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9445854497302812229816) (lf 1071965570347876385) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 28590255439909) (lf 6420169582758764707864) (lf 137452107366426) (lf 28590255439909)) (node (lf 1630279) (lf 9371846801737359360040) (lf 1630279) (lf 1630279)) (node (lf 1826911) (lf 639588115115261964) (lf 1826911) (lf 1826911)) (node (lf 3440913) (lf 7748398199865981878284) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10268844165) (lf 3441009) (lf 945833992576712718) (lf 10268844165)) (node (lf 131404458745999) (lf 7822338305145354944536) (lf 7748542331546732412970) (lf 131404458745999)) (node (lf 61028197556239) (lf 9150485876150976970798) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846250155) (lf 108856349040662) (lf 16846250155) (lf 16846250155))) (node (node (lf 927828394321764490) (lf 900827138461597726) (lf 7305793440084505690132) (lf 927828394321764490)) (node (lf 8120639513) (lf 7822239228152575868956) (lf 9076843028238220197958) (lf 8120639513)) (node (lf 48933972369477) (lf 7379535399074901999670) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641320661) (lf 1157536166317735978) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 50029859676187) (lf 7526956208386795044880) (lf 1098986069003108374) (lf 50029859676187)) (node (lf 17114325167) (lf 9371765731446508404766) (lf 17114325167) (lf 17114325167)) (node (lf 14564384981) (lf 9298122893429356281928) (lf 14564384981) (lf 14564384981)) (node (lf 9372076526007534436538) (lf 1157559258209747018) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1333096279248805924) (lf 6420178589958019465240) (lf 137453047005210) (lf 1333096279248805924)) (node (lf 99135754527527676485877828) (lf 9371927866530652176424) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 17114587351) (lf 909815644810723340) (lf 17114587351) (lf 17114587351)) (node (lf 3359007) (lf 9002902897670079692812) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11476770955) (lf 3506557) (lf 8781559984283183562766) (lf 11476770955)) (node (lf 11879686313) (lf 9371927857734559154200) (lf 1071964470836232242) (lf 11879686313)) (node (lf 122609439662223) (lf 9150666020136072118318) (lf 122609439662223) (lf 122609439662223)) (node (lf 138554572898476) (lf 90170758299674) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 14026940557) (lf 981891932828155950) (lf 8560235087493820203028) (lf 14026940557)) (node (lf 138001394393259) (lf 9298059818845317169180) (lf 1126035162745716846) (lf 138001394393259)) (node (lf 119311307415701) (lf 9371864823832450269238) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826975031351) (lf 115454224252961) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 121506572181645) (lf 9150287701274697891856) (lf 137453047005206) (lf 121506572181645)) (node (lf 1564861) (lf 7896161313535881281566) (lf 1564861) (lf 1564861)) (node (lf 138003542139091) (lf 7896161339924160348238) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345000124) (lf 1157559260625666158) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3087368235) (lf 6641602569237720039448) (lf 9076563786369625047076) (lf 3087368235)) (node (lf 14564270277) (lf 7379517379178834346028) (lf 14564270277) (lf 14564270277)) (node (lf 1056849) (lf 1157518572252381198) (lf 1056849) (lf 1056849)) (node (lf 3359023) (lf 7748299121773691174926) (lf 3359023) (lf 3359023)))) (node (node (node (lf 112710479093899) (lf 954870333050617872) (lf 81367216078868) (lf 112710479093899)) (node (lf 93089501971846011145191444) (lf 9150296715071022415900) (lf 137453047005234) (lf 93089501971846011145191444)) (node (lf 5436448785) (lf 8043618184630142189620) (lf 5436448785) (lf 5436448785)) (node (lf 1144046262788374734) (lf 765702099425329185) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 117110136283283) (lf 1135014320964337722) (lf 134148203429910) (lf 117110136283283)) (node (lf 4094009373) (lf 9298140883638609985564) (lf 4094009373) (lf 4094009373)) (node (lf 65426781003847) (lf 9372062982216054931510) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050111280234678) (lf 1157555959272161348) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 104464343359630) (lf 7379508356586416799760) (lf 137449959620634) (lf 104464343359630)) (node (lf 1614019) (lf 8855220874082240544808) (lf 1614019) (lf 1614019)) (node (lf 6241820749) (lf 9371927890719907987540) (lf 6241820749) (lf 6241820749)) (node (lf 1056895) (lf 7231790286609372577804) (lf 1056895) (lf 1056895))) (node (node (lf 11068316686594672508940) (lf 6862999526919656341528) (lf 8560181053094384680996) (lf 11068316686594672508940)) (node (lf 8634004080183119200394) (lf 9371846803936382615596) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1712289) (lf 1157559254183215118) (lf 1712289) (lf 1712289)) (node (lf 3547567) (lf 738668406630465550) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1351813) (lf 3391835) (lf 7231889366900686536718) (lf 1351813)) (node (lf 91277957943850287122169870) (lf 7896044216647034552344) (lf 137450362388522) (lf 91277957943850287122169870)) (node (lf 13758980237) (lf 9298276000423524368428) (lf 13758980237) (lf 13758980237)) (node (lf 136355549880488) (lf 1157559254585868308) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 43433863667727) (lf 918841536836894748) (lf 7231889370199221420052) (lf 43433863667727)) (node (lf 16577454263) (lf 7379508363183486566428) (lf 9003083072441500418116) (lf 16577454263)) (node (lf 118211795902611) (lf 8043735278220454035508) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662547) (lf 141304022728740) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447049751) (lf 1144031966183538774) (lf 1098971775351734294) (lf 47832447049751)) (node (lf 8523341879) (lf 9297942726354516951070) (lf 8523341879) (lf 8523341879)) (node (lf 1108007568553951430) (lf 9298140900131284402234) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204713140443) (lf 1098987169387544646) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 99517413531813) (lf 7379400274593406222360) (lf 1071965570347876378) (lf 99517413531813)) (node (lf 5839118407) (lf 8043699242826365239336) (lf 5839118407) (lf 5839118407)) (node (lf 6376087583) (lf 88520081457164) (lf 6376087583) (lf 6376087583)) (node (lf 3375385) (lf 891789696731332620) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13490135173) (lf 3539313) (lf 7305793436785970806798) (lf 13490135173)) (node (lf 3288719377) (lf 7822347312344609701912) (lf 1126010968926142506) (lf 3288719377)) (node (lf 100949364644900102929432590) (lf 7896134300734210031662) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175161517) (lf 111061479538710) (lf 16175161517) (lf 16175161517))) (node (node (lf 1187857) (lf 981891931754414110) (lf 9076680871163843870740) (lf 1187857)) (node (lf 16711622839) (lf 9371765730346996776988) (lf 1126034060549718086) (lf 16711622839)) (node (lf 64327135043605) (lf 8043618185729653817398) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028021) (lf 1157555957527330858) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 49481915809819) (lf 8855121781696298680336) (lf 1071965570347876374) (lf 49481915809819)) (node (lf 516145) (lf 7822257243650597011486) (lf 516145) (lf 516145)) (node (lf 14564368585) (lf 9372081006510169096264) (lf 14564368585) (lf 14564368585)) (node (lf 1711438235534327868) (lf 141304023040074) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 12416524453) (lf 7526983234382605828120) (lf 1099009158747635738) (lf 12416524453)) (node (lf 114912455614661) (lf 6715425585324827770924) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114587295) (lf 137448348983308) (lf 17114587295) (lf 17114587295)) (node (lf 3490079) (lf 8781596011980690964492) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13624500363) (lf 3408255) (lf 8560235084195285319694) (lf 13624500363)) (node (lf 16174686377) (lf 6346391615862070296604) (lf 945864778902454322) (lf 16174686377)) (node (lf 8191291231262545068174) (lf 6863008549512073887796) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856700463) (lf 108862456250394) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1220629) (lf 927848737702264884) (lf 9003056024455457079316) (lf 1220629)) (node (lf 137451705696443) (lf 8043699236229295472668) (lf 137451705696443) (lf 137451705696443)) (node (lf 134705007206549) (lf 9298086854736732602422) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775538391) (lf 135247849472033) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 990895282853224596) (lf 6420178585559972954128) (lf 1108019656671526934) (lf 990895282853224596)) (node (lf 2105535) (lf 8043744273325080887326) (lf 2105535) (lf 2105535)) (node (lf 138003407855819) (lf 9298122896727891165262) (lf 138003407855819) (lf 138003407855819)) (node (lf 14093889002892771967038) (lf 1108019656671526945) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 96218878664843) (lf 7822194189957278826520) (lf 909817289648783396) (lf 96218878664843)) (node (lf 8560262142083443769540) (lf 9371765739143089799212) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1827033) (lf 1157532865903755278) (lf 1827033) (lf 1827033)) (node (lf 3424565) (lf 1125981280232701966) (lf 3424565) (lf 3424565)))) (node (node (node (lf 112710479126669) (lf 1144021517400522768) (lf 945837291111366676) (lf 112710479126669)) (node (lf 101716973625493) (lf 8043537106642709839900) (lf 137455463219250) (lf 101716973625493)) (node (lf 14027448525) (lf 7896107282434980642868) (lf 14027448525) (lf 14027448525)) (node (lf 1144045712696787118) (lf 882795691481792545) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 117108257235077) (lf 1135017070347386952) (lf 90163309215766) (lf 117108257235077)) (node (lf 12685107373) (lf 6420223629252828135454) (lf 12685107373) (lf 12685107373)) (node (lf 103367511432038939215151174) (lf 8043681238323460374586) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445950812216) (lf 1107993268392067105) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 999903581619609742) (lf 7527091316375616405520) (lf 107756703334426) (lf 999903581619609742)) (node (lf 1613893) (lf 8043591156435308150824) (lf 1613893) (lf 1613893)) (node (lf 6241755165) (lf 9150666042126304673878) (lf 6241755165) (lf 6241755165)) (node (lf 2105599) (lf 738667307118805004) (lf 2105599) (lf 2105599))) (node (node (lf 11879686315) (lf 7896017195049270280216) (lf 1126008769500200996) (lf 11879686315)) (node (lf 44535388921925) (lf 9371864818334892130348) (lf 44535388921925) (lf 44535388921925)) (node (lf 1990851) (lf 141304022548494) (lf 1990851) (lf 1990851)) (node (lf 3490121) (lf 891790796242763790) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 13221601413) (lf 3408225) (lf 8560054940210190172174) (lf 13221601413)) (node (lf 11879702671) (lf 9371783742546483036184) (lf 9002893906963499352106) (lf 11879702671)) (node (lf 13758931085) (lf 8043591159733843034158) (lf 13758931085) (lf 13758931085)) (node (lf 1958123) (lf 90170758299670) (lf 1958123) (lf 1958123))) (node (node (lf 96217938927759) (lf 981891931620196380) (lf 9076563777573532024852) (lf 96217938927759)) (node (lf 3825655849) (lf 7896017197248293535772) (lf 9002920943954426413126) (lf 3825655849)) (node (lf 133605092909203) (lf 9298122882434240004148) (lf 133605092909203) (lf 133605092909203)) (node (lf 1126035163149394130) (lf 882798990016725025) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 10330428900450345598996) (lf 1144052856904466556) (lf 108856349179926) (lf 10330428900450345598996)) (node (lf 12819325111) (lf 7822230222052832739358) (lf 12819325111) (lf 12819325111)) (node (lf 8120901719) (lf 8855365006862502707272) (lf 8120901719) (lf 8120901719)) (node (lf 139105067032763) (lf 137452241600545) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 98967322140804) (lf 7895909108658213191704) (lf 945866977925742618) (lf 98967322140804)) (node (lf 113263121064130) (lf 9150512894450206359592) (lf 113263121064130) (lf 113263121064130)) (node (lf 8523604047) (lf 1157515273583230988) (lf 8523604047) (lf 8523604047)) (node (lf 3490073) (lf 1107962482066341900) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13490266257) (lf 3473785) (lf 7453376396575170412558) (lf 13490266257)) (node (lf 7583703085) (lf 7896161310237346398232) (lf 1126015366972719146) (lf 7583703085)) (node (lf 114912858267791) (lf 9371873826633658515502) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980517069) (lf 141302814277654) (lf 16980517069) (lf 16980517069))) (node (node (lf 10035389081661512728588) (lf 954870334661230632) (lf 8560181044298291658772) (lf 10035389081661512728588)) (node (lf 12416524441) (lf 7822257242551085383708) (lf 8781695125257353756746) (lf 12416524441)) (node (lf 102762974726248130400518164) (lf 7896107283534492270646) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135043461982863540) (lf 1157560355573907498) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 51129237069845) (lf 6198808649475800924176) (lf 945866977925742614) (lf 51129237069845)) (node (lf 499761) (lf 9150422816960100646942) (lf 499761) (lf 499761)) (node (lf 14564270233) (lf 9298113888429124780108) (lf 14564270233) (lf 14564270233)) (node (lf 139105067245757) (lf 1157560358258262098) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15637815465) (lf 8043492068447412797464) (lf 137455328985114) (lf 15637815465)) (node (lf 128107132035271) (lf 7600869300864496861228) (lf 128107132035271) (lf 128107132035271)) (node (lf 1056863) (lf 88520215674894) (lf 1056863) (lf 1056863)) (node (lf 3457321) (lf 666610811652964366) (lf 3457321) (lf 3457321)))) (node (node (node (lf 42334217707533) (lf 3539327) (lf 8781695092272004923406) (lf 42334217707533)) (node (lf 3892740147) (lf 6862900449926877265948) (lf 945866977925742642) (lf 3892740147)) (node (lf 8781650092016033906830) (lf 7822239241346715402292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192090831) (lf 115459526115354) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46732801187861) (lf 1144021519816441908) (lf 90162369609750) (lf 46732801187861)) (node (lf 1548349) (lf 7896161312436369653788) (lf 1548349) (lf 1548349)) (node (lf 9003002018649834406036) (lf 9371900852629469298742) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775308983) (lf 891820487016497220) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 34636696870935) (lf 7526983229984559317008) (lf 90163309215770) (lf 34636696870935)) (node (lf 2105533) (lf 9298140884738121613342) (lf 2105533) (lf 2105533)) (node (lf 1126021967399051466) (lf 9372026966613175435342) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 140204578824415) (lf 141304023400566) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 837765199746654346) (lf 6641611576436974796824) (lf 7305793448880598712356) (lf 837765199746654346)) (node (lf 5235114059) (lf 8043618180232095678508) (lf 5235114059) (lf 5235114059)) (node (lf 1810649) (lf 909815644944941070) (lf 1810649) (lf 1810649)) (node (lf 3522871) (lf 78068681195534) (lf 3522871) (lf 3522871)))) (node (node (node (lf 112711552966797) (lf 878304192119652376) (lf 738671705165348884) (lf 112711552966797)) (node (lf 846777897163456660) (lf 7379472334386467536924) (lf 9002902928456405270596) (lf 846777897163456660)) (node (lf 14027432137) (lf 7822338320538517733428) (lf 14027432137) (lf 14027432137)) (node (lf 13577380161132323209296) (lf 891802894830452772) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 7822122132367603810436) (lf 981896882039767116) (lf 945846087204503574) (lf 7822122132367603810436)) (node (lf 12685058205) (lf 6420241643651337650206) (lf 12685058205) (lf 12685058205)) (node (lf 119311441748167) (lf 8043699252721969889338) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554777) (lf 909835987185123398) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 270361) (lf 7822320286348798918672) (lf 127550328553498) (lf 270361)) (node (lf 5637734469) (lf 7896026211044618059816) (lf 5637734469) (lf 5637734469)) (node (lf 16980353243) (lf 9372081016405773746266) (lf 16980353243) (lf 16980353243)) (node (lf 3416479) (lf 945832893064855564) (lf 3416479) (lf 3416479))) (node (node (lf 103915460059277) (lf 6863008534118911098904) (lf 8781596025174830497828) (lf 103915460059277)) (node (lf 51132458639373) (lf 7896161321232462676012) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528037642281) (lf 765693303332282388) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490125) (lf 137448483143694) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 1597573) (lf 3391829) (lf 7453223274187839537166) (lf 1597573)) (node (lf 12684992677) (lf 7896026202248525037592) (lf 9076870031144286797860) (lf 12684992677)) (node (lf 14027432139) (lf 8043744281021662281772) (lf 14027432139) (lf 14027432139)) (node (lf 65977744687144) (lf 891794098737430548) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 7527046286980976582788) (lf 1144021517937393688) (lf 1107966880112656404) (lf 7527046286980976582788)) (node (lf 9002857885867424645268) (lf 9150359765465805717532) (lf 1126010970670972996) (lf 9002857885867424645268)) (node (lf 16174948497) (lf 7822347327737772490804) (lf 16174948497) (lf 16174948497)) (node (lf 16175194321) (lf 1044925280483049505) (lf 16175194321) (lf 16175194321))) (node (node (lf 2080579607) (lf 981897981551394894) (lf 137449959620630) (lf 2080579607)) (node (lf 9298010295745849426076) (lf 7600833264370896437278) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 135804116164807) (lf 8043735281518988918842) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641107641) (lf 1044943972181000225) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1319057) (lf 5829873772398985314328) (lf 909834881834975258) (lf 1319057)) (node (lf 918844288368394372) (lf 7822320299542938452008) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16980353229) (lf 141303619682337) (lf 16980353229) (lf 16980353229)) (node (lf 3424519) (lf 7231862344203410636812) (lf 3424519) (lf 3424519)))) (node (node (node (lf 581647) (lf 3539297) (lf 882783596854001678) (lf 581647)) (node (lf 12819226767) (lf 9298059816646293913624) (lf 9002902914162754109482) (lf 12819226767)) (node (lf 61028197556295) (lf 8043618181331607306286) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943819) (lf 10804936726) (lf 16040943819) (lf 16040943819))) (node (node (lf 113811198697611) (lf 878296495940796446) (lf 1098959680723894292) (lf 113811198697611)) (node (lf 8120639541) (lf 6863008536317934354460) (lf 1126015368851767366) (lf 8120639541)) (node (lf 8929206032956583854226) (lf 9372026952319524274228) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727329169461) (lf 1157533967294447658) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14563877013) (lf 6420151563962208682000) (lf 891820483057057814) (lf 14563877013)) (node (lf 12819292319) (lf 7822239229252087496734) (lf 12819292319) (lf 12819292319)) (node (lf 8120901705) (lf 9371900862525073948744) (lf 8120901705) (lf 8120901705)) (node (lf 9372081034555501134010) (lf 1071967769371164705) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1491112) (lf 9371648634557661675544) (lf 1071972167417741338) (lf 1491112)) (node (lf 57729259987013) (lf 8855401018067335692328) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114587355) (lf 882782501436162060) (lf 17114587355) (lf 17114587355)) (node (lf 3473693) (lf 7453376395475658784780) (lf 3473693) (lf 3473693)))) (node (node (node (lf 109962438312068) (lf 3416479) (lf 1126008768023805966) (lf 109962438312068)) (node (lf 11879702697) (lf 9298122867041077215256) (lf 891820483057057842) (lf 11879702697)) (node (lf 122609439694991) (lf 9371900848231422787630) (lf 122609439694991) (lf 122609439694991)) (node (lf 138554573144236) (lf 16778534934) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 11879456911) (lf 954870334929666092) (lf 7748542319452104507412) (lf 11879456911)) (node (lf 34638576050203) (lf 9371783744745506291740) (lf 1126027464285159506) (lf 34638576050203)) (node (lf 117112149942421) (lf 7822338321638029361206) (lf 117112149942421) (lf 117112149942421)) (node (lf 69827109511255) (lf 108862456250418) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 85837127663781805736280076) (lf 7822122127965194256400) (lf 1071972167417741334) (lf 85837127663781805736280076)) (node (lf 401441) (lf 7822338308443889827870) (lf 401441) (lf 401441)) (node (lf 12765570287955625000986) (lf 9372026965513663807564) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 16980549821) (lf 1099005860212703265) (lf 16980549821) (lf 16980549821))) (node (node (lf 1400875) (lf 6715371531134182948888) (lf 7748398213060121411620) (lf 1400875)) (node (lf 128107132035269) (lf 9150395803058917769260) (lf 128107132035269) (lf 128107132035269)) (node (lf 761889) (lf 738678859104550926) (lf 761889) (lf 761889)) (node (lf 3457325) (lf 7231790287708884205582) (lf 3457325) (lf 3457325)))) (node (node (node (lf 95117487743115) (lf 878300893047848976) (lf 81365605466132) (lf 95117487743115)) (node (lf 64324987412501) (lf 7895918118056491204636) (lf 1071972167417741362) (lf 64324987412501)) (node (lf 5436465169) (lf 7527109350565335220276) (lf 5436465169) (lf 5436465169)) (node (lf 140203773485231) (lf 141303753916442) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108257235091) (lf 900827140340645946) (lf 111055640674326) (lf 117108257235091)) (node (lf 4094074925) (lf 9298122869240100470812) (lf 4094074925) (lf 4094074925)) (node (lf 65426915254355) (lf 9298140897932261146678) (lf 65426915254355) (lf 65426915254355)) (node (lf 1144050661371822294) (lf 945863682545041476) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 86441664369572614550798358) (lf 8043555114444149587984) (lf 1044925280483049498) (lf 86441664369572614550798358)) (node (lf 2105521) (lf 7379481348182792060968) (lf 2105521) (lf 2105521)) (node (lf 6241869901) (lf 9298122900026426048596) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099197104318) (lf 9002650696090946486284) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1417261) (lf 8043564126041450856472) (lf 1126007669988556836) (lf 1417261)) (node (lf 120410282221707) (lf 7896107278036934131756) (lf 120410282221707) (lf 120410282221707)) (node (lf 2105561) (lf 1071934784021995534) (lf 2105561) (lf 2105561)) (node (lf 3473729) (lf 1098956382188781582) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 106662426919044) (lf 3424599) (lf 9076536752677232869390) (lf 106662426919044)) (node (lf 1433647) (lf 7527109335172172431384) (lf 909820588183666730) (lf 1433647)) (node (lf 112713566560397) (lf 9298140892434703007788) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789159081) (lf 1157555956050935828) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 25840603766799) (lf 878301993364799516) (lf 7453223277486374420500) (lf 25840603766799)) (node (lf 93696104730989123407855638) (lf 8043564128240474112028) (lf 9076743947946906239044) (lf 93696104730989123407855638)) (node (lf 6040485971) (lf 9298086853637220974644) (lf 6040485971) (lf 6040485971)) (node (lf 9445818464106941382832) (lf 1157559255659610148) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 47832447000599) (lf 1144030866671910996) (lf 909820588183601174) (lf 47832447000599)) (node (lf 4228341791) (lf 6641611579735509680158) (lf 4228341791) (lf 4228341791)) (node (lf 1108007568621101266) (lf 9371909862027747311674) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445854497302006923448) (lf 1157555959406379078) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 2953117733) (lf 6641530511643681980440) (lf 909835981346619418) (lf 2953117733)) (node (lf 47834058006599) (lf 7600977385056530694184) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376087639) (lf 725157614727577612) (lf 6376087639) (lf 6376087639)) (node (lf 3457297) (lf 9002776796880513089548) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11342585989) (lf 3457393) (lf 1098956382189010958) (lf 11342585989)) (node (lf 8781505959783715651726) (lf 8043699234030272217112) (lf 8560199070791429079082) (lf 8781505959783715651726)) (node (lf 61028197523471) (lf 9371846805035894243374) (lf 61028197523471) (lf 61028197523471)) (node (lf 15772246187) (lf 108862456250390) (lf 15772246187) (lf 15772246187))) (node (node (lf 927837190414786698) (lf 918841536971112478) (lf 7453367392674450538516) (lf 927837190414786698)) (node (lf 12416639157) (lf 7896026204447548293148) (lf 9003083073541012045894) (lf 12416639157)) (node (lf 64327135158341) (lf 7527109351664846848054) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 945849385739436065) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 50031738724379) (lf 7600743184681767469072) (lf 137452107366422) (lf 50031738724379)) (node (lf 17114325151) (lf 7379535385880762466334) (lf 17114325151) (lf 17114325151)) (node (lf 14564384969) (lf 9298140907827865796680) (lf 14564384969) (lf 14564384969)) (node (lf 1711438235534524508) (lf 1157560357721391178) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 1333122668064800809) (lf 6641539518842936737816) (lf 1099005860212703258) (lf 1333122668064800809)) (node (lf 12101460473106039095364) (lf 9372026945722454507560) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 14967038111) (lf 1157555955514064908) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 1126008767889588236) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13624254603) (lf 3539325) (lf 9002920913168100835342) (lf 13624254603)) (node (lf 11879686289) (lf 9372026936926361485336) (lf 1098986069003108402) (lf 11879686289)) (node (lf 131405532684431) (lf 9372026949020989390894) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 93461307203610) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252850316) (lf 1135014320159031342) (lf 9002956945263654748180) (lf 7674638256168252850316)) (node (lf 138001528610987) (lf 9371846795140289593372) (lf 138001528610987) (lf 138001528610987)) (node (lf 134704738771093) (lf 7822347328837284118582) (lf 134704738771093) (lf 134704738771093)) (node (lf 69277286588470) (lf 141301337702450) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 121508719730837) (lf 9371648630159615164432) (lf 137454523580438) (lf 121508719730837)) (node (lf 1564857) (lf 8043735266125826129950) (lf 1564857) (lf 1564857)) (node (lf 138003542139083) (lf 9371900865823608832078) (lf 138003542139083) (lf 138003542139083)) (node (lf 69826975227999) (lf 1157560360137310318) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 3892674603) (lf 6715389545532692463640) (lf 1125993376337182756) (lf 3892674603)) (node (lf 15638012101) (lf 7527091331768779194412) (lf 15638012101) (lf 15638012101)) (node (lf 663585) (lf 88520215904270) (lf 663585) (lf 663585)) (node (lf 3457327) (lf 8559955861018387841038) (lf 3457327) (lf 3457327)))) (node (node (node (lf 112711552835723) (lf 963877532305375248) (lf 882786895388655636) (lf 112711552835723)) (node (lf 93091568025198314593337380) (lf 9297870667660967264284) (lf 1099009158747635762) (lf 93091568025198314593337380)) (node (lf 7583965257) (lf 9297996781644673400884) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788374702) (lf 1157518573728776228) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 99516339658901) (lf 918844288233209928) (lf 135247849275414) (lf 99516339658901)) (node (lf 8389107757) (lf 9371927859933582409756) (lf 8389107757) (lf 8389107757)) (node (lf 47834326425623) (lf 9372080996614564446262) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 1098986069003108385) (lf 2039929) (lf 2039929))) (node (node (lf 122056529404046) (lf 7822230214356251344912) (lf 891806189405683738) (lf 122056529404046)) (node (lf 1630403) (lf 9150368779262130241576) (lf 1630403) (lf 1630403)) (node (lf 8389369941) (lf 9372026969911710318676) (lf 8389369941) (lf 8389369941)) (node (lf 1056893) (lf 7305577262904345001996) (lf 1056893) (lf 1056893))) (node (node (lf 11068316686594672459788) (lf 7379508360984463310872) (lf 8781541981979301953572) (lf 11068316686594672459788)) (node (lf 8634058123378647646346) (lf 7822338316140471222316) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9445732885817342951584) (lf 1107974028549603342) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408201) (lf 765690004797341710) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1613957) (lf 3490139) (lf 7305676343195658960910) (lf 1613957)) (node (lf 11142328850567662002190) (lf 8043618169236979400728) (lf 7305793452179133595690) (lf 11142328850567662002190)) (node (lf 14027432133) (lf 9372080991117006307372) (lf 14027432133) (lf 14027432133)) (node (lf 131957033337000) (lf 137449759211540) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 87420906365067) (lf 927848736091652124) (lf 7305676346494193844244) (lf 87420906365067)) (node (lf 135252682408119) (lf 7527082315773431414812) (lf 1126035159927144516) (lf 135252682408119)) (node (lf 133605361361107) (lf 9298113875234985246772) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846348531) (lf 93461844148257) (lf 16846348531) (lf 16846348531))) (node (node (lf 5838921751) (lf 1144034165206794330) (lf 1107978974740693014) (lf 5838921751)) (node (lf 4228243487) (lf 6715425577628246376478) (lf 4228243487) (lf 4228243487)) (node (lf 1777753) (lf 9371927876426256826426) (lf 1777753) (lf 1777753)) (node (lf 139105067229403) (lf 1157559257941311558) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 810742502202318980) (lf 7526974227183351070744) (lf 1098987168514752538) (lf 810742502202318980)) (node (lf 47284235075655) (lf 9371864816135868874792) (lf 47284235075655) (lf 47284235075655)) (node (lf 6376054863) (lf 76968028749836) (lf 6376054863) (lf 6376054863)) (node (lf 3408153) (lf 909804095509250060) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13490266245) (lf 3408249) (lf 7748515294555805351950) (lf 13490266245)) (node (lf 7583703087) (lf 7896134288639582126104) (lf 8781596028473365381162) (lf 7583703087)) (node (lf 114912858300615) (lf 8855364992568851546158) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980467917) (lf 141300800765974) (lf 16980467917) (lf 16980467917))) (node (node (lf 26939175854093) (lf 1135014319085289502) (lf 1126007668914814996) (lf 26939175854093)) (node (lf 12416622761) (lf 7379535384781250838556) (lf 1126035160061362246) (lf 12416622761)) (node (lf 102762974726248130400632900) (lf 9371783759039157452854) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641074869) (lf 1098971775351734305) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1286173) (lf 9150269686876188377104) (lf 1098987168514752534) (lf 1286173)) (node (lf 516129) (lf 7896044219945569435678) (lf 516129) (lf 516129)) (node (lf 16711885013) (lf 9371873843126332932172) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025498824769596) (lf 1157555960211685458) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1384613) (lf 7600770210677578252312) (lf 1108016358136594458) (lf 1384613)) (node (lf 119310502125765) (lf 6862999537914772619308) (lf 119310502125765) (lf 119310502125765)) (node (lf 778333) (lf 137449759145996) (lf 778333) (lf 778333)) (node (lf 3522847) (lf 9002956940865608237068) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1155085) (lf 3441023) (lf 9002956941965119864846) (lf 1155085)) (node (lf 16174686353) (lf 6420178592157042720796) (lf 1098987168514752562) (lf 16174686353)) (node (lf 8781587041621250719886) (lf 7379517383576880857140) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 69826438094895) (lf 108860308766746) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 29139004497941) (lf 954870335466537012) (lf 1126027460124409876) (lf 29139004497941)) (node (lf 1126004373065261226) (lf 9298077833243826683932) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 134704470204565) (lf 9371873831031705026614) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775538359) (lf 16778534962) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 990895282853224588) (lf 6641539514444890226704) (lf 137455328985110) (lf 990895282853224588)) (node (lf 1548473) (lf 9298122870339612098590) (lf 1548473) (lf 1548473)) (node (lf 9224371956933029675210) (lf 9371909873022863589454) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138711701987074490430) (lf 1157560360539963508) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 129205167038635) (lf 7895981166252251250712) (lf 945846087204618276) (lf 129205167038635)) (node (lf 1663051) (lf 7379535393577343860780) (lf 1663051) (lf 1663051)) (node (lf 1827025) (lf 891790796242821134) (lf 1827025) (lf 1827025)) (node (lf 3506485) (lf 78067070582798) (lf 3506485) (lf 3506485)))) (node (node (node (lf 112711552868493) (lf 878288798956634136) (lf 1098959680723664916) (lf 112711552868493)) (node (lf 103915996881045) (lf 6641602571436743295004) (lf 7453376426261984362564) (lf 103915996881045)) (node (lf 14027448521) (lf 8043681235024925491252) (lf 14027448521) (lf 14027448521)) (node (lf 1974385) (lf 1157532867380150308) (lf 1974385) (lf 1974385))) (node (node (lf 117110136316053) (lf 1144024269602144328) (lf 882795691481792534) (lf 117110136316053)) (node (lf 12685107357) (lf 6862945487022662680606) (lf 12685107357) (lf 12685107357)) (node (lf 103366625961301253300994070) (lf 9371846811632964010042) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955258445145505848) (lf 1157560357318737988) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1318945) (lf 7896026197850478526480) (lf 108856349179930) (lf 1318945)) (node (lf 46734412161093) (lf 9371756729744811786280) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369885) (lf 9372026971011221946454) (lf 8389369885) (lf 8389369885)) (node (lf 2105597) (lf 765688905285681164) (lf 2105597) (lf 2105597))) (node (node (lf 103915460059301) (lf 8043591147639215128600) (lf 7748542328248197529636) (lf 103915460059301)) (node (lf 51132458688581) (lf 8043708252224643252268) (lf 51132458688581) (lf 51132458688581)) (node (lf 16242262210) (lf 88520618328084) (lf 16242262210) (lf 16242262210)) (node (lf 3539273) (lf 945833992576516110) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 11074183301) (lf 3440993) (lf 8781415869095107444750) (lf 11074183301)) (node (lf 12819226795) (lf 7527172385566955733016) (lf 1126007670391210026) (lf 12819226795)) (node (lf 14832738445) (lf 9150395804158429397038) (lf 14832738445) (lf 14832738445)) (node (lf 2056427) (lf 141298250317846) (lf 2056427) (lf 2056427))) (node (node (lf 113810124972175) (lf 1080971123422527516) (lf 1125993375263440916) (lf 113810124972175)) (node (lf 3825655833) (lf 8043591149838238384156) (lf 9076707920249398837318) (lf 3825655833)) (node (lf 133605361344659) (lf 9371909858729212428340) (lf 133605361344659) (lf 133605361344659)) (node (lf 2007157) (lf 882798996258062378) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107210772) (lf 5756068777307456864272) (lf 111055640870934) (lf 84628054252200188107210772)) (node (lf 12819325103) (lf 7896017198347805163550) (lf 12819325103) (lf 12819325103)) (node (lf 5973401625) (lf 9150512912042392404040) (lf 5973401625) (lf 5973401625)) (node (lf 140204578857179) (lf 137452242083910) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 98967590576260) (lf 8043483061248158040088) (lf 1044946171204288538) (lf 98967590576260)) (node (lf 117661167575234) (lf 7896161319033439420456) (lf 117661167575234) (lf 117661167575234)) (node (lf 6375989279) (lf 765688905285771276) (lf 6375989279) (lf 6375989279)) (node (lf 3522841) (lf 137448349122572) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13490266265) (lf 3506553) (lf 7748524301755060109326) (lf 13490266265)) (node (lf 3288670225) (lf 8043735262827291246616) (lf 1126027461600804906) (lf 3288670225)) (node (lf 122609439695047) (lf 7896161322331974303790) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980517037) (lf 134151224066070) (lf 16980517037) (lf 16980517037))) (node (node (lf 82209907429036952849072140) (lf 981891932425502760) (lf 8781541973183208931348) (lf 82209907429036952849072140)) (node (lf 16711622825) (lf 8043618171436002656284) (lf 9076843030437243453514) (lf 16711622825)) (node (lf 119311307530437) (lf 8043681236124437119030) (lf 119311307530437) (lf 119311307530437)) (node (lf 1117027414004367540) (lf 137450363297834) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 33537051025421) (lf 6420169578360718196752) (lf 1071967769371164694) (lf 33537051025421)) (node (lf 499745) (lf 9297996769550045495326) (lf 499745) (lf 499745)) (node (lf 16711884953) (lf 9371900864724097204300) (lf 16711884953) (lf 16711884953)) (node (lf 16980599005) (lf 137453047005217) (lf 16980599005) (lf 16980599005))) (node (node (lf 1515689) (lf 8855148807692109463576) (lf 137455463219226) (lf 1515689)) (node (lf 14027399367) (lf 7822230229749414133804) (lf 14027399367) (lf 14027399367)) (node (lf 778273) (lf 141296773808142) (lf 778273) (lf 778273)) (node (lf 3506473) (lf 666610811921399822) (lf 3506473) (lf 3506473)))) (node (node (node (lf 42334217805837) (lf 878287698908119056) (lf 1126030758256689166) (lf 42334217805837)) (node (lf 3892756531) (lf 7379409283991684235292) (lf 1098989367538040882) (lf 3892756531)) (node (lf 1712209) (lf 7896026217641687826484) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 141301337702426) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46182978224149) (lf 900827140072210486) (lf 93461307146262) (lf 46182978224149)) (node (lf 4094124085) (lf 8043735265026314502172) (lf 4094124085) (lf 4094124085)) (node (lf 9002984002601856041108) (lf 8043744286519220420662) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204310421719) (lf 909834887673495620) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 52228882915351) (lf 7822131135164449013776) (lf 882795691481792538) (lf 52228882915351)) (node (lf 1515697) (lf 9371927861033094037534) (lf 1515697) (lf 1515697)) (node (lf 1126020867820241098) (lf 9372062995410194464846) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 140204578693311) (lf 639588114645499916) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1053944579064430763) (lf 6862972505321892069400) (lf 7453367401470543560740) (lf 1053944579064430763)) (node (lf 6040420427) (lf 8855274919476792344620) (lf 6040420427) (lf 6040420427)) (node (lf 1810641) (lf 1157536164438687758) (lf 1810641) (lf 1810641)) (node (lf 3522875) (lf 882783596853772302) (lf 3522875) (lf 3522875)))) (node (node (node (lf 6346382602072256233604) (lf 900827138058944536) (lf 882786895388688404) (lf 6346382602072256233604)) (node (lf 1098981675520925860) (lf 7527046286976412385308) (lf 1126008771647684676) (lf 1098981675520925860)) (node (lf 16174948557) (lf 7896125296833490157620) (lf 16174948557) (lf 16174948557)) (node (lf 13577380161132323012656) (lf 909817295487451172) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7822230220957885309074) (lf 1135019269370642508) (lf 1044925280483049494) (lf 7822230220957885309074)) (node (lf 16980091061) (lf 6641602572536254922782) (lf 16980091061) (lf 16980091061)) (node (lf 135804250415315) (lf 9298077849736501100602) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775456473) (lf 1157536168196784198) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 270353) (lf 9371864802941729341456) (lf 134148203626522) (lf 270353)) (node (lf 5637767237) (lf 9371765736944066543656) (lf 5637767237) (lf 5637767237)) (node (lf 14832853149) (lf 9372063014101892137072) (lf 14832853149) (lf 14832853149)) (node (lf 3449251) (lf 137448348893196) (lf 3449251) (lf 3449251))) (node (node (lf 12684992683) (lf 7379517368183718068248) (lf 9002956954059747770404) (lf 12684992683)) (node (lf 100344237589254090412032012) (lf 8043735273822407524396) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129453998121) (lf 882786895388745748) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539277) (lf 6272631653468280750094) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 1204363) (lf 3424597) (lf 7748371179367729233934) (lf 1204363)) (node (lf 11611185293) (lf 8043600154838469885976) (lf 1126030759733084196) (lf 11611185293)) (node (lf 114912724082829) (lf 9298122878036193493036) (lf 114912724082829) (lf 114912724082829)) (node (lf 540493534982635560) (lf 945837291111456788) (lf 540493534982635560) (lf 540493534982635560))) (node (node (lf 1171471) (lf 878288799225069596) (lf 137448885796884) (lf 1171471)) (node (lf 1499191) (lf 9297933718055750565916) (lf 8560235113882099269700) (lf 1499191)) (node (lf 1728595) (lf 7896134304032744914996) (lf 1728595) (lf 1728595)) (node (lf 16175194289) (lf 1157552658589745188) (lf 16175194289) (lf 16175194289))) (node (node (lf 30238650343447) (lf 963886881576763476) (lf 93461844148246) (lf 30238650343447)) (node (lf 1564735) (lf 7822194193255813709854) (lf 1564735) (lf 1564735)) (node (lf 135804653068487) (lf 9298113878533520130106) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854497302812360920) (lf 1044943976006484038) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1351717) (lf 6198808653873847435288) (lf 945863679390810138) (lf 1351717)) (node (lf 954873085387358340) (lf 7896107275837910876200) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 14832738461) (lf 134151224172660) (lf 14832738461) (lf 14832738461)) (node (lf 3375377) (lf 7305649320498383061004) (lf 3375377) (lf 3375377)))) (node (node (node (lf 581655) (lf 3375473) (lf 891790796242960398) (lf 581655)) (node (lf 16040583343) (lf 9371846792941266337816) (lf 9076689890457726533674) (lf 16040583343)) (node (lf 43435743043599) (lf 7600959373956556062766) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943787) (lf 107756703195158) (lf 16040943787) (lf 16040943787))) (node (node (lf 113811198828687) (lf 878300893987373086) (lf 1107966880112853012) (lf 113811198828687)) (node (lf 3825541145) (lf 7379517370382741323804) (lf 8781695123058330501190) (lf 3825541145)) (node (lf 8929206034056095482002) (lf 9372062981116543303732) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 65978550091828) (lf 909820588183601185) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 972878685320454292) (lf 6641512492847125954576) (lf 909834881834975254) (lf 972878685320454292)) (node (lf 17114325175) (lf 8043600158137004769310) (lf 17114325175) (lf 17114325175)) (node (lf 5973286937) (lf 8855401035659521736776) (lf 5973286937) (lf 5973286937)) (node (lf 9372081034554964132026) (lf 1157555959674814538) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1491118) (lf 6198817661073102192664) (lf 1098993765584617498) (lf 1491118)) (node (lf 57729796874311) (lf 9150548923247225389096) (lf 57729796874311) (lf 57729796874311)) (node (lf 14967070879) (lf 891789696731193356) (lf 14967070879) (lf 14967070879)) (node (lf 3490077) (lf 7748524300655548481548) (lf 3490077) (lf 3490077)))) (node (node (node (lf 109962438312080) (lf 3441021) (lf 7748542316153569624078) (lf 109962438312080)) (node (lf 11879702673) (lf 9371909843336049639448) (lf 909834881834975282) (lf 11879702673)) (node (lf 131405532717199) (lf 9298122879135705120814) (lf 131405532717199) (lf 131405532717199)) (node (lf 131957100478636) (lf 17249026070) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 14026940559) (lf 981891932693938220) (lf 8560199058696801173524) (lf 14026940559)) (node (lf 32439015923739) (lf 7822320292945868685340) (lf 9003083080138081812562) (lf 32439015923739)) (node (lf 134704470319253) (lf 7896125297933001785398) (lf 134704470319253) (lf 134704470319253)) (node (lf 69827109511223) (lf 141300532297778) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127663781805736230924) (lf 7895909104260166680592) (lf 1098993765584617494) (lf 85837127663781805736230924)) (node (lf 1056817) (lf 8043699237328807100446) (lf 1056817) (lf 1056817)) (node (lf 12765570287955624935450) (lf 9372062994310682837068) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 139104664395965) (lf 1157559260223012968) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 32438747504683) (lf 7895963151853741735960) (lf 8781415881189735350308) (lf 32438747504683)) (node (lf 14027399365) (lf 9297969755648862617644) (lf 14027399365) (lf 14027399365)) (node (lf 1056857) (lf 765690004797399054) (lf 1056857) (lf 1056857)) (node (lf 3506477) (lf 7305577264003856629774) (lf 3506477) (lf 3506477)))) (node (node (node (lf 112709673787531) (lf 878304191582781456) (lf 738671705165316116) (lf 112709673787531)) (node (lf 33538661720085) (lf 8043492070646436053020) (lf 1098993765584617522) (lf 33538661720085)) (node (lf 5436448841) (lf 7822257255745224917044) (lf 5436448841) (lf 5436448841)) (node (lf 131407411798191) (lf 16778534938) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 99516339626131) (lf 918841538850160698) (lf 115454224056342) (lf 99516339626131)) (node (lf 4094074909) (lf 8855419025868775440412) (lf 4094074909) (lf 4094074909)) (node (lf 65426915254295) (lf 9371927874227233570870) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144050661371822262) (lf 1044942872669356065) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 86441664369572614550798350) (lf 9297933711458680799248) (lf 1098968476816801818) (lf 86441664369572614550798350)) (node (lf 2105505) (lf 7527055300772736909352) (lf 2105505) (lf 2105505)) (node (lf 8389369947) (lf 9371909876321398472788) (lf 8389369947) (lf 8389369947)) (node (lf 9445881518900173848766) (lf 9076437672385918910476) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 24741897609229) (lf 9297942723055982067736) (lf 7453376408669798318116) (lf 24741897609229)) (node (lf 8634058124478226456770) (lf 8043681230626878980140) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1777825) (lf 1157555955648282638) (lf 1777825) (lf 1777825)) (node (lf 3506497) (lf 1107963581577740302) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1155205) (lf 3473751) (lf 1125990076325855246) (lf 1155205)) (node (lf 61026049810447) (lf 7600896311467144855576) (lf 945849385739501610) (lf 61026049810447)) (node (lf 14832738507) (lf 9371927868729675431980) (lf 14832738507) (lf 14832738507)) (node (lf 136904835670185) (lf 1098959680723755028) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 43432789811215) (lf 878304192388087836) (lf 7748371182666264117268) (lf 43432789811215)) (node (lf 11437512784544570728470) (lf 6715425576528734748700) (lf 1126015368717549636) (lf 11437512784544570728470)) (node (lf 6040502355) (lf 9371873829932193398836) (lf 6040502355) (lf 6040502355)) (node (lf 16577896691) (lf 1107975676205760545) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691241495) (lf 981902379597906006) (lf 945849385739436054) (lf 3691241495)) (node (lf 8523341883) (lf 6862972508620426952734) (lf 8523341883) (lf 8523341883)) (node (lf 1108004270019068102) (lf 8855419042361449857082) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445854496202495295672) (lf 1098987168514752545) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3489988645) (lf 6715317487938654404632) (lf 945864778902454298) (lf 3489988645)) (node (lf 5302198343) (lf 7822338313941447966760) (lf 5302198343) (lf 5302198343)) (node (lf 6376087631) (lf 725160913262510092) (lf 6376087631) (lf 6376087631)) (node (lf 3490065) (lf 1125993374726569996) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13490069637) (lf 3482023) (lf 1107963581577969678) (lf 13490069637)) (node (lf 3288719405) (lf 9298077831044803428376) (lf 9002920928561263624234) (lf 3288719405)) (node (lf 61029271330831) (lf 8043699246124900122670) (lf 61029271330831) (lf 61029271330831)) (node (lf 16980517099) (lf 141300532297750) (lf 16980517099) (lf 16980517099))) (node (node (lf 927837191354318991) (lf 954870333990141982) (lf 7748515297854340235284) (lf 927837191354318991)) (node (lf 12416639145) (lf 8043600157037493141532) (lf 1126030762014785606) (lf 12416639145)) (node (lf 46734814781461) (lf 7822257256844736544822) (lf 46734814781461) (lf 46734814781461)) (node (lf 134706483601589) (lf 1157540564364312618) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 50031738740763) (lf 7822104113566684741648) (lf 909835981346619414) (lf 50031738740763)) (node (lf 516157) (lf 7527109338470707314718) (lf 516157) (lf 516157)) (node (lf 16711885015) (lf 9371927884122838220872) (lf 16711885015) (lf 16711885015)) (node (lf 1711438235534524476) (lf 137452510068769) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 10920940896786848227364) (lf 6862900447727854010392) (lf 1108013059601661978) (lf 10920940896786848227364)) (node (lf 12101532535098593321030) (lf 6641611587432091074604) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 17114587343) (lf 1098966829160628236) (lf 17114587343) (lf 17114587343)) (node (lf 3440927) (lf 1126010966912876556) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11476787339) (lf 3359103) (lf 9076707889463073259534) (lf 11476787339)) (node (lf 16174686381) (lf 9372080980121890029592) (lf 137452107366450) (lf 16174686381)) (node (lf 131406606491791) (lf 9298276001523035996206) (lf 131406606491791) (lf 131406606491791)) (node (lf 69826572574799) (lf 10804936730) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14161191059) (lf 900827139937992756) (lf 9076743921558627172372) (lf 14161191059)) (node (lf 104466222637226) (lf 7822338307344378200092) (lf 104466222637226) (lf 104466222637226)) (node (lf 134705007206597) (lf 7896134305132256542774) (lf 134705007206597) (lf 134705007206597)) (node (lf 65978684325942) (lf 141302814277682) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 846764701413179532) (lf 6198817656675055681552) (lf 1099009158747635734) (lf 846764701413179532)) (node (lf 1564849) (lf 9150539910550412492830) (lf 1564849) (lf 1564849)) (node (lf 122610245066955) (lf 8855401038958056620110) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093889002893308969022) (lf 137454926282785) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 3892690987) (lf 7379472332187444281368) (lf 882795691481907236) (lf 3892690987)) (node (lf 15638077641) (lf 7822239236948668891180) (lf 15638077641) (lf 15638077641)) (node (lf 106390194915959185433296928) (lf 882783596853862414) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522863) (lf 9002677718788222386190) (lf 3522863) (lf 3522863)))) (node (node (node (lf 112709673787525) (lf 981891930814890000) (lf 891794094777614356) (lf 112709673787525)) (node (lf 93091568025198314593337364) (lf 9371657643955939688476) (lf 137454926282802) (lf 93091568025198314593337364)) (node (lf 5436416017) (lf 9371783757939645825076) (lf 5436416017) (lf 5436416017)) (node (lf 1080995317913600174) (lf 90163309215777) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 117108525703317) (lf 954873085252239432) (lf 16777429014) (lf 117108525703317)) (node (lf 8389107741) (lf 9372026939125384740892) (lf 8389107741) (lf 8389107741)) (node (lf 65426781003799) (lf 7822320309438543102010) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440393833) (lf 1098986072023400516) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 122058542678175) (lf 8043591143241168617488) (lf 1098971775351734298) (lf 122058542678175)) (node (lf 1663171) (lf 7379508369780556333096) (lf 1663171) (lf 1663171)) (node (lf 6241820701) (lf 9372081013107238862932) (lf 6241820701) (lf 6241820701)) (node (lf 1056889) (lf 9002677717688710758412) (lf 1056889) (lf 1056889))) (node (node (lf 97318390292645) (lf 7527082313574408159256) (lf 9002902910864219226148) (lf 97318390292645)) (node (lf 8634058124478159274122) (lf 7896125292435443646508) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990891) (lf 1157560353694859278) (lf 1990891) (lf 1990891)) (node (lf 3424585) (lf 78068681228302) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 10000375941) (lf 3539291) (lf 7453250295785603809294) (lf 10000375941)) (node (lf 11879702699) (lf 8855274908481676066840) (lf 7453367404769078444074) (lf 11879702699)) (node (lf 14027432077) (lf 7600869301964008489006) (lf 14027432077) (lf 14027432077)) (node (lf 136355079848104) (lf 10804740118) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 96216999387275) (lf 954870333855924252) (lf 7748398204264028389396) (lf 96216999387275)) (node (lf 1515577) (lf 7600869292068403839004) (lf 7748542346939895201862) (lf 1515577)) (node (lf 133605361377491) (lf 9371900851529957670964) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 93469293297706) (lf 16577880275) (lf 16577880275))) (node (node (lf 387339256781275159) (lf 1135039060579942512) (lf 137450362322966) (lf 387339256781275159)) (node (lf 8523341871) (lf 6862999530218191224862) (lf 8523341871) (lf 8523341871)) (node (lf 5973401685) (lf 9372026955618059157562) (lf 5973401685) (lf 5973401685)) (node (lf 139105067229371) (lf 1107994370789785670) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 98967590600869) (lf 7600761203478323494936) (lf 1107994367903711258) (lf 98967590600869)) (node (lf 118211393167559) (lf 7896134297435675148328) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523604055) (lf 88520081489932) (lf 8523604055) (lf 8523604055)) (node (lf 3424537) (lf 945832893065084940) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11342651537) (lf 3424633) (lf 9002893891570336563214) (lf 11342651537)) (node (lf 3288703017) (lf 9298086838244058185752) (lf 9002956957358282653738) (lf 3288703017)) (node (lf 131405666967755) (lf 9150512897748741242926) (lf 131405666967755) (lf 131405666967755)) (node (lf 16980467885) (lf 115459526115350) (lf 16980467885) (lf 16980467885))) (node (node (lf 44531361898509) (lf 900827139132686376) (lf 7453376399873705295892) (lf 44531361898509)) (node (lf 12416622745) (lf 7527109337371195686940) (lf 8560235117180634153034) (lf 12416622745)) (node (lf 102762089264516544363790356) (lf 7527172402059630149686) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664330421) (lf 1098971778372239402) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15944730714125) (lf 9297843639466133225488) (lf 1107994367903711254) (lf 15944730714125)) (node (lf 1056831) (lf 8043618172535514284062) (lf 1056831) (lf 1056831)) (node (lf 14564368537) (lf 7896161338824648720460) (lf 14564368537) (lf 14564368537)) (node (lf 16980599029) (lf 1098993765584617505) (lf 16980599029) (lf 16980599029))) (node (node (lf 15637749925) (lf 7822131139562495524888) (lf 137454926282778) (lf 15637749925)) (node (lf 128106595147973) (lf 7379508371979579588652) (lf 128106595147973) (lf 128106595147973)) (node (lf 778329) (lf 141304022532108) (lf 778329) (lf 778329)) (node (lf 3408169) (lf 9076743917160580661260) (lf 3408169) (lf 3408169)))) (node (node (node (lf 24740957921293) (lf 3473791) (lf 9076743918260092289038) (lf 24740957921293)) (node (lf 32439284441139) (lf 6641539521041959993372) (lf 1107994367903711282) (lf 32439284441139)) (node (lf 8781650092566125297806) (lf 7527091336166825705524) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 61580100878382) (lf 111061479538714) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 46731190542357) (lf 981891933230809140) (lf 1126034057194274836) (lf 46731190542357)) (node (lf 137451571470506) (lf 9371864809538799108124) (lf 137451571470506) (lf 137451571470506)) (node (lf 9003002018649834406084) (lf 7896161326730020814902) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204444672215) (lf 17249026098) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8117414157133615890572) (lf 6862900443329807499280) (lf 137455463219222) (lf 8117414157133615890572)) (node (lf 1548465) (lf 8855419026968287068190) (lf 1548465) (lf 1548465)) (node (lf 999920078253867210) (lf 9150666037728258162766) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 140204578889967) (lf 141304023384180) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 129205167055019) (lf 8043555118842196099096) (lf 1098968476816916516) (lf 129205167055019)) (node (lf 50033081294923) (lf 7527109346167288709164) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105567) (lf 891801246435426318) (lf 2105567) (lf 2105567)) (node (lf 3359031) (lf 738668406630432782) (lf 3359031) (lf 3359031)))) (node (node (node (lf 95118293049477) (lf 878296495538143256) (lf 1107966880112623636) (lf 95118293049477)) (node (lf 134702859460757) (lf 6715389547731715719196) (lf 7748524331441874059332) (lf 134702859460757)) (node (lf 16174948559) (lf 9298059832039456702516) (lf 16174948559) (lf 16174948559)) (node (lf 62129856913489) (lf 891802890870751265) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136348821) (lf 954875284275494988) (lf 891802890870751254) (lf 117110136348821)) (node (lf 16980091067) (lf 7822176178857304195102) (lf 16980091067) (lf 16980091067)) (node (lf 103367511432038939215151126) (lf 7822338323837052616762) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955257345633878072) (lf 137452107366433) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270367) (lf 9371765723749927010320) (lf 111055640870938) (lf 270367)) (node (lf 46184589230149) (lf 6863008542915004121128) (lf 46184589230149) (lf 46184589230149)) (node (lf 14832853205) (lf 9372081014206750490710) (lf 14832853205) (lf 14832853205)) (node (lf 2105593) (lf 76969169567756) (lf 2105593) (lf 2105593))) (node (node (lf 95119232770189) (lf 9297969744653746339864) (lf 9076707901557701165092) (lf 95119232770189)) (node (lf 42336231399437) (lf 8855364991469339918380) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 88520618360852) (lf 1908841) (lf 1908841)) (node (lf 3391821) (lf 1098956382188814350) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 13221666949) (lf 3473761) (lf 9002776797980024717326) (lf 13221666949)) (node (lf 11745452175) (lf 7822320290746845429784) (lf 7453376411968333201450) (lf 11745452175)) (node (lf 8117504253868195217548) (lf 9297969756748374245422) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925323) (lf 93461307203606) (lf 1925323) (lf 1925323))) (node (node (lf 113811198713999) (lf 1135014318951071772) (lf 882786895388885012) (lf 113811198713999)) (node (lf 8120639543) (lf 9150395794262824747036) (lf 1126010970805190726) (lf 8120639543)) (node (lf 8929206034056162730178) (lf 9298140896832749518900) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867093) (lf 1157532867782803498) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330573028833030774806) (lf 5829855753602429288464) (lf 115454224252950) (lf 10330573028833030774806)) (node (lf 12819325087) (lf 8043591150937750011934) (lf 12819325087) (lf 12819325087)) (node (lf 5973385289) (lf 9371873840927309676616) (lf 5973385289) (lf 5973385289)) (node (lf 138005018534075) (lf 141304023007302) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 12282355881) (lf 8855139800492854706200) (lf 1098989367538040858) (lf 12282355881)) (node (lf 117661570228418) (lf 8043735271623384268840) (lf 117661570228418) (lf 117661570228418)) (node (lf 8523603999) (lf 765700456734605324) (lf 8523603999) (lf 8523603999)) (node (lf 3375389) (lf 7305793435686459179020) (lf 3375389) (lf 3375389)))) (node (node (node (lf 92369178460292) (lf 3539321) (lf 8560181040999756775438) (lf 92369178460292)) (node (lf 7583703081) (lf 9298113859841822457880) (lf 1126030760135737386) (lf 7583703081)) (node (lf 131405532717255) (lf 8043735274921919152174) (lf 131405532717255) (lf 131405532717255)) (node (lf 16174915757) (lf 141303619682326) (lf 16174915757) (lf 16174915757))) (node (node (lf 10035389090458612408334) (lf 878300894926897196) (lf 9002902902068126203924) (lf 10035389090458612408334)) (node (lf 16711622809) (lf 8855274910680699322396) (lf 1126030762283221066) (lf 16711622809)) (node (lf 121510330785989) (lf 9298059833138968330294) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135041812513849524) (lf 141304022777898) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 51129237069837) (lf 6862891436130552741904) (lf 1098989367538040854) (lf 51129237069837)) (node (lf 466993) (lf 9371783745845017919518) (lf 466993) (lf 466993)) (node (lf 1794139) (lf 9298122895628379537484) (lf 1794139) (lf 1794139)) (node (lf 16980598973) (lf 137453047652434) (lf 16980598973) (lf 16980598973))) (node (node (lf 15637881001) (lf 9150296712871999160344) (lf 7231889378995314442276) (lf 15637881001)) (node (lf 128107668906183) (lf 7896017206044386557996) (lf 128107668906183) (lf 128107668906183)) (node (lf 761945) (lf 88520215707662) (lf 761945) (lf 761945)) (node (lf 3522857) (lf 6051198666989325418510) (lf 3522857) (lf 3522857)))) (node (node (node (lf 24191134990349) (lf 878288798419763216) (lf 9076897040647423164430) (lf 24191134990349)) (node (lf 1482805) (lf 7526983236581629083676) (lf 1107996566926999602) (lf 1482805)) (node (lf 5436465229) (lf 9297978767246163886132) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735727) (lf 134151224066074) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46182978256917) (lf 981891933365026870) (lf 3355656214) (lf 46182978256917)) (node (lf 4094124077) (lf 9298113862040845713436) (lf 4094124077) (lf 4094124077)) (node (lf 9003002017000365523092) (lf 9150548930943806783542) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310421687) (lf 1157536168062566468) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 34636696870927) (lf 8043492064049366286352) (lf 891802890870751258) (lf 34636696870927)) (node (lf 1515681) (lf 9372026940224896368670) (lf 1515681) (lf 1515681)) (node (lf 1126021967331868874) (lf 9372081009808703979598) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 140204310388959) (lf 7305550241306580729868) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1053937981860438154) (lf 7379481339386699038744) (lf 7748515306650433257508) (lf 1053937981860438154)) (node (lf 6040436811) (lf 9297996777246626889772) (lf 6040436811) (lf 6040436811)) (node (lf 2105565) (lf 945844441963970574) (lf 2105565) (lf 2105565)) (node (lf 3375425) (lf 891790796242731022) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7526974222789667537028) (lf 918841536568459288) (lf 891794094777647124) (lf 7526974222789667537028)) (node (lf 1098981675520925844) (lf 7822194192156302082076) (lf 7748542345840383574084) (lf 1098981675520925844)) (node (lf 14027432081) (lf 8043699249423435006004) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279995991730552880) (lf 1157536165915082788) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7822230218758660702340) (lf 1144026468625399884) (lf 1071946878649925654) (lf 7822230218758660702340)) (node (lf 12684992669) (lf 6862963501421172195358) (lf 12684992669) (lf 12684992669)) (node (lf 135804250415303) (lf 9371864826031473524794) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775325369) (lf 945864778902454305) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1319071) (lf 7896161305839299887120) (lf 135247849472026) (lf 1319071)) (node (lf 117111747322053) (lf 7379535391378320605224) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832804045) (lf 9372081028500401651824) (lf 14832804045) (lf 14832804045)) (node (lf 3482023) (lf 891789696731136012) (lf 3482023) (lf 3482023))) (node (node (lf 11611234445) (lf 7527091320773662916632) (lf 9076743930354720194596) (lf 11611234445)) (node (lf 12249052440094493458444) (lf 9150539918246993887276) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66527500509225) (lf 882794047583322132) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359055) (lf 738668407570071566) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p34421 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c8463086a105d220141b9841b06fe336c290856d0e6a211c3be88070976034c06d8cd582ae2aca402c7730eee33ac3ba8ced18c21a8479c877919d217e466085fb16fa17942ef84d71de2336c2578035007a384c081807b27291f4e3b987790f82238c3ba86450c860fc43e985f50ee61ddc675877919d217e466085fb16fa179401e8a0b0a520aac01d897708e209040be869d0eea33b43b485df06ce0d6c40286af09b2318406982e902421e543cb877b0efa210c3c58735018215d402a9392900b1dcc3bb8ceb0a520aac3bc8ce902fa1a742fd8b7d0bf21dd4676836106b61b0466d81930ada09ec06981210f2a1dec402837909751f4e3bc87750f82190c322877319d21ddc67585f9198217ec5be87690bca177c2eb836106b60dcc205837f0d721b0466d868f0d22064c2aa827b19ce00ec1dc80d312ee14240be84712692338a3e0c7770eea0d841ad85ef0fa61f0466a827b0d7532d620d807e8f831f4c1b0835b196a1f04610c69d04fd1f069cc8cb5030e187c31087730ef233a43ba8ced0ed2177c02a820717a608ec17681ed0f821f143bd877f1052212439a85c10aea19f45598c2126d24b5a9ccccb50fa6187430f85ef0ee61ddc675877919d21dd467687690bd2177c1b3835b02ae2acc2ba82ef0e6a210c3bd88291cc21ae49cf93610c96332c0c9846916fa08fc2fd86809cc30d6c1b0827e996b1f4c2f787730eee33ac3ba8ced18c21aec35093991cc11f4e3b9877719d61dd4676876901a632d40c3801d273a31840ce86a105d20a9431c827119961f4c2b8877d108e1cd29ceccb5273a4e6430e861f0ee61ddc675877919d21dd467685e91eae1a7c66d939f26c2192c0c98b7d0c264e862fd8f48a73f1dcc3bb8ceb0ef233a466086110bf23d229cec5ef0eee1dd413c86ba996b18742f787730eee33ac3ba8ced196a318435d939b8d423d5a65ac5ef0eee1dd41b0835b196a1ae413e4cb58c3a187c31087730bbe175c1ad835301ee2acc16a855b196a339c0968e68a7334e6400b80d30c3a01543b9877719d61de4674877519da061c1038bd3033a08ec17681ed0f8a1dfc3d28f570d3e336c07a80f714162acc0bd8575028d4e6602a87730eee33ac3bc8ce90eea33b43b485e50bbe33540c3820717a6192c11d82ed03da106c3e284e10efe336c424869f272315b439a4cd58ee61ddc675877519da0d841ad828518c21a8474693911c2530863b9877919d217a42eb836506a6193411684571842194c66a4e618ee60d6c2ef836702ae2acc6d88e13026e39829cbc01100194e562ef836706b605529c9c15515652cae3b985d706ce0d4c7308e3f02de2cac0ac81a7043e37aa9c8c2611da14e2675c8db10ee60d941ad93891d194e3e2ba82ef271b050c9c5c7a70f02212c39a53898416079c5e953879e3e10947a853858ef21dd430d8642a70709a40c8538183ca072a9bfc7790eea1884321537d8ee616bc2f6537b8afa05529bcc60b0e1d2a1e9bc82e305be2a1a9bcca7905da2b0a9bbc3490dea4d443f1537586da0e7a9b9d34f028d4dc61a985d702e14d1e2e7934709754dbe3b5856326d7173c9b58750a6db173c987936ba67220629b4c2fb0302039c0a947d18ef61f44138484f909e2144420536783020bd418d8368a6cb1a442fa535786d611d42d1935f26ae17b41f0853307114d8e34a8294a6c30dfc2bf841ea6bf15dc2bc8388a6bb0f84229535b8fc20d229abc47526ae17b21c3c36b070d4cee99d8348a6b31a3c3735357876a114a9aad3390f3d4d4e3c18824a6a31df441b534f8b9e1e84422881aa693158c9a4534da63605029a4c58d269109ae184826aa69706042c3807b02a94d2628b84890b9e12dc9a3c81b268b211440248218f0220842e7534185da4d029a1c5d308a54d062b881ed08021f1c3fdc8230ff54cfe14c86cb267b0d24987933b8fbe4ce6428884ea66f0f842ab5335a402150c8fc426b85ba0a6412b834904d61f4442287e0a66714e438653318c3a1922997c4d504f94cb6307870ea657270435089be9b3718743234d999b3636641b4532984960be40c9820a9d233a447498368a64f20e43e953258d2a17d2991c62b0be94c860c982f904f94c7e17c824b06d105ae0bf816aa63b18742fa531b8f4e0d243c087e69d2f3a6474b836884e70c6c16741b384e606cc0cd530d85de4c3298cc36f0c5a0fba3aac76b0b2e1d5298bc7570dd54c5631185f487fb0f5c1fe439986da0e62989c7f9105e1e92988c76b0b361d52987c76b0ea94c363b685750692051c3f0930b908a1e82984c7710cfe4c1e1a4882d105e1f92405c85110151ffe42887fe9ab31de43ba87731abe19446ac53058bd20d9c1b2807501994c0e21083de9ae71de43bb8d72a603005400652ff803a00326b9c5fd0bfe35ca97ec7790ee619aa97dc26303214be60e88644a5ef0fc41be52ed8ef21dd497652f5895a1232978c7790eea4bc2979c13702614bc60fc8644a5df0b1c12e52ed8816190a975c13701bd4ba6073800ca5cf098c12d52e58eee1dd426386b8a5c70fc41ee52e18d92357296fc42507bd4b7600d92d2a5b71ddc3b985050dc94b6602480c30159018609b8060a5af003c2f892d2a5ab003c969c0490019305e3bb8775182e30dc3508c38a5a3142c37252cf8ef21dcc110866ca59b11b411f85fd0cfd) (ReplayFast.packedGroup 6 0x1e2a626c7750ee61de46bf87771afa1a7c3508d6d01ea32923edc7830fb51f5e42887d682e7003c02a87790ee624640b9800d06ce0d842f2812701a61dd43b987791afe1ddc6be876901ca038c0708d6d194a1b04577856d0d3e0ba46c287e1a7164eea0b9c36706c2179409380d30eea1dcc3bc85d706a601240b98b5f0fc22bbc035c06b00d2192a3f0c177009601543ba87730ef235fc3bb8d7d0ed20d6c2ba82ef27761e843bd87e1189a30449b88bad055208dc1a48311061a08fc1398d16a6e31dcc3bc803d006e34c44c1823926e131363ba87730ef235fc2ba817700aa4eec3d0877b0f120124025836506a601940368983012211ac0608233189a4e14116537188de05e43c480c0a69f05e409585931b834d3c0a243e38ef21dcc2f485df06ce0d941ad841f07ca01441f18d79019a05549b88d5b13062bbc5af808f025637029e3c2ab0de6048441e879b90461e6a9e2c2350d014f0e028800ca783114c228861b0ef21dcc114866ca77f186c33553bd9e123c8c2128f42a7770bbc0a353b98ef21dcc234845f1ab54ede06784a29d1b1a8474653b5874a0de29d9c21f27634e240d353af8ef21ddc3ba86b90bde19129d6c7ab10314eae2e793a98f2e20e440e53a78bae0d9c1a9816e8f1b1dfc3c653a5904e1eae42887aa900b201440353a38c3619b29d0c36b003e0e226a1c1211862051a0c5c18b0eea1ddc3bc8d430d71062e3bc8775031617c4321418b80221de43ba836506b6192c9ca864326fe18740f2825f04f203d4075820b001a019401f81a903154e7e3bb87730d1e1b949cec4e309154e6e22b9374a7330e441bd4e35851238d20c5c18b1d251b263648d74a7271ddc3ba80e901ce1b029c4c36106a60a52997c36106b64cbc13d52cf879a0e12768c7790eee070430947918f061e426a3c28704b1351631392ce9a331de43bb81b70c2502463bb87731a8e1de46a287750c96024468c864326fe1874994861327422e5268cc091271203dc4bec1b5033503de3ba87791da2192a048c7750ef2192c3b987771a8e35246a287690bbe0d9c1ad8055040e4e4c04880f719060ba415293951e8e36142fc85fb1a322e5401d803d12fa28c412084710a5203043c4878b0ef61df442187970e6a04842ba80d302a62b5a9cac7790eee1dd435d8d438bde190a07bc0550eea1de43258207272607fc3b9877706c20d6c9ca86430bde187430f86b91a862b5c07b827aa72b1dd43bc864b040e0d841ad827ca7271ddc3b98d470eea35241b0835b0d3a1a8434f8c831a7a0a1406980f701ea2b5c51881790aea0bbc0a38529055634d60908c318f4221143ca40918eea1de432581ff00aa1dcc6a287690bd2175c1b283530bee190c9c2861d0c3e350c56b807112fa05f412084710d0220c43c0878f017a021c11684571862024469a4d438ee61dd46a487690bbe175c1ad835302f215d4177873510961e043d3814505aa156c67f812d1a8520b63bf882ca7131dd43bc864b001e004c768c36506b64dfc10547f1905e1fc2705c2070c8933ae007800c99d31fbc41c882a99ab0dcc5bec0d309c11efe3c187be8fa71ddc3ba836106b61b041c4801f004209ea3e0c01700190eae026800c847f1f043b9877719d61de43ba85e50bbe175c321823f0756146c29085250a52338c66d8cc114160dfc26b84d901ea1aec347850c875708fc3bc87750f82190c3e987730eee33ac67687690bca177c66a80d316fa1a7434f86a119b6318426b80f501ee0dcc1bf8a0b156633042ba82ef07561dec421873287571dcc3bc8ce908da1ddc67582ab02f61da42f285d70f2a1fb441a811d07561bd427886c30a1a338a5bec7d30ee61ddc675877919d21dd467687691c162df45594e0b99aa034c3e987730eee33ac3b48e0b0dee20d441e877b0f02210c3cd8ed114164da60bd8120a5af090423886809da31dd43b98ced0ed203bc0768cdb18c215b4746c2e90e69382e15582a5141603b46304cd5847e1de43ba87c10c8619143b985df06ce0d6c66a8e0b156601ec0ab4e0b8fa61dcc3bb8ceb0ef233a43ba8ced0ed22df62ba82ef0e6a2cac421833f05520aac3bd8b7d141620a4340803d08da330266ac7730eee33ac3ba8ced0bca177c34e869f09b6336a595c2ef0aea1bdc39a8977906a20de4228842847f1de43ba87c10c8619143e987730eee33ac6748ced0ed2177c1b3835b16562df4154823f1c16034c7468ed10dee20d441b877b0efa210c41586810b8211c439a897705de01d466a4ed19c16034c3b9877719d617941b383610a52049c5054e8d9c16034c3ba87730eee33ac676836106b61a74350827f18c1382e3b9877719d62cac5be82a9090e1dd43e98ced0ed2382c34f85210ada1bdc25c93451069382e59587790eea1f0432183f10fa61dcc66d8e8d1c1613141be8ee89d1b1ddc3bc861296571de43ba87c10c8a1dcc3bb8ceb19da238c1b08e130bea1a64990939b18c11f4e3e0877311c61f4c5958e138d2617d2595c7730eee33ac3ba8ced0ef233a42fd8b7d06c21f04322932118c21a8476887d30bf2330401a803d036a1dcc3bb8ceb0eea33b463086a111c63a341308e13019e03e4006806916564e22402c839108d1e763c1879c8fa71f4c3b9877919d21ddc67585f9198217ec5be87c10eea33b43b485df06ce0d841ad86450c86)) (q (ReplayFast.packedGroup 6 0x35fc2ba82ef031635b415280f5028a017460883f101e629343bb8d7d0a520aac3d080d5194a1c7c34e876906c20d4c07b87350326210c3bd88350de61b0c390c29503491c7e3ba87730ef235fc2ba82ef031635b415280f3149a1ddc6be852905561e8406a8ca501a6398207ac7730ef2062c6b680f3149a1dd46bf857505de0a943bb8d7d0a520aac3d080d5194a034c1b0835b18421e9c3c0884b0ee61de407a40f3854a1dd43b987791afe0bbc2ba81790ed217941b380f2854b03ac03287790ee617a42f285df0bae0d9c1b0835302de2d7c094812b1a2e35e42ad85570e421c7c1528a4d024e313497284c51b623bc4795841f07ee02420c5c0eb0eea1dcc3bc8d7f05de15d43bb8d7d0ed217942ef85d706ce0d841a9869f0a421eec0b78b5f025635e42ab84870e62211c3be88070972034c06b818a8f771dcc3bb87791afa1dd46bf869f05de15d40bc87690bca0d9c1b082d5149a049c069938c85ab14840bc82ab01ae0b520c5c127149903ae03587790eea1dcc2eb836706c20d4c0b78b5f01d635e4095818b149a041c11f8e690c524d8c39147a182f20b5669a814283171dcc3bc83530bae0d9c0b78b5f02561dd46bf82ef0aea05e43b485e501e70d840c540eb8eea1dcc3bc8d7f05de15d40bc87690bca0d9c1b080eb01e629340c5c12701a631349c640f381d61dcc3bc83530bae01ac1b3816f16be1dd46bf87771afa17942ef8109020e35d411f80f3031635b424885590a1a18a4370872483170aac29482ef0aea05e43b4836106a61a7c06b81430f42260c14a40f380d61dcc3bc83530bae0d9c0b78b5f02121ddc6be852901d614fc3ba8d7f05de15d40bc82d5054a35b434f80d702861e8c3be848f100e12e2075c7730ef20d4c2eb806b06ce05bc5af815d01d635b40798a4d01ae1eea079c7790ee603ac6b683530bae01ac1b3816f16be05742f28361024e034c3dd40eb8ee61de41a985d706ce05bc5af81291a2e0b542f28361054a293409387730ef20d4c2eb806b06ce05bc5af81291a2e0b541528a4d02b2313407980eb00a20f940c58dea81d703ac3b9877912320032152c7730ef20d4c2eb806b06ce05bc5af89190bca04240838d75047e124428686e10be903ae3b9877906a6175c035836702de2d7c0948d1702ba1dd46bf82ef0aea1ddc6be87690bca0d6c169855301a2034c3dd8d6d01d603946528a4d0d420a9429481090e6235d4421850d13071dec36188350de51eee3ba87730ef235fc177857502f21ddc6be87690d3e14843988843108e212c3bd877d0f021e5440d88070f4e173c25d93bb07f202441f08d5b08ca11844c18d31007600e45d68a4d0552048216ac35b06a618b431482d480d701ac3bd88430eea1dcc3bc8d7f05de15d43b487328d93014c0064173809e003207ac7751afe0bbc2ba87690e6901ae3b9877902f21ddc6be879500d6293429482ab023d01ae3b9877900d6329441a87771afa1dd42f2836706c20d4c0938c4d01ea38fc6b6852102e60a7c11f83e3852a1a3c35c417386ce0d842f28127189a38fc1a987730eee1de46be87690de61b0c14a823f0d921a4c972406b8ee61ddc3bc8d7d0f2a01ac52685e506ce0d8409387750ee61de46bf87771afa1a8412f8065123238fc00886c10316135407283e3001901ae15281790a52035408e40658eea1dcc3bc8d7f0eee35f402a8173149a05ec29482ab00ca32943dd938b0bbe0d9c1ad81530f761dd43b987791afe1ddc6be8065194a1a84007891900d600349c98e3e8f771dd43b987791afe1ddc6be8065194a1a849d38b5f02e62934155852900aa1da41b08353020e08fc14a86c30de620d43bd87a10fa61eec57747d382f615d406a93ba8f771dcc3bb87791afa05cc52682ab0a521da43ba8d7f00ca329435093a716be041c11f836106a60a5436186f3106a1dec42182e9001e24642ef836706b6054c035800d01d24e446b6406b8eea1de403540658ef21ddc70e861300c91dfe10381988ccf20bc3dd406580ca38740078173007e1dfc061932f2792387400787730ef224640cc81f700e24c1457780910fa61abc3ba87730ef235fc1778575274e2d7c3bb8d7d02e62934294805512321da42ef85d706ca0d4c0d185f5045a189431186670aaa4ee49a78d7880cb38749e587730ef2003c3bb8d7d02e62934155852900aa1dd46bf89190bd217942ef836506c20d6c1a983d3007e030c0d281a30efe1a749e3827b033207dc0328071045a0034577857505de350c06b8d6d0d5e13642fa84930cce4dd26a1c17b1a854f1e3b987770ef235f40b98a4d0a5205ec3b4836106a6034c9e3477f8ee61de470e8bad0eee35f40b98a4d055614a40bd836106b609fc13e80d3030e04843cc82070efe30443dd823703554f2e0078173008938761b08e1d06b606d413e4e1da796034c0d4825f0ee61de49d38b5f0eee35f40b98a4d0a5205ec3b4836106a61a7413c8e1d020e08fc9e3c2950d864f1a70ec18f1c394cbe3b98779274e2d7c0b98a4d0eee1dd41b08353265e4f2435c868f052a08fc08386c8a7970d841ad81b504f54d663bb877326b11b263b987770ef235f42f285d71c86143436453c98eee1dd426186930d711f8e1a4811f0fc61e5e41c8796a7172bbc2ba80d5277630c408e53858fc60d229b8c17b024203046c2c7971072) (ReplayFast.packedGroup 6 0xad499041b3803a06ca6acd3a71ab1054e0c08152870b0dac1c240cd830a03320a8c18102a1053e0c0814e82ab06040aa43eb86de0faa0b7c17f02dd1a363bc868c87070dac1c1438986d60e22251c371094512861b884a0893f0dc424f4de18ee24b321c0c36b07010e761b6839c87370db41cd44a586e21292253c371094d0f9e1b783e687df0dbc1f741278306049a1f4c36f07d10fb61b783ec9bbb187c976470f8eee1c3a3b3c7730ecd1c363bb870c8e171ddc38547098eee1c22383c7770e0d05b60bf816c82e305fc0b847658ee61d923b1c7730ec51d2e3ba874a9b7b012c7a6410386d6040a6b9c18325c9355617f934a9aa3014c98c4d29847e3a923dcc8390f711fa61a485cf26a61fa23efc7df0691333e1a487eb0fd1116e02480c301010e7e1b6844d073d115622d85d508a92db672380231be51f2e42887ca8e4f087c1b3c1c1034508fe76887770eea1dcc1b3872716da18ac34c8ec70e4a0b0411f8b6b97361b9a11fcd4506ce1c9c5b687730c561dd434c87230aa63b1c2f485d708a2179478c93b31bb2144411f4919858207940f047278c421ddc3b985e50bae2db46678b6d06ce24646ec85d70bd2351422c8f031d8e179478c8509047e0dbc02983ef0a7e38bc247423f8eea1dcc77e8b6b047e0a1c12e82c118561c9a5b6c3671e3d246631083671a3a0a1c7638e3918210d9e3108d2916da1dcc34b8d450eea0d9c2f485d706a63544391855302de11446aa804f123135466a88d55804e00946de4d5186b60d4c1698c11809e3042694cb6d0eee1dcc2f285d7278e333e34a92d096db1dd43b98b6d0c5a34a46a88699199d35465b6862d00a60d6c1a982d303c6087c7324d299a8a2db4029862d06de35441f7853f276634a46aa842d1bc22e646f74d559aa24ecc2eb85e50a123cec6aa4d519a8a175c2f48de696db35143ba87730bd217942eb84511ae62db49d98ddd1cca18ac34c87230a7e35442888f3b86c20d4c14a823e9ccb00946f94d5187be3cb2619c01507a52db66a28d73276637745b68f3b1e5a39945cbc54307bd2db62f48d450bae11446b993b31bba2db43b9862b0eea177c2ab872705821794284823f050e2e5c275825d1d992e5e3bc877525f230ca5b6c5e50bae14243bc87771eb63d245b6823f1aa230cc6a785fb033e2e5a615c53f07bd08fe11f87770ee630aa68fc7770ee601946ae85f91a3d4b861ad835305a53d3631081ff03c137765b584251bb9379e9d984589ae735149d98d289aab00946f74d29804a379a68ec21f034d31363ba8773189933467528eb1074a3a7a11fc7770ee63344970823e99a31b143658cd09a371bbc3674b838ef22e0c68e85ff0bf6346a68ec7790eee355c2fe8d1c999f154c3914b698ef21ddc5b48c370bf630d2615cccf1aa92e9e5d38f4c96cb1ddc5b24b838ef21ddc5c14b6d9e3e35cc7ad4b6ba7964eec7864b6596d630ac5b685f916c92e963bb8ba51a514f2e215842d1df935ce2758f40974f3c342758f34974b1ddc5d28d73174d4eee2138f269a532e9469485fb170d4e4e29f848e9c771de43b993929c730b0412e4b6b8ef21ddc5b54e2f9c7238bc78c4e399c7238ea619c7790ee64eec6194e4383ce0732667cccf0d8e3542717cf0309de38ba71cc4eb09e238e25d2c779174938ee79d84ed1c85349e78480271c752e965d28d731a4d30ae2fd85fd18552dae6258b6b0bfe30a29e3c0271c8d2e6e143825c973313ac2474b8397322e6c2fc8b82984f1de43bb8c37186a17e461353bb9aaa19446a74ba78bf22e9a9dcc2c1039d4eb69c08644a7530fc41ed53a78caa194c0325393984e347c3288d1a824305e406b82a702414e4611c805726e11ab635685f4a71f0934066538d8b4a1d9a9c5c5ab0a114d76239935ca6c7003c0088150a65f11ec2bc85ec8cff1dc433f530789060332982c77505721acc38541578302055a978c2ef0e654b3e34a931c8207005496740fd8206000c07e52e58562329296dc52d0b5211d42f64e698c3619ca730c37508ce100271fc17708be024c70ec5cf275a05a26d8c12f04ae46026bfc17905c204b40a14d7d8a3a042408e4d7982fa01642b981469aeb05e41758057028d35b63b6856d0d4a1cd26adc26304d2428269ac69306e2033c26384a49a630aac2948d178b9e4ea408e4ca58a62049a626c6950e4930861e686109823087c0f14bad8416107c3254b5f8c424bc25aec69725b52cfe206804d00fd2bbe0cf8cec95db035c2b78d428f1f208c3c74a4d848211c405e43fd8aca0ff2078c4a906f9038e07180f10019260e0bc82ef0fc1246610f80b0908717bc35d47e18aea1f823ddc179271d1ed60da81988f4f0db400a83b907091e0e41187a68f031a3c2fa40f381e62bb4562812f14dd03ce0798b3f025634523bec7790eea190a3bdc6210e3d1cc6349871f86da17d2379c7750ee60242152c7830f69062e3bc87750c8903de3bc87750c42191207ad3070d0103ce096812916b901ae0da81a280cb1de43b985df06ce0d6c032806b02aa2bba075c3b90081024630e872680d703ac03587750ee61de46bf82ef0aea019448c87771afa1da42f485e50bbe175c0c58d6d01e6293429482ab0e3e1a7407a809126c2107c261873510861dec41a86f30d8614346ba84ef09e20e7478140f580ca1dcc3bc81790eea))) (q (q (ReplayFast.packedGroup 6 0x357441885251a3f1fcc1d84b658bd24e8c2eb947108a2356470684250742376411f8b651a3e19446448bf78ef20d941ad8ebf041e37cc96c81b51b6e082c74981e717ed32263bb87791aae0dac11f87750bca175c30e86430c8a4d3c2fa841b0d321a5499485091912353c35086c51ea938361d08dd906d617a49d185d728e211443bc87771e1238346138d1f0ca2355c78f861d269e17d478a86950dde3c62706cd29274e378e78f8c518ef21dd430e93ac98974e9c3bc87770ee6312c3278c509bb317942f483d32746175ca3884511c1a30a442887790eea38ec30e947925b24eb42f285e907a64e8c2eb947108a2383461488510bbe083c6ec8dd3074a378aa3cc5e928e21de43ba8f438bbe3c3620f86429c773c7c77c83a51e9137662f285e907a64e8c2eb947108a238347848b651852214411f820f1bb206d496c8bac9c1b51c49d18eeb1e4e3c347a183a51c1a3a2471d8378a76f18743914e3b8ef21dd41f883f70c96081c6d64e0da7463bac78683a528e238347a593b710871de43bb8775031a063c0f2825f10861912706c7790eea177c2eb837906f60fc425484b3095a190c7068f350bde1874067855b09492eb63bc87750bd2177c1b2835b175930b630f804d08260faa5b2cb65274e2e0a614c7790ee638ec9d38c290c9e30b2a3bc23f03963a7c4288378a8eb187c11f87790eee1dd41b2835b0c8a190c30984130386082aa39c1e7031951c61ad823f0ef21dd430f864506ca190c209946f80d6082aa36c3f10c854e8e3bc8773274551ae30f8642a5fb1de43ba864b06ca0d4c30f92fd07d6074c11654698c3e0faaa33c0c302de02aaa32c6690ecd518e159870ca8c3000406682510089517e0a8815505f603faa2ec58305ea0552010c0210709516e0df81a4a8b30ca40b854578a6614ac1cc4dd39ba2374c2f653c5841a4f12a18c20d038e50c2a2ac1b7287206940cd82ad06460a52a29c3a10739514641b935aa89f13bc245544d850e0692a25c1b70349512617882cea88f0be412183689cbb0e6c296850c9cb7397472d8368a88b1bbc302544384be0962a20c537024d50fe0f281cca28b009c8a2543d884e0f6aa1dc477073550e60db81a2a6774cec3a9532d8a864cb2a1bc4ef271950d624583a12867138c1ce54319736069aa17d1e9285b009c87d53f9879a4fe2a15c4a9094950a60129000810b43d40119000810702140008082a84f0c8c11652cd8e521c9419392cca84b003c022542385124e3aa10c2b30e154f2e3d383b907e24f2a366c2870d99507e1dc839c81e314fc07884a4a83b0a2412e541b85124bbaa0cc3a12795505ea0784a4a82b120429983d2a827033c25254118986128ca07c0030711503634c84a6a817188c9b25409804e43d2a03c623269d50160dd81a2a8070a249af5401895212329ffc3b307354ff600f8382a7f7083c0e553f9802a0e1a1cac42507294fde3d98348a7eb14bc38553f3a67e1d4a9f8c0c300854fbe14393ed8352069281bd27b004a40da9f5c1b503294fa637786a6a7cf12a424553e5855e0a529f1c54307b94f861328258a7bf14f407f427584ea06729eec7110be94f6e2c4830302ad4f663ad866aa7af20d49eac8370e6906c60d881a2a7a7097c12d53d1804e43fa9e7c25f0d794f3627584ef21ed4f2e990839aa78f4404011900aa78b0a1c0d353bb83520632996d31f07be138c99653038a864c0c1cd53b78352068a9d9c53f0e514e4611481a2a71f098412c538d8962122a9bdc28726f3069c9b9c20d03954dbe14381cf041a069a9b1c6910e721ca29b0c4af09154d7e1318258a6bb06340e581a926a708340d1534f86d64d929a6c2c704b6073412f81e503394d2e256848a9c7f0c5471f533f90422162999c3a107354cb62109374a64310841ed531f8a86123a98cc67d261b20b440d53078af21562978c313267d4bb60bc9372a5cb05e49a64e8d861e4dba730c46f272134c60bd8d308fc305e43f04b2b8eda2caa6bec569269d2bb62918aec85ab15bc16a4cd182f24c32428c23f19a104862918120908b05ec6be48398ad63982417c76d25e120963b78e8c90471dc49e2481f8eee4de240ec2b5263d1fae3bb932c8def1dbc37b46f58ede1bd20a2c1790289050e0bc8142828305e40a0414782f2051a3a8c76b0ea11d4e3b587528e9f1dac3a740b982fa02e205dc17d01751cbe3b6872e818305f406040bd82fa02f233dc7710cf51a063b88680823b05ec08e411b82f6046a08fc17b023d1cd63b687348e5b1db439647338eda1cca33ec7710cf91f763f587dc8f9f1fac3e747c98fd61f223d4c7eb0f51205641188148fe7208c3f947b390461eca400c82f10011fe641787f88f9b20bc3e647c5905e1f12014c8390051203641c880c900f20e440347ef90721fba3ecc8390fb1204e42288128fef21143fb481190a220422e7c8250b9d206e40f85ce903320742e747e79036173a3f2c8190b9d0d263f383488f0b1f941a440298f0a00a296ec36b25b905960bb816482cf05dc0b340bf82fa02fa0b4c17702d14b5e0c09362a5a3168c9ae52cd8ee64e327a6c77726653cee0c2938e9e0706149834b3f80362cfa652c183194935b61748d6c949b05f45264d7f8ad235fa77ec77125ad3b1e009897c9d4b0dc49db4e6586d64d7a717c18126f537be23d93609bcf) (ReplayFast.packedGroup 6 0xd841ad83531d7e3b5c7ab81cb04b2079412f8263032e3a42300c5f7092e01943bb87750bd217942eb868f26b21ae425486010c3618740cf8f33273e3d045ae93c907a611449c38b828c031a3c24b8065041a177c2eb8db70c021b342aa93b918991b363bb87750d1e1ae425487730e464e7c7a046018eee1dd434786b909524e7c75740f78c0203dc366877c96d30ee410f845707351df60328487043e08fc24b85e90bca175c5b446cd9a8a03de6ac80f71aae3aec30e87790eea1dcc32183f11d320f7429f8091058250747114677895a0dea07bc0f7194610846ac83771a8a3afa1bbc065041a1de43ba867707b503de3008f5b01ee3d5c3778605035206941438e4709de346a07bc4971ab217a42ef83771d7e08fc5af80f726fe3a4c0f281ff07e2107c1ed81910842097c627839a86ef18046ac8065090e175c10687790eea17940e581e50c960ddc1f88ef90a1a0f6c625839d270d18063bb87750efa3d043008f5727921a4c77c8bf90d7118063be8f5b1ab2019410687790eea1bbc6458ebf0396181430081e50352192c1f883db0842328c7a881a50c9e1b32651c7790ee64efa645c77d16be3a4c7ad86ef0d3a0d841ad8ed704fa098c3bb877919461dcc653849700ca17a42eb8d45043e3d4422b864f19151df63be8d571aba3aba6e9c53f07b91df66ac86990ef9372e6e580231c451df63b987750c3a1c8c29f92e30ef936de1b885f49ab3125c6ac8edf1e6618743bc877528da0de26aec61d092e177c2eb85570de5356624b8f330c3a3cb41b593651e563b246ac8eab16be39fc71a935e9ab3125c7998d578eea18743bc864503ca353e9b980649913513412c4c518c3617d2627c7770eea4e541bf86c098971de43ba864b06fe4eba620c7790eea382a5b6c4970ef21dd42f48f4280431de43ba836506b6192c01083850036082a1bbc7790eea192c9d783f109520dda421c1e526e5125e6ee849728ea187c032820d0ef21dd4321864507e20794a3b44979bba187c032820d0ef21dd424b884316be19149c08e9e9087125c4218ddd1cea187c3bc87750c8a079497d8ec2892f019430f8c4106de17942eb836506a6125c5b68b5f0bea08b42209375036a0694370850c96db210c24b87790eea187c32281e50c860fc41be84ad1d064bec76644978ef21dd430f86450c86104c1b7836506b6312c10585f5092e110434c8b6c892f4dd424b8d509897019430f8c4106de0d941a98b5f0bea08b4028844126ea125c1f74c418ef21dcc21f866a98774e043254c39835207940c64c3798460e6a614c55907dd210e30f836f00ca210c0c581e526ca30a461ad3731d7d30a61b7861f0eea1de4321936518521a4c11f8c351aa2175c9834c3588822db2614c61f06de17d2421cf570c3e1de43b98c291d72210c7a5866b088e10fc6f580251e2930a630f823f0de61df41f0839b074230a2379c0650ef21dd497c86f29853019410f8ddd1de24bf45b2c3f106f1210e3268ddd1de201941b28353038a08b442194751e2a3d1c1d28065041a1de43ba867706f1210e028861f08820fbc9ba853f0aa6138c2478f3880cb210c30f8b650e3e0192421cb6500ca0db44218bf78c4217d2421c7730eea210c30e8b650e4a0d6c13981a690872fdc0358ef91d263ccc75f8c29034606a43bc877526ba07940c788430c963d5c1f883db06fa1a8c6254c2996ca4e8c3ba87731e4e3acc7a8861d0e4a1c8c160853f287e1de43ba92e30c9530761fb83da8cef072c0f28676982f20dc3f34bf989520dea5fbc06506da2d942fa861d27963cca5b2c06516ca069c1dc8c1696cb2d9460e93a717f21de43ba85ef0c860fc45fb83db1dbd2fde03281a3035230745fc8b650ef21dd42f7864503ca17a42f285df0bae2fdc6e9820f1d3e07e40c68e74983b01940d38c17183a0ee40324c1d834e0a1c0d18bf90ef21dd42f786450eee17942ef8c291de230dc77a8c351df2313c34c84d71bce31043528c1c986f1a5477c4c3598523bc43778ee91a323b0c9af8e7498531a4477c4c2787c215525fcc7750ef217bc32183f100ca069c5fc839d18470e841bc4c17873a2fe6370938897ef014422080ad174f00ec1cd4b698a1a4e6a5b2d3a327621a547a84969a752192a032ced1047e1de43ba836506b62d94032946f0c890196a38806512d12d96a388dd900ca1de43ba841b0c8625a630e8f328ed33a2433cc1e726b919de1f8864a80cb4e8c0328dd91ea208fc759836b0ef21dd43b9861d0c8a17d40f286990d2a3cd45d3848f039a14fc160809080cb01949d3842527464e1c6288d2880cb376411f87790eea0d941ad80650c3a190c322841b28dd019611f8ebf00ca068c2f493a30bae51c4228823f041e1dcc1b2835b17ee37cc32892d9036a36dc1058e9303ce2fe2032cdd90bd24e8c2eb947108a20194614823f0ef21ddc3ba87730ed230ec61a8c39186e2d945b486770cf200ec01e896913c205f41558c171e3e309c61182e3061e0d243c78025017d309e1ad835305a1305e2f493a30bae51c4228823f0ef21dd430e8c510c8619149a78eb908364ca460b4b65847e2d92032d4710bd24e8c2eb8451047e0e84706842500ca309c5b2ceb118a23d22032ce0d084a37641b985e92746175ca3884511ab22d940d18d4f00ca32247a44d4f8eee1dcc23686511046)) (q (ReplayFast.packedGroup 6 0x4e562ae855b0b4614049ba42058ba2177422b4201840a080416b5389809208940548325034d4e1e028844107d54e067a1943b0d191ede41b87b6a6ff09247498f4307354d9e7a1868d090a010a9acc625088e0faa9abc52f0e0d4cce276848aa65f06d400994392643066c11f81a506460ab401052fd865a16cc0b84bad9e5a0ab45d652f9856206927a5d2f9042e07447a552fb83c2078c0fa81ef043a0b5a97cc1b7000206640e99438a5c30acc0d24f4b836e077c0f0944b032e08741568f4aa5b7091c04f80cc892f18b4191831b092d3d6e1958f229eaf0c9c3b14f558c5a3ccc6a88f5187364dd4784c5a11e113d2e17882d69e8f07840ef8199033a3d1c178831d048a0b5a7a4c58702ad3d1e0ce82b503313d0e240868c9e6b004c0da8f349e8308a40d34f398afe0b6279ac19905f2066a799c05307d53cb600993ea9e571b9c375852f0e1d3c9e2d787649e4716bca324f1f837a068278cc3a506f53b467688c109e2b078c17981de9e1b08840ef4f098a5a313a77cc42b07bd3bd63a286449de3518c36a85f49dd707f4774c2cb03c13b3e0d18ecf03c53b7e20483b505b13b5e029862d092e3b460d18ecf83be0c6c1578eba9d9b078c75d81de9d930c942d681709d870c942d881709d7f16c42d986728baf18b42eb4ebb84960bcc16b4eb989660dea759ce1b1d6306140c18013036a00fa757c18502fe3aae10f80a89d3f007c07d4e998bce06142f08183007e005400884d89d2f3a4c23b868d08a2115412a85b101513a4e23b866104921a32748c6490c8a3a2623e868c9d0f08840d34e83819e004426293a1070e128c25283cb0b42313a73fc5ad02d939d62958e6d8b520b62723c7570dc938ee2a983ec9c6b0c7c711c5a702dd383617f81529c17014431483ec9be7508436a931c9bd71b6ca104de78a5e1c323f5c2bd0fd5378e06a851d023937762ba8dd9906e1cca11dc23b0cf936de2d58db6815f02bc6e5c5ad1b830c940b74db7864e1b8c3b14dad881651a26aec53d024d356631985f49aaf004400781569a9f30c408e4d458a7a1c3a694c5530d320fb400384a49a4f1a0c68c832b0cd53466341866e994f15e42bf84a499471a0c3234c8b837e0a440d240218042511a627c021265d313601092da903b00849ab45ed804220721b4c02126cd0b6601085ec85af00841b4428385ae0d2c16c428185060d541404c4b8d1a0924620c1f303bd30ee01081df0346069c0f982af06d11de63bc8b5a986b32544fb80d7154130866b48c9f01b22922561c12b15852fe631685f4975b06d40d24ba5896212325c1c59f06324daa5b6c59f06321fa25b5c69926452d7e34a932296bb4ce43a94b0995a62d1c0948cfa95ff294c584812d15fd2bae061804090a329343c687a48c0b18149f786ce8f6b0aac29486f50cfe1df6416883a8ef3344c0948aea8eef012c040445b801e116a3bac54309191da69a888188d9b014405845e989de123a2f2c20f039d177e59a8b21021a26ba2ebc05303c1125e02981e286ef13ac24541f783ee00640cc436585121b3a1b0c6c30ea10d6e02c8dc086a7007c1c2423f80261ed207bc17905d601746e0406582ca0a942e740218ef21dd42f485df092e008431086430c8a07fc366841e8043125c01087790eea3ccc30e864503ca125c0108d4f1d55008611f835b06a6008422683611b95008603280f707420d6c01083f1047e4c841a94361847e0d4c210837686b708fc1a9937f014b0fc499040658bd208fc1a984970bae115c032821f00ca08fc1a985e9092e175c22b80a506da0d6c0068361001e2eb21b0c3650c3a08fc1a9842106c10d966208b6c86c30ddc75f435b800608fc03280f707420d4c2f484970bae115c04f80a5084217941b08043008206d40938bad01c24ea403f4353a66603da11fc065041a08fc6f18d28847f08fc1a98ca31da203dc1d084970eee4ef41c68425074a3acc775836b0042106c00a8dad06b618e43da876886b70d9411f80f707421de43ba85e50bae0d6c32285f5041606d40d28ba50dc214423bbc377047e3b4407b83a110a24ea40104353892e17a42eb93c081ef03dc1a987790eee30820c5c269031d03de07b818b0c3a3d220c5c0f70efa3ac4032820d2702062a3bec0f706a61df4310934f1e911df607b8f4701ee349c07b87790eea1df43108b5f0c8a3a1c0f2819104c63b3a3bec77d084203dc5ae4b6983ce4e0a3bec3530de70ee41cd435381ee01941b283530de61df47588b690842328c1168b8300922daa5c1c49700ca08343bc87750bd2177c20f8c3a96d7175c1a9946696d303dc3be86f316bb3ac424b83771e451df63be83f10eee1de430980650de6067c3ba83791d3e4de40f286450c3a3be23bec7770ef2184c3798d1903521dd432581e51a9e063473646f3892e1de43ba85e90bbe188432286430c0307fc20f40f7892e1de43ba85e90bbe180431080f71b7a1bcc786477387ee0de2379c6010d9b08fc24b80650bd2175c6a28b6881ef1804310849701ee1b3437992e08d9b08fc5ae85df0bae155a300c0f70c021b343b98c4d0ef21dd432281e5186a01923b9c7770ee60d6c1a982c105a21a545b546cd86b60d4c36682d106ca0d841ad83531aae3a5a366c60101ee313476b460181ee180403287770ee617bc30e86e7050e067c032820d06ca) (q (ReplayFast.packedGroup 6 0xfcca0994a129061a740bf81810306223c6b180f31c9e1ac435980fd15762d5c5484e4f82fe060452d83190b26061449f85e706be060c56185670e5a21044249339105a1d44361870d0bee3bf47278abea827520c34e83f30bce0d7c0c2817f0302060c096812f1272221c6b180f30b220c3ca098a6d05c61cbc4208849267220b43a886c30e1a17dc77e8e4f14d1504e0bf81830302261435886b301fa298c52b8b5781b23852573c17f03022b9c0948b56a71b35f472d4e63854e030409e8cce9cb7179c1af870d030a060c727c60b1b0718240234d7d8bd60d8c34786f918a21a326b1c5d906a21d943b18d118c361e02378c3f30de234423bcc3f302fe06043bc4cdf861e1d42590c5e706be0d642f080d301ae035413f84db18cd2ba60948a9c8de305fc0c08ae88a130fcc0bf818119662c840958aa487e71bc46cb8e670c3a0fcc34a8729259e06140c08009000a14221f9ce670c3a0fcc1b88aad8d3217d2284c07d0c8201fa1f9c35f0bce399ca41870b1cc6397c1ac836306a2396c2848e1709de2ab41f98e5129d6122a1f9c17f0302399c30e86f11b2e532c72b94831cbe360c2f385e103060dcca0984d71a6e28ec6b18b4b1a06358456d83f30a520b846be4aad86a20d641af83631cb6385c73184ef1cce520c3788d971cbe106c7289413091525d602683ec8a13179c2ec850906a20d641af83631cb6399ca418e5f0de2365c4ba8e5128264e724bac41b0f4d1bc673385e70bb217ac2f0805512ea536c20f836b29be1a6434a850d1c2e060473394831cbe01544ba94db0bd6178420f836b29be393c1a8835906be0d8c34c8e5b0d2a398c2f3870b29da060c1448295271a337c6588aad140a337415586f105c215a43d054db92ea395c73394831cbe0d7c1ac836306a253a4a6e86990d2a396c73194db29d6122ca76c4ef1c2d18163778604a9d712a425893a11bed536e733948312ea395ca6d8e5ea9d3397c2f385e106d60dc472884d707ee504c47b54dda63a399aa6dce5107ee536a4bace670c3a0dbca6e89750be9539e13194e583ce0642a71c3d3008125d62f385d906be06140c0835906c60d4434c86951c9e396c73194e11c2e143414484ef198e2ab402c8974a9c30d441af8294a9bf187439494d90e555376733840b1ca20fc4a418e5f29b7504c1be54d98c3a4f72a6bc72901221a54791541386be0d641b18351095212b42598e5b1bee1a64a0954d5804e394aa69c107053a0a3aa68c2410cf9533e31785f4a63309042389318a99b187ca65c04d08260fb2a64c5670a8d531e0e18198a7df0a9c9f754c58442068aa61c6f90c2553061518aeca6ef0aac2949376a97f034c0a154ad8f3a1e44a5653d7a7ae1bda5accb5908e209043f48349027604fc3c7879b149a056408e4b5984822d62a5ec2410a520aac17794bd16b3058c0b0815d06921e3c3cd8b58a97b0bbc2ba8471048214a415587e90b9e057c0ad8791149a04dc69854bb91d205fc59b818106320c4407994b3196552be3cd878f0a4e52baa5cc5e702fe0a9c1518af9163e1ad43f554b18bce0d7c0bf885b109a1d44361870b0d3a1ac4a5854b78bce17641af83510dae5256a4a870aa96b05fc459818106120c3c5938f59a96603ca3a6c17f030204a445994b301e606144af847105c2179c1af8175260a1c34a10949f16b602442fb869d1eb21cd4424884b105a20843a693a6a967179c2ec83510db25254a1054b18e6a2d6aa57c46f295b4da409b80c0a7df08f49f79368a9571ad456e47d78fae0a32a54c81909ef203427b54a7830a05fc4ab8241167152960bf8181167604ac5604ac382fe060456154a3830a05fc4ab847108ca2ce432e8b30a94305fc0c08183132204ac4d74b59949a04dc08e4ae995d204a45ac549f825215d45ad53f782fe06040c189bb025226723b4c76f055614a43b486f4967b041c14e93f702d12b0e5618b3c81cb0394093549da7360b629b1c57926c54246a4d9091095e478aa4dc4ad09624222a4cc17902fa05dc49c803914b9525e2d0850a80bf05e40be805e9da7087c0d14e8f9da6098c74754958ec6502c3b354938b5a05baa12c5190b2a173a7a4d42501993cce3168f3280f701ec7a4549185721ad438744cf8992133c16c548f88160fb2a46c6270446078aa45c39d08ea4dd2a44c2f904f551b630d843f00a63ccca36866ea90f1a5430e872aa90b0fb423983eea907187434887370e51384e1b88e1281bf037c096825aa90316cc3b1547f84c224660c8891904b539d62398699194e1a64a068e75094951f62829374a8f736b42d183eca8f3048c01f54778d224c8aa3ac00300fd51c6160825aa8df1d5c335546d8c7e077aa34c4af091930ce2f381850bd6060c01f8c33008d519e0c2817f28cb1104055544d84c2096aa23c6f90d7550fe0a181650f561e7a9f7c79727094fae19783311a9e051a9e5c59f0632059a9e4c185030606a402353c181ae0dea9dec1bd25f2011a96dc47925b50ad615a82ad03494ee62f782f905fa19229d8c019040e06729d7c3c307354eb601f804509063cea9d4c2ad033509460048251048a02b29d3c24108e219fa6c2c36d06de197423b84508a270aac294811f1b0a02fa287c5130ba6143a9d1c36b06da17ac2f383d2a73f0db41b7847508a50fd61f983f510314e6e299852b0739) (ReplayFast.packedGroup 6 0x4a44af85d903020d4411c823304822bfc5888ae70c6618f409f865f0eca1d9c0b1c6950e5104fe0c2817f07e604e4094895f04822b9c0c0823915fe18fc5a380590c7a02446da8dbd1d7a0b1c76a413b82fe0fcc09c812911660b849fb8175030204ec2db85bf0a3a148c294852716a62d343788b43296e52e40798ccf296104ee0bf83f3027204a445993f7030204ec14e82ab05462c9c3788b1f296603cc09e8779293e20bc4258841267204fc2cb8b530db6396c3a68ae6827f06140bf83f3027204a44af8175104211c43a88ae70d86396a09ec5e706b2178498286b3290e1d2a09dc18502fe0fcc09c812912be0b849fb81750f0a333c9ad83490ff220b4426930b0f3652bc09e813f02c61fa409d936882c70fcc09c812902fe2d0c17085b503da19f45738163030a05fc1f981390252257c9fb81810c7a18ec57f8b4700ae35d49e0840083db021c0bf83f3027204a445985d9030217ac1a8864d085e2d2422b84590c3e0e5c5a9859701e61d943b3869529b21ca209fc17502720b849ad813d199e21343c2878d030a05fc1f9812912be060409f80bd0b6a015c02c8aff161219040b1c7330ef104f60c2817f07e604e4094895f05c20604235847116122b9c31d8ddd0ef104e61f9818502fe05d40c085eb06c6060c4748b37142a25e409c816303da1f4c378876f0a5204f4a418d6301e60c645ac8d0f0fc217dc346864d165634047498c25046602343c287cd04292cae0ba83f302fe2cdc0c28979030628543e986f10ede14a40f68139030204f447494831ac603cc18c8b591a1e167c0b18465011e04fc11c8bdb0c7a1de42ba882110961cd209fc7850fd21e3409f80bc827b060c50a87d30de214a43b781ed027206144bc817f166e0fcc0ba813d1a1e09042388b5902be056c289413d82fe2cdc47483f30bb206041a8813d06320c540798c250cbe19863b292cf0ecd04f60c18a150fa61bc4294876f03da058c09c818512f205d40c085eb06c61f842fb868d027a333c330884d17b6015c6d780830c761de441fc5750e6904f60c18a150fa61bc4294876f02c604e40c2897902fe2cdc1f98175030208e41198bdb184a04f431f865f0ef233ec07985750e6a11ac2cf8c168fc31dbc59586f71a2620fc31e8ccf04722f6a3e9c1ed02c604e40c2897903060fcc2f3835f02ea52ec3e98d870e1e17dc07a8d0f103e360a3e9c3f3297607b40b18139030a25e40c18a1502fe2cdc47481750302520c6b180f30ed61f4c687824116b2333c2df8523109a341439a86b11a251f4e474938c83db058c09c818512f2060c50a817f166e23a41f9817503020d0c14e82ab054614243788c6b296603cc2cf81ed0d661ad43bc8d050aea148c06b87350fc2212c02b805910422f6c58484710c7e343a0f6c183142a0aac378829d0a120a9c5c0833f11d2179c1af83590bc2207c6f98d0f0e96398c3bc41638306285447485e706b2178434e81631a261d2c0f6829d055614246f986f083db0d642f0869d02c6344c3a5861d0306285447485e703da034c06b8d05155a136a0f6c18512f21f4c5ed82390272060c50a83f302ea07b42e385bf0a5235d4378878329760d220f6c18512f21f4c5ed80570472060c50a81ed0b824dc20f6c18512f2060c50a87d317b6015c09c8d4282c706144bc87d317b6015c11c8183142a05fc59b83f30aea4d0437885290556058c0698cd102b64faa0b1d3410de21a7c68286a118d6060c50a82ab02c606144bc87d317b6015c11c869d02720fcc2f3835f06b2178414284e1030e0dfc0f68cf3295e1f1a9a0c69d030a25e43e98bdb0472398c687876d0272060c50a83f30bce0d7c0ba870f2976207c3048b8119e60a9ca57834882c71a740c289790fa62f6c11c8e631a1e179c1af8cfb02c61bc4387881f0c124f245c04163830a25e423587d317b6015c11c869d0272060c50a817f166e0fcc2f3835f06b21784350869f0a520aac6358d0502c6034c14284e1030e0dcc9a041638aea1db4668816325d91f4e34e8139030a25e40c18a1502fe2cdc1f985e706be0d6409e87790eda15d4330833f047a09045c08d0f103e18fc3788cfb0d4214a4235805918d6064c14280d3028e4bb43d1815d0f2e0472330c13d0ef215d40c2897902fe2cdc2ec85eb1cc6343c31f8cfb08d601643e9878d0ff202f41ff8087011a023c1ea8c251a02198422b47d3830a25e409e87791cc6343c31f8cfb00b204e40c18a1506be0d643d28d790fa6034c13f8c6a9cc715d43b68139030a25e40c18a1502fe2cdc47483f30bce0d7c0ba8181297a11c4378870f297617dc77e8831106620b43c78ccf1cc60a745c085090fd652cc67980f30a4e167c40d413d827206144bc8183142a18f43208d0f19f601642b9813d0f4a051c069949101aa31aaa48c35f06b209fa09ec18512f211c412085d90bd61e343fc882d149a0ffc33e808708560f5432684571a0104e61f9833906760bac09e82e702720bbc5ed8c6b1a2618f4687818512f211c40c18a150bce03049b8878f0a4614a44188d050de21a042fb9490a9bb201c25d54db8e6a11ac60b40f5848211c407a54cb830206144a48abd07e608e41208a830c7a2b9a986c471261a3bf23fbc46b00b21f9c3fb83fe9c9f05fc0c083f32906504c5ab812b2942060c35886b301fa2ccc06b8e1496af))))) (q (q (q (ReplayFast.packedGroup 6 0x4f40d341ed82fe060452d818512ae0aac294864d29a252b4419415f8bd60d8c32e868c824305fc2c68b350b7222a42ec83510bee04843408b390d061d9c3b286dd263904860bf818114b615a445483590bc220a441b811b905e2b0ca6c874a817b02e41f985e706be06140bf81750302060c05e812b0ad204b44ab89af11522cec090815f0fd61c3c40f8b2d0bee046c59c94a70a4e1dc477e8831295e208414e85911eb214220afc12101720fcc05e812b02fe04b459d88a90ad206042f583630d3a520c6b18e4f01e62b0c2c882ef0e6a210499c815f0666529c3a9860b0c9a1a320afc69d017a0fcc05c812d025605fc59d8e4f15860bbc2b48735109220b442093390302520c4548d6301e61644090818512ae179c1af815f06621d44361870d0bee182c08d86811671057e34e80bd07e602e4096812b02fe2cec7278ac305de15a439a884d0302520c4548d6301e61dac0908175199e057c189850882bf1dac0bf8175199e0c5c0cf8b0e824302e41f980bd025605fc0968b3b030626bc2b48af502be1a74a418e4f15860bbc39a88470f2e048459986b5162e035470a8d351d31057e1f980b9017a04b40c1817f025606144ab823d167622a42f3835f03021c2c387811b02be030402b805915fe2cbc31c85f50daa1b4c34a85df1c89057e0bf818512ae0d7c2f3870f023617dc0c189af047a0a9c2f0878b0f1e1e5c3f7883102421a045998b390c122cb429383b119aa4da208dc47108de2ce43048b2c817b02e41f985e706be06140c081ed16ae1c3c05e8361294224fc08d815f08e211bc55f86091569057e0c28181127e29c411e83ff017d046e0c28181127e29c411e82a702fe296c1af85e70e1e17dc0ba835902b2057c2008abf0ee23bf407a883110661e6c3df811b035e034c0c38267050a2a42200c1850306360a1ffc185030224fc538823d06be179c38785f703061e3c41886811b062afa1b0c35f0bce02e45ab870f0bee0fcc0c2817f0302060c0978a5106c2360c534436182fe060c0c083f3017204bc4c28185127208f41538efd10661efc0d640bd87e602e40f6835f0bce2d5c38785f7017a1fac1b0818502fe060449f8a5b157e09042388efd10621e3c04480be86c30d7c2f380b916ae1c3c2fb83f3030a05fc0c08183025e24e44c28a6914ba09042388efd0a4e20c43c787f3017e00941d741ed82fe0604a52812f14d502f605c85e706be060405e8ac116ae207a05ec0b907e6179c1af817f030204bc5359413103d02e61f985e706be06140c080b911362af44a480bd047a09045398ae703da1bc440f860b1afa1c320f6c0b9017a06040c28949047a29cc1198a8d067e05fc5338183133a14a40f6811f020e067c55741ed817202f4a658779030206144a4823915060fcc55e824115ce18fc5698571067637643ca416182b205840aed3ab023d04fe29482ab0fc504f62ec83510cd204e6a6c8764817b06040c280b9129205fc5338089027202f40c080b9157a05fc533830d030a25242f3835f02ea02fc3c7813d02ba1bc4385813f260a520c54e8d8905ba0d220aec181030a02e44a480bd02fe299c0c1899d06be0d442898107052a2aba09ec181030a02e44a480bd017e1e1c99c878f157a05fc533830d030626741f986c3027a1bc42898107021205745578ae30ea21b8c079413d8272060405c8abd02fe299c186889b02ea04fc0f6834905be0b745418a9d0c6e04ec09e41ed830202e444d83f302fe1dac6c494d901e504fe0c181810172267444d829d05462abc54e94b3027904e605e818101722af41f9817f14ce0c340c28949027216d409f80f303da02fc3c383ff26720d821ffc18101722af43bc82e30eda05fc533830d030626742f3835f02ea1e243c7883706921cbc155869d0e161bc20f6c13f012205fc0c083f30172299c0ac8e44827f06040bf80b914ce06144a4889b0bb20d440f68ad9027e023454686691e461d9434a94de827f02e40c08779027205fc2da8abd05c61db405e8a67061a060c4ce81851292226c0ba813e83db060405c8779027205fc2da8abd05c61db405e8a67061a060c4ce81851292226c0ba808f027f2cf455794b30de20aac3c2878d017d04e609c877882771b442fa4139830202e455e82e30eda02f40bf8a67061a060c4ce889b07e6179c1af81750e662104425884d2672333c14e82ab05462abc3788a9d296603cc2cf875110421b0c29194ab0e1502f60c080b9157a05fc533830d030626740c2894911360fcc2f381750b961704235847116122b9c31f86310c761de45438733109a333c153829d055629cc55786f10c163bc205cc3f3030a05fc09c93f70252257c09f81ed02760cc4a5a86f10a5202f43bc949f105e211c42487970f1a4da408f8137004602e205ec3f302724fdc094813f03da04eca5a86f10a5205fc0c0830f01e60c2c5888309164e0b140c2895f05c217640ba85eb08022b9c238863315fe19045a380590ae610bc418878f0ff6208405e83ff0852021c1ea8b490cd2115a217c18502fe257c23886810bf610ba319c47100ae07ac3e3878f018110be0cf8af8880305fc459818512be17640c083510c76197c31e8b4701061d943b3805916be367a0f6c18502fe0fcc09c812912be06043b8876d15ce2d6c31d863d168e020c02c8d80827f06140bf83f30272) (ReplayFast.packedGroup 6 0xfcc07a80f301720224097812d110e53641ac85e11ac61d2a05ec17f03020fcc07a80f3017a02e4044812d030604bc4c28529030a24e43b785d902ea0d4409c832f061629540ad811b14da1ccc425882108d611c42328a5f14d22984318865f29ae1d9208dc0bd0ede0fcc05c8089025a04bc0bf8183030226142948139065e03d4079830914b20c2c52a815b02be1f241628333030a24e40ba811b103620b409f8a5f02c22bfc31e813d14d1058602d81ea827f05fc0c0863b027e29a20adc17f0302221c1ac85e10ace15942b18a6d14be298c31a94d90d5a1d2a09fc181030a05fc49c813d827a067c528413982fe06041f980f501e602f405c8089025a060c09789850a52061449c88870ede17641a8813f1066056c57f82df0472057c2e085670aca29b452f863b14d219f4326813882bf21340bf81750302173c399811b14d9056e0c0818502fe24e40ba815b0b9e11ac2388a5f0c7e29a20adc17f0302057a09fc0bd07e602e4044812d02fe060c0c0812f130a0aac0c289390ede05d40ad8aff027e057e2b3856514da190452f413f87e606040bf80b9011204bc0ba80bd0ede04b40c2893903062614155815b15fe03d40798529110e17641a8813f14da18dc31e8a69263219349ee876482b70b7c11c8cce827f02f41f980b9011204b40bf8183030204bc4c282ab0a52061449c876f02ea0b8c3998ccf1096090411c882114d22bfc235863f14bd03d605e83f301720224096817f030606040978985055614a40c289390ede05d42c8830f01ea29b42b382e30e66212c4268821199e11ac238823914be29a431f8afe81eb022418780b90b2202f41f9812d02fe060c0c0812f130a0aac0c289390ede179c0ba85eb027e15942b18a5f14c618ec3208a6915fe090416f80f5199e17dc2fc885b14ba1d4c3a8837f0c9e1b141e98a61072e299209fc3f301720224096812f02360c3c2c880bd02fe060c0c089850a521dbc1af817506a21f9499c87510d861b1c14a8a58823706040c2817f127211ac2388a5f0c7629a2044c0b902fe06041f980892906046c09588a91ac603cc2c8818512ae15a434e80bd294214a43b78175027e0fc423580590fee20842a1884b1b6a3cfc39680830d262b0c31b85f4827f02e41f9811b025605fc0c08089290622a46b180f30b2206144ab8569017a528415585290ede2cbc09f863f0c622bfc17580571a86035458b8aed0bea1abc599413f82fe06144ab81751672529c0f64121a68a1e5208dc17f03020fcc0449483111e358c07980b914b6164c0c2893f0d3a02f4a5082ab0a521dbc0ba811b027e2afc090833b047229e431f863d156e536c5614121830205d4a508185127e05fc52d8593027e2afc18c812102c104fe120847102c1046e0bf818114b60fcc0449483111e358c07983190172061449f94a1017a1dbc0ba85670aca158c1338ac3156e2aec55f86410d6e090453c8a9105ca041409f408987e602e40af811b025606042b28ab70ac62aec0c2893f02b62afc05e94a1011206140c0893f08e2090415585290bce178405f878b0f1e1e5c41893691dfa034c2fc84e106fe2ad20afc185030202e41f9811b025624fc0ad8abf08e209042c980bd29420aac294876f02ea05820adc18101720fcc08d812b0b2602f4a5085290ede05d4133815b14e2057c2e788210f221e74425828514f20d841198ab6850b099c0c094a1055614a41af83590c7a2b0c4128a9103260a14069936886c306140c0893f0472016c060423384ce060431f863b150e1ccc561415f81720fcc08d812b0302056c5388185127e02f4a5082ab0ede05fc235846508de2adc55c8ab50c7e183453c815f047203cc18c812082b70fcc05c80bd29420aac294876f025606040c2893f02ea52842c98267046611ac55b863b158618fc543823d02421ccc0ad88470f2e047a133c1810ace1594561863b156d08ce11e816182c2173c3c880be824306140c0893f02ea17042358ab70c7e18ec5438ac3199e2134399411b817a0fcc05c94a1055614a42f3818502fe06042f0895714b615a408d83ff08d611c45978b390c7e18ec57f809105d6015c6da8aed1a86106c5be8b32823705fc0908af5030a255c05e80b907e617641a8811b08d611c4a518b2f16721d9c3b286310c76058a08dd4a102fe06144ab823d0302296c2b488a9055614a41ac85e1295a213408d413d8bf63bf2090c17f115206144ab83f3030217ac1b18121294e08e41198aff161e18fc597846b07fe0d8432f868c824302e40bf818114b615a40c28957017a0fcca5082ab0a521dbc0ba812101e6164409e8b2d04ce0ffc235847108ca2cbc59c8b310c7e18ec7498aff15862c3c1758733062e51421ffc3f3017205fc0c080f30b22296c2b480bd294214a43b785e70bb20d7c0ba83590bc20d440c18821109620bc561874b0c3a521c3958699164234c414a850d0bbd099e0bf818512ae05d42fb860d07fd04f6237813c824302e40bf818114b615a4454818512ae02f41f994a1055614a43b781750242099c2fb836107ff4c3459c43618bb20d44341866084cf05fc0c08a5b030a255c0ba85eb06c6099c59c868d294604f2133c17503db11c409ed4ad0b9d04860bf88a907e602e4a5080bd0bb20d442dc858f0b1a2cc459a812102be2ce40f687670eca1b74371861d0e52)) (q (ReplayFast.packedGroup 6 0x351e1328d46a827008c81e441d882e10729fbc26927ed4fae001800701864e2467993eb161e086c03e814905ad4fde25992eaa7df12cc84b53ed87e234129f5c0c3000e4b64054844b02dd4f761fb8d04a7930b1ca2653c1844251b29d4cc3b268b0ad413d443b889610ec16c45078a0e112c9ba4b3980463fda0fdc5ad01550456163825d022a122a092c2171671042e20381fb078204949a282d681bb099406e810b04b13fbe16b8cf3800606f4a3c4ba783060d640c0835f04fa03f25a3c1e7168d2ce610e8b3896fb001c539440796fa15442a68406889b008c7f740af873e11341148f4127222e9c0574b7d87de33cc1f644ff89fe2df29cec6ef09de0d929c6c023207d4e1e143944294e70ffc539537788820ffc7aa5149895e50d48a45371800e1f8a8e1cb5323854c6e98d8d78a6df008c81d535b8b6605ba9a2c1bd00891006011904c8447001c2268401073e088c058831f29254d063749333864e3c9a997c3e11ea129ce9c3844114e54c66159870ea62f0fc422d530d8ff2206a983d10f019e41a2982c0d301a14bc6276931ea0eb451c0679074a29312bc1bd5119a5ce451a832d065019e439a86ed081019e466a56cc4ad04c62b6284cd067019e43ea7f1c80709713f7625687749fb7009c8724fc3804e44327bdc02720c93d6601390f29e9700948034f3f804e3dea791c5b102dd3bf62c381509dd712b48904ee9895a4cca76fc265026e2a6276bc14f05ea0bfc0f04ed1804e43c2731c4af1cc53b3e25784ad21a53abe3ce884c957f098455f8df29d57098c13090989d3312c49754e8d895a3c6273ac0251fa939b601390dc8fc31f84a344e63895a4262730c2651585396e013911e9c9f009c8734e47804644a271dc027221137ce130818e9bd7009c8834de3804e445a6eed21d23160b1c9274d9f858e07326c4c291034d361e10f8ed11a39361661180409b07009c8874d81804e44626bec4af06f90f2e1e583809aeb009c87c4d639a3200fa6aec02722913516013914a9a6312b425790be86530ca40b74d29804e3f72693ca8d0d813466093853b0085344e2e885db0a15343e03e80810b0e054a57cc37b06fa0e841f88af90735107620e82d89a0b50641bc4407809a101c16c843507d534061278255010133ee1f783eb0b424c1a679c43d080d33560c0818500f9334615a82d6991314ac2704c6b856a09f261dc2f905e2175a3e4c1770f9130b60678280984b0b1c08a825c97f3150c1ef8393091d2e0e1498b81844e069a5a3cb9b26f12c7e81584ad20591c861a7835d03761c824bcc31b05ad101e2038978905307040d247eb8fd620a258bc31b168d2ba63778364825f2c5c0978a57025a2c7a097c12f15d12c5e5488c6b02562c5a5bec3c107392db617a815296b71c6c17b874a96b30a2412c4b579ffa3fac5a9c2c7169b4dbc12e4b4987de52147364b47863a069a337c66f0cd6089c3b14b438ba2174c2704b3d8bba178c2704b3b8eae1c8a59cc2d705222cde0de81a4966b009c7ed4b338352063a598cc5d162a04244f44b2f98d22c5c08489ea965b169c0b64b1d965a2c7408389f2965b044c08689ac9657060c0c080f895eb2bd47e7826120592c9e27d83bf07392c8602581fa96230cac3b24b0f8412080c16b4b0983ca0b042eb4af99d26192a57ac26304d23f0a575c26315812b9e0138fe295c7009c7f24ad9831e0dec2ff86a695870b1c12d4ac1831e2afe0d48c88957b4fb40c74ab98382011255bd00b095a401a557c4fb07392a362bb857f07d92a1e21f93749507033c7dd4a79874a511226fd39d09bd29ce7a883ee94e3154c2e58e7507dd29b61e1839c89bf514c1bd44dd89be176c26e4a5d84c6063a52dc0271fc1296627182870dda1ba250ac2c725cd07ee0fd816292f3104416c493f8ab20222419c43f105f0e6c9ba83eb1e120fba414cfcb0966415240fc53107311fee21f8c2c8fef009c7eb47eb895a12bc7e747e3891a1f861be853f07e20fb23e9c62118751f263b58b6c8f8f1dac97847bf8ee24c323ddc17b26ed1e560be93ee8f1f0c6c14a478b82ee2e0a07bc57301ed1e262c88e8c8ed305ec3b4478788c250920ebc1d71e951e161d98ede8eff3b3c0d347798a4e398205ec23501791d3618894d28e5f0abc9d4472b881651ea38bc62326491bc61518de28dc708740d146b79dae069a0d8c21703611ad60078aea8d5f1db43dd43fd88be0ff20adc6b302b504f615e813c81cb14dc072467d8c3e523a330c62328dd190602894648c6f186c68c46338562049a318c61b1a4d177e3158eea8b9718a471d4593809e3aba2afc04f1d5515763148d288a271a5498b45098d2a391a217c575105d10a615e881e83db18b40f6407b85fe01ea200c04f29190ffe028946687e716bc6c24361865a520219dceb1265d0cce29c87ea865f0afc6a2430b8a5e37aa142c2bf1ab9099e1b78bf8846711e406641ed80a60fb20b1c62b1dd105862af85d10ab9057e29285f90de9056e17e82b9027f1d2c2ed870e827b14d440f413985ee1c5c3a5411b80321dfa07ac2350cfd02f6329867e817340fc82d8425209102262ec817f03020d441f980b9011204b409780f501e602f42da85b90b1e298408d8a6d05c61ccc424882d02721d943b3861d02c504e60c0818502fe24e4326865d29a229a208dc17f0302) (ReplayFast.packedGroup 6 0x33ee67d8cf3021653ac8e2941b22c533ee085822329d647fa679c00b021633ec31085f519e64264575907499f7042c983810b29d933ce0858cf31c6e3ada679c10b260e042ca5890648ecf0cb43b34c3ba5ee192232bc00b28ed100635f86bb151a443a085c6571876001c6798aeb19f60344310948f1dea0a24011810b1be21dfc9969051105e10d410e82171c723fba085c023291e002c2fa80d129d60dcc003869108021dfc2ef8217043a0b5c996810b20993bd65758223291e008c82f94df20c5349e0ff84130c8d33ee67d8621291e52aa67dccf315d6002c31593230d22523c59c4cf3a9d633cc310948f0046403a679d4eb19e6008c003862b06e60344a75800b26461a44200877f042e0874a4785df05ae4cb4085900499e71884a4794a69877195c679822329d6524ca68800b000e18842fa869b265a39148a1877f19f6087421a843d1dea30ec0d2829505660d5415a86130c2e0b4c1df85d705b218f46934ef599f610d4003877f043a085c111800b0bea1a6ca4780d126fe3fbc16981d11de93fbe2eb8dbd03fa3cec7f74cf3a9d6524c6798aeb00164c8c99694d30c56002c9918691000e034471e877f0bbe085c10e82d70217001c315882f0efe042ca1a4c3b800e18843bf821d042e06fca7782d70e024e6c61d87450d8133cea75910529d61884a4980070bbe4cb487c948f29d6001c0688e1b0efe20bc10b821d086a0b5c08580cd19e51f36005940a8caf52f432b87cd04462bac5a992bf004648bc811932d239248ca917d43123864d34a6f922ea863537c80f52bfa65a48c430f8b7d297547de95f80af20a1472630f8b7c8f9b195ca5e94eb04461f348e591cd29be52848e447cda9d6088c99682c7283a47dc30f8b7d28f1195ea5e94eb044652d457594f90cae45bca6f91708caf2bac00594fb0bea195c5be87cd0d2252aa3e6c7cd2371195e0058aeb29f617d4a188691237a46dc2f48657234550c657594fb236646e48cf85e90caf4d740f294311a0a0fc41eb86470cea195aa7dc5ef0c3a46f48dd93cfa89e0a2427793cea9f3186c00585f529f21a4405794aaa9f32bac0578b38a96b45a4a5a916b29bf002ca3354b5a96a513aa5ed4eb297a537ca75800b16a6187c2fa90f115d6444c3489116a9bf002c86d8aeb0c3e43ac2fa869121dd52f6a75949316a64cb488654938016436c57590eb21de519e30e9364a8ab1cdca499482a7d71cdc35f41f583ea06cc16b4e419c823ada9a6c62916f94c0e3149364a387150c2f451b1800643949a6910c9f1b000ca2a4f478aae0222786c6210f01088e9828222974f186c0fc8f0c8803179c2f084d7174d088ea3484010446519c91d8621291e008c82c4eb78c423d1a200cb53044651a4a6d42238446002ca7c85f50d2a33ec21e843528ce53eca6f8b7d001617d434794bd004613fc0038de90d6e53bc1aa8124844753ec8d894f928ce03441118fdd00462bac8e18003291e52b48024223801617d43478401001617d4347800726060f0c1de802327c60fc41fb8eb70446312c32381ff291e3d92111c007044637a4a524eb79d6e407c9f58f8ca9ff008c83054fb96a646c2a7cc61f23621874310932d29eb2d4c91951c3800652b48e1410f84ba043c09951b1a8ce53e4068800b0bea1a5401194f71ff6002c2fa869529ea46c456c94faa9eb002c2fa868f1cbe523ca7a54fd84c62462a7dc003295a45aaa7cd46701a251a430f862102c20a0c04494f4a9ef0f0c53681c10c2e069437c830aa9eb51a4001917100463fec9f594ad1f0619e48b554f3895a137aa78c003295a4402a33d46728d2452aa76cb5320c9519e00594ed0bea1a3c34a946715d64552a76c61d29e2187ca7654f18c3a43ba7a3c003000e07e47a3493f86a217841ac82d3127d53be30f82d90efe103c10b821d03da0b5c2bd81fd0c91519ea3390fb29d7000ca565467a8d253a4a7594ed001617d43478b5326e212b4a3354eda65a450aa75d46916a6188488b54e9800652b486d546980164b3a887c53509b140468088023220d2c26a34910e9233001c48c419183222c2412d502fa05e513c58f86912061538677586912245537e2569370a9b746ac0679086a0eb452c3489074a9af48cc348922ea9a744fc348914299f7001c67d53cf84b20d9425493ce8f9b1f34a2754d1800e5294a708e86a99703f46fa54bd800e444c5398023203d519e920937728cd100689f922f291e10023e6c0230f9952ee0119020a6834d0437247cd895a3fda109c8570f9a084aa5cc79d10b54f3e37693cea96f008c87f54b5895a459aa59c02321e152c6001934c84eb18a41f741f583ea09d29e9d3d30d7d52be1698088a95b3ac466854ab80463feaa53c0231fd5529611086270efd528e37c86bc99f733ec9ba54a1895a513aa4fc62b03c51ce635e86bb0e721362668cf3500d606d411f81a50336090c1918cd08937126c2fa5321a87206dc99053338dd21b949999374a9271c8ca48c3210ecd523e003948d8b26361aa40c6bf0d720ae46f344078c52101aa3dd0fb0046401a419c625106551e6011900ca8df0b1c8e64aad8c522ab2a36c25f0d7d51a60119018a8cf41840119154a8cb44c4067906ea8a709948f754518b12192aa22caeb21d550d696d8cf2a84b1fe43cc410b800e1dfc10e82170006042aa0cc0591531))) (q (q (ReplayFast.packedGroup 6 0x75c52c92b30d1e3cc43ba84a92946097c56192289e6329649598f0d0be200249aa4a5984c62b0c12d802324520b0482286211821075e0eb869514b23b361b6931c984b070c009819a94b3075c3708a590676479a58fc005264129660eb86e1090e296490f8a150dce4a6a52cc1d70dc23bec3158b5f0012322c588936e8d4f12b413186a70916296412c4b119da6087c9a68ecc8dd3008c12c825d04c60b1c80f46e78df21a5439b92f70362097c12c82870dce1ba43ac852b0a151b86314836f2649075e588864d03ae4a7c01191f683af0dbc31287810c4a1b8461282c72452075c58f4c259e3e4b9c95946e1887e1c7c1cd93750dc21b740d2860d0cd52c4661284a9095a3fbc94f8f3125820db434786f90f02528c97b8c8b16220bf414982d70376068c12494c29fdf0dbc7f7933329fe415e30f84009fdf0dbc99992b29e6b0dbc9e14c259e6a122c2718fef184a075e029862d14e6008ca3f900f1be21dfc64581d69e6b122c2718f351fdf29b494f4f35963e309278fc33b23e530962718f1526ea11040118c2520453c566129228963f099c347862d14e6014c1b7812300463f4c97f922f0322008c131906094e7013c78a41d783ae4bea200c05114e506c63479446824706c40918b1f28f210047f790e521da13ac1bb8395095a43a43e690ea872b1094245839506ea0f6a775c73726612c7e58f81230362438a200c1b10246100486f4ba78d061842200c123036253a47f78629024606c40058aeb0bea1a44875412388022e9c7f7812303623c7ca6f8eea9e3f3fbc3149370969718ac39b8b4a974f048c0d88bf922392d2e0ff86488dc7340c56d81291695100658f81b10246446a0f7c6290801048e7f7861d024607bc79a915283df1b8c0f7812322a6415c6798fef001651dc0038ba71e3d415e0d88fef00160ddc2569056a2a71b8c0f784eb02464c7c0d890f90362002c2fa8aeb29a5415ea3b913e9e6b1b8c0d88bf9236107be7f7800b26ca048c0d88fef00163cd47ee93252281048e7f7800b26ca1b8c0f784eb024606c49a594f09e3f06c4275934b229d3906275934a83df390409181b11fde3c7ca5881ee9e3f002c99291029c833fbc00594770dc63904275812303624d2c82b4e418362048c7f7800b264a390488141bf8b26087c6088ed303be0b340df8eba82473fbca6f812303624dc42568b53222507be00593252229048e7f7800b28ee1b8c8a984eb03de122c7f782230dc606c425480070bbe121c0688e3d004a3f9410f8c1103be0b340f982d71e3e048c15680fd1c5e35541f651539fde07bc0d8800b28ee3cd6005932522a51b8e58f81b11e6a442c37194b121ed3cd637181b1163e4f92371cfef0c3a2c7c0d886e322163fbc79a912f0a8628541ee913507e250d46cf4f35963e06c4371910b058e3fbc9b892e709524f3c89a46e3963e06c47f7800b1e6a44bc7ee86e29e6b3fbc0d88b1f001607bc371d477226907be7f7862929f906ce79a8eb1036a08fc0f786e28363009c58f81b1036645d27c6d1f1286e47ba0d9cb1f036251e48cb8fef2886457c7c681b32329510e58f81b1232e3fbc0d99442a8f351a47f744018d2210027c6cb1f0362465c9ce8f8ca88706c458f9197280646520d8cfef0c3a009c0d88fef163e002ca2184ad26ca4952a21c00b1fde4c94a278b1f0eea4dc494e53d3a95a47020fad41d058e48920d8d47903623fbc58f81f5095212b49e98289291e1a4439b94430d7d523e9779224a7a7489c95882c7279f1a4439b93d283eb513c58f81b128f2045491341b1a91e524c7f78b1f036106ce34893ce8363121c0688003000e06c4a0e80230582527c6088217043a375c0fa900283633c5c8f881b303624bec16681f4a9433044160941ca9273fbc0058b5ea91f3fbc0058b5f29262c7ca7e948ea927002ca3b8feea91f4ac4a0e80230582304482054799fde002c992543583ca1cdc3244fef9fde43bc0138b1f1fde4662a18c4af205d4f9687b8e2d1d6d4d361498225034d4646310861f243d33a623683af19d219ea588c5ef034e1b9c37485ab16211b8e37182d69f1b3e348c84fefa69a3fbc8915399804a403a7f7cb531fdd4d360138fef163e2d4c92c522f9e2a403a7f7cfef2732445a7f7d399269a18849178feea733009c9a6cb1f269a48a29aac0231e2a41129a6cb1f22722c7c0038023208a188478a53338c3e1e02982d355261d4bde34786f90d714afe68e8ed3092e4f92813d0270046446a917c0071e2b48bc10f8f14a45f304468e831b05a54726801910f804643da83ac0232269415e71e8eb7220140be9cc848a9fdf00947f44e39804e4472693c543253d33ee013919699e710945cb4b1f890e2c7a5bec6211a4d2c7e0858cf31c7233ec30f8b7d0216008c005861f0bea40bc9b88781163d33ee67d84ef24be51a49304ef58d1e1be49994e39821633cc996918128d2537c8bf94a122f933ee2459261095a537c92e4cf3821633cc88e861f001617d4a70937099e7042c99690de8e371a0c30a44018e6e1002085d3050215088e0ff8dbd299a104c38d8648821738e40858cfb19e6002c310948f04460a2412c826300464154a3b90588447523c08582230046415a71cc10b19f61884a4794eb28f533ee0858cfb1c722d4c575923729be48ea71cccfb0216536c57594df234d) (ReplayFast.packedGroup 6 0x4b547538d9d03ea39328d8c1231d36045e0138ea1077250cc0bd8177022d464652c80271d4125f60bd8177050e3a548c891b11c3e488c6fd897d1cd6098c75a8693098e3a94271811692fb3a548c891b1244637ec008897ca44709847638e6aa3ef0bfc034814ea3630a1c12c8e94a3234e1c74a515982f605dc99589aca09f05ec0bc817d02ee2614015893892f30ab44bc503f8e6e1874a4187250b4a15dc2ab4b3181f203fc2c18154963b2c74598501b8aee169416c4ffda3163fbe947854325093f7699a916a9f9f4f3427691f09f7f527422c4b49951a2d221f0c57907c2156a72ece5d0a1d3ce60548f239e4602b26f8c2dd1be13c8631081e29e3f12143464f158b1205523edc7db10b538fe2c381549be30a843ef4ded81da054a6e4c2550199361e191824905ad334629c8706889311249ec4c3b8c8e190c18085810e952d262958b489677188c59d4c398aee14ac2d082d896232c441c34b7d8902190a5b5c2ad05661aea588c3891e12129256cc4a918752ade1c383850a563ce21ddc3bb28761842556c4ad27dd29ce029915894e3167471f47c78b2e1f1a3dfc17d0f7d1e2e3b5878a93070dbc556481f8c5229c23f5c76d13051f8e0278b108f030dc45b540bd88c602f2395c61f0e5503ae00a80ea8eff1a4ca0846e9801e4fc2364c53b103d110661c845a837f0dbc364406b804e01aa06ec36d25a501ae03581bf01b907d61fb93e2837f4cb422086e903ea06fc5a99231273a535c76641bf8dd207d40df922d28364af23bac6911d991ba67988441a9ea07d6011844103ea18ac37381bf0dd20db4827939d28ee4132373c5930dcd1ba6790802320921b9e0278d868a0f008c828444183ea18ac1b6932483eb008c828862114e506462e9855682230bcc16740dd822207d406e82c1058e110401181908883470c91341f5822201ac78f929d004640ec0fa941b243d07d631594a08223008c08841b58e6e1c8a088c111036a037416392290d2a07d430e85f5000a4f4a0fac0dd058e48a434a81bf24462b6491287750e6e12a4a368ac0836b04440358b53243d0446035811101ba0b040c8c1910c5630442a183dd1b7a0fdc7af41918c423f72088c1c52076013c8c88b1081bb150c0998111091d01ae0c881f50046415c220806b01ba045631486e681bb403c6f891b080d7110406e9057022a141c9ce900b00d606d40d28323052a1906009872e8a0f06fca0d901a822b037482b902120be12b408a44418c3e415c06e8aeb0882141c32086e78d221c7a320d41b2045141e57585068883110430f871f0d22418a220d05720bd03761b7937708820374a3b836f0246014c0068013201d11069bb805306de048c2208641289e12bca3b8a591fa51906575836f0246014c00693770efe3e343204441a6ee014c0df81231bda1adca52937f16fa3d9c7c68a591fa107d6011836f03ea4c0c0c881f508821b9c0c886e88dcf0dbc981922888830dbc31692bf0fc507d60fa8191037e048c22086e71e691106821903f273a41020fac61f088207d41b787e300a21e023f1d36520891e061b78123001a1f8c25793650022430a374c2c7283a4ad20fac191037e1ba456c81f525611ba69559403255111060c892bf1fdd064678a8023024611047df81910c522d4c811419183220dbc3c041919f7e0644243812308821ba400087eb022a12b455b8de919a11fae7fe8dc919a11ba624386e90fd61f8a7dfc36f024618b40c884410f0203761b7812300a6003424386e90fd63efc06e801320153efe0098fbe8dd3048c52c41918c3e008c0c88aeb024611041b787810a0f048c80f82c70a0e01347b281e7058e1ba49e281c88a0f141c12d41918246110401181908c8329647e741918c5a014c1b7812303221e04283ca5915e9110679a84410a0e4d341cd816f005e190278ad1f71e2a008c6eb90032363004c6684f1582463cd48fb91b1245e18a478a84af25670044009908aa45f0dbc0918f3500a246c43f184ad245d47de30f81bf23ee4e3456c836f00461e0482051f78c3e47da78acf15091547de0df91b123ee2b648d881231e6a0dbc917c781244a00446988114a3ef0dbc91182c70c3e1e0497392a8a36346c401180530c5a2c441b781232006004c00651b180a618b45888fef80a60dbc0918023001a003c0088f5f1f1a3f1a588c21f0b2636245884f8d895e09849754f1f9a4e17a494e41d78786185a0dfc02703ae06fc24387028eff3d9400c801720162bd40c84703a75e29b41e181c10b52185c297850c8677087c2c9804f0c421dfa0dfc1d7037e3c7c2778f8d06763fbc34884ef0382068c4148323052a0ad438193e70d793fbe98f929e9f1b3c7c14481bf1fde3e328a9c36f26053fbe1b7861f26ca4bbc9144f8d9e3e06fc19dc2890676523ca01941d058e470278fc1bf03ae489c4148727850e4bba0dfcf8d00463c7c7f7872728ee00240df91c3207506fe31581be8e4f1c9c8224fef86de18b49b28fdc9e3f008c7f79403283a3c7c160862b18220cec8014fef8e4e41027eeca7320893e360eb80230e4e410a52cc36d272d1b9e00980111f1a422a0ebc1d714b21a5476684870dcd075e52c81d71e631a5476641d794b2075c79881c1034a0a1c9778fdd24493cc634a931d0012177c00281c1034604940c18185007d29660eb932d1e3e)) (q (ReplayFast.packedGroup 6 0x7b42e885830b1205c4360892f014e1a8c49683d71e51077e04d8f3b03b717540b841d3848605ec0bc817d123a026c78181da83a3045c0b1812502f605e40be81d303fa07fc0ef81d11239077e19281550ba205ba0e8c163064a045c0e981d1024a0d1419a85bd02f605e44c581eb010e02744cb816f0b66269432a82130ea5076e0bc817b1342261c4c985ff1d9207dc119899b0c32265c1cc81da83a7045c3108163064a077c0e981e9013607ae192816a83d3049408b85c5068a0d0419e817b02f205d40be891d12460bd41b4897905660abc4938935124206240f487c30f8a1ee442481af104a17ec49b89330b1218ec6ab877702a9074e10c816a82c7049408b817b02fa05dc48f81630c42299c0e9817b024a05e40bb898505ea05f448f817506d225e415982af137e269c0f585f70bfe17ec4d889bd1e064e447a141eb82f605dc4df89ad0b9217141a081eb1382456441289770ded07ae0bd817902ee3c544c241d382f604940bc8177130a0bd40be891f068a0d0419e817500aa0324038836912f226a415789ad03d6269c3e181890f7206aa0b1c49702fa04940bb817b123e05d408b8179130a06cc79082470b9217141a0833d0c4236f40f0816305660ab415789bf134e074c4e0915927ae17dc2ff85fb136226f4017865f26cd125e0be812502ee05ec48f8175022e05e44c281b31e42091c2e685c9068a0d043108dbd03c2058c17f82b3055e26fc4d38497100a162431e874b137a1a742fd86810efa1bda402c17702f60abc4d382b3137e0ab4310817d123e17242e28341067a27048ac93d70bfe26c4a468f02892f05ec0bc8177130a0bfc0e98e2f0121074e0bd817902ee261417f8f1483670c8c18d8f20824b045c0d9897d024a0d2c1a7849706460c6c1938f210b9205e40bb804b009e074c01b81f70466033433885dd02aa52645288a6914c2295453785fd0ca23c946f2842719d1074e06985c90b8a0cf40bc817d02ee24e407680ef1c5e05544aa895d0b0e16244ad896101223cbc3528db307ee12ec4028734824b05d408b897d056205e40be8177024a074c49c8d8b05fe07cc16b4d8b836605f44be817702f2074c49c80ed009e012c0088d8b1e5a05f40bb81b312fa25440bc893901da25541588d9d0c42077417a836902aa094c6e1c58728a136760bb817d03b2253a6c5c17d02ee25444aa804f033e30b64a78b6d832a07660c48af683a7013c025803703ee068c10b81d903a6033423f8646969f0c0c3254b419b16008c6c84b1b86ea3ff257bce190046370a092c175022e25f4158817902fa05dc09285f1110e217c0b1836914cf09342ebc24703bd058e0f181e1048e0bfc16b4125822e05d40d9897d00220ac40bc817d02ee0a1c00680e3019e038414a8939006e068c0928af703fa05e40bb8a5114ae294c2eb819502c606247ee816114cd2bde0bc817714a2295c16082f314a606540c4825d1cdd25f6192816b009e0c940b7821f1da616c401b80ac836706cc31985d31b8106ce1589441036507de2428dc883b70e3478241b38366003c703904e836705e40bb81b314c6381c0bb81b302fa257401c8b41006e2bdc0bc8a63056201c40fb8b071bf62c6c142861703122d3c2ff8e84836706cc4be804b1b3a0f8c1b8800d1ae625f402581b31b3a0ac40bc817d02ee049c2ed8c2d006e067c49c8b6d02a60bfc0ed4c2d824e176c14283e302f205dc68c81f7185a371c7078e0914d5383e2e985db00962db40a980710bae078459085ef0ab6127a704c17902ee526452b8a5f0d460dd47764dc782f205dc6e3807514d6294452b8a530d460624745497d836605e40be817712fa381c49c9499006e00e4528828514d617fc30b8ee71e8a12cc7044e07856205446fec5db024d25f61c3838907423bf4a4c43e387c63b8470384b31e6d0f8e1f18dfd09623bb21f1c4ad095e383a0d9cd9d056205e40bb897d03660d2c74a88871cd600341428e4d05fa0f8a735c17902ee05f449c83570096013c73580cd05f20bf4242864a9d2b06cc1ab817d02ee0bfc17d82f5060606742eb86bf0d8217bc349868f0d2214f4a3181e10382012c027816102a217740668955129e257c4a881f183123f720d9c97d1b3a06cc0f8814f1cd705e40be8177127252645318a5f14ae00dc1ba819b1bfa39cc1308ec083e305d4735817902ee012c0f88887001907c6158897d03e20da46de41f183e203243bb41b3856206cc13d4e6b85620a147268eb704f5393635e869301a125f634e82b10b920d141a0817902ee049c14285db12fa00dc6e3949914a229ac2ff86f71c3f20ec33381ac9b8f01cc0a8497d856236744be8dc7024e176c142800702f205f40bb8939008601ec70f82fb1bd9387e35e85ef033e077a6fdc2fb04f5371e0bc817d02ee371c025800d110e01cc42f4dc7837e05e40bb86211b8e11fc20f85870b0a221c0b98f3b1b9219126e3c17902fa05dc77e893892fb0ac44be4d9d85620e1c4bec039007a346208bc1171c3d07d617f82d7049607d2264c2f504e507d6126803e822f25f47568287022e37ec26481f51d6a4f8474a44c9850e045c6fd80131cd64e3c74a41f5804e3a841b680231b8e05d42648e9b024607d2264c3b9070a0e6c1c3857f099210ea08bc97d1d5a0a1c8d89191022e3a6c00491b1002207d60118dc71e6a) (q (ReplayFast.packedGroup 6 0x17c19281df05fe0384076c35d0c82082a070c2ff05ae06e40b1406980be077c0f4832501c205f46e5816b02de17442d385b325ae05440aa80ed01de0bfc17a8303094202440348f351e5a02840cf800d10c221bc43281f110c501a602f832503be05bc2e8815506060bfc1ab92d70b6216cc2ea816b03d2068c056803d00a201a40e0864b1cd21a320f4c325006e05ac0f0c09b0345077e02f832503be030c0b541df80be0c940b7805f03be0384158800f064a05d40be85d30b4e16c42d6863301da03bc0a4816b09420b5c96a92d910d60944436886f10ca090c0ce848910c208cc43140e1864a038431985d302dd077e007805f064a077c061803f02de16c40cf92d883bf07ac02f41ab90ee071c43c419590f600320b1c2430345052e23f841e824b0934105411783561edc39940e789121512031c3751dc1017e03d81c502fa05dc031805f022e039c092814b0186254417f8664829701ec0e2805f022e039c703812582ee004407080ed0bf6058c17f824d00e200dc0cd820a81cf045c02f806300f607140bd817d02ee21d448f89a900e2031417f8d55029e38bc0aa820b1366034c00889bb0b06162439792ff136e27041b480e7135e07a44d6411780be018c0bd817d02ee079408b82fb024a21d448f80c3029e0044974412585f603b46f6814f0b0e116a08bc05f00c605ec0be8177022e003c061891f0152058c15880e1033e346208bc05f00c601ec092811725ae054407080ef02c6031c01c814b1e6a01a20b1c17d02ee217c0064117824a017c03d85830b0e058c070814d0296045a0b1c5db0c6604920a5c1e502ee00ac01b8039032a0e0c0b1814b03b20dd4456800c83b322bc006414b91560032092c17702f601ec0e284c9135e071c4d589ad03ca067c79681e1134d017e031807b02f605d40be8177000e012402f814b123e031404b89ab038e26bc17a89790249052e031814b012e074e01b81a282c736840f38e72829705dc0be806300be012408b82f50606258417d8e0702ee05f403d8957038e254c4aa8341067a034c077819f12ba253c3528d6d0312211c9938270822f17242e28341067a05f40bb814f02aa034c07680ef0b0e16244aa895d12b625843528d6d108e4c9c4038271097606241ba894f007a256202fc063009201ec0bd817d02ee017c48f895105fe3554109895a80bf018c0288049000201ec0e2817b02ea05dc062809900be0bfc6aa91f7041638bc0aa872f0b120da416b83270122045c4da89b302c626ea08bc03701da066a02fc0630132031c0288049000205ec0bb89a90072017c034c58702a2107c077838680bf05dc031805100920004581805f1b2238c41fb83851c4d017e013805f0736369a031c07b02ee077c034814b005600dc01c81d301da03bc0ca81d900c608645808b07022e0e0c58183751b9e008c713411788fe045c1ab80cc84332bdc0f38b4083b301a40ef814b006e00ac0e980ed032a03840bb85fb0432228c0ec88a68433077c0a5802b0432074e0ef814b006e4d4c0e945fb914a003224bc8a90019074e0a581d300e6032403181df007200ac03482b100f607140bb866506960c0c17d8619114a2bec006822d01ca2c1c1c184970bf60f8a30cc1df0c3219961588dfd02a5186603481df029600dc015819503a601cc0648063007205dc1a583030c322bcc0ec8b0c8c330ac403d81c5045a51040bb8383092e17ec1f188af01a200322fdcd7305620dc411d800d093a0a1414a85f50cca1b9224bc2850d8108ee24f86970529074e0a7815106ae1774066414b83be052c703817d02ee01a44a881df056201ec00880ed03a6067c4a981c712ae06e41b4414b82fa05dc03d81c5029613244ab423383123a020e9c17702fa25546168950829701a4007817d02ee25440ef807b038e254c0cf894f008614ec31980ed16da2552034c1df056201ec0be817705fe35540e9895b0426003c03482330bb6052c093423382fa05dc42f8153043303840064213838a05f40bb814f1c5e055406980ed01de257c2c4895512ba25840f4827312ad07a635285c90b8a0d0419e85bd0e6a21044238811264e201c13784bb058e0dd46ca87732991077e0bd817d02ee247c0ef81d385fe01c40e985dd02a9077e0be817702f6247c03d81c50b9a0d141a083350b7a05d44d481df135e071c4d5819f0646091c11689a70c9a07a416b82fb135a06240d587b910aa20ac3a9823b1386197c4de41e982ee05ec4d4807b055a2eb44d681e1831239241638e6e83bf01ec0e284c883a701c479d4125829e517400880fe822f01cc71f407b822e049403d804b009e074c0ef817702f605f448f81f700020784a3085dd08fe055417f8b4e83c305dc0bd817d123e07dc01d8f03275a0d5c6e1815483bf074c08b807b009e012c0298007000204940bd817d064a4bf40b885d10baa169c2d8945f02aa51741ab8303019a02440208931125a37bc79783d71255074e08b807b009e012c029812502f605e40be8177130a247419292fd02e207dc4d285d10baa169c2d8899f019a51844ce89970c9e091c3388de51e4a109c1eb8f0b132a0ee420f41d1864a388a0b1c3d71e5d01ee0b18325024a045c0ba862103a236f40f181e1048607f416b82b3055a0abc0e981df00f6004401f407b9c5e05ec0be8931126a249c03d81571256) (ReplayFast.packedGroup 6 0x7560c0835906a2060c00f80fd165612a426280071c2e38dc219819d091a14fc2a180891c660b3c0ea83ed030a060c1bf80408867007c7128e1b04c6063c0c28183035200fa20dc5e7030217840c180fd002e104626b80cf16550ec60c28183002a0f3402043939ca6380c09b8da883a706140c08cd503a601fa1c8ca751312036453f438f830a0604041807f009a01b21c1c35906a2154c0d7434584fa2caa03cc5e7030a17ac0c18078868306040c184c51d3d0bee205838483bf09c45af86e103bd09c62ec893e84a3061c759424d9d6201b2122c5d906b217841a882d10aaa02220efc5d906b217841a881de846706140c0800728e9076e00285f480db01b41b18359041606140c081db03ca0d8c1ac820b00020124119818503064eec01f42339b8a008c70d41f5830a06040edc00f00fd07162ec85e10ab6076a03cc03f03820f4a036c1ad06c60d64105841b1dba01b403c86390bce06142f58183008200fc0e093a307a6003438f81c51dc64cb472841df859e3d1a0d6c3f103be000c0d641df83be07e40fa836f00a6003400882331bf2003c1a8835906c60d7c6cc81e507e20184725423387e207940c281832776308c02342199bae008c71641f583be0dcc0f8c5eb0bc218020f5c6951675077e0e981de83d306140c1804083bf0d8c1ac8eb10415076e044835906a20b420e9c07907e206b20e8c5d9030a05fc2f580a9015608a422841c586b20d4424e81af859e02220d6c185030636120d5c4cb09a20b620abc58902ad065629a93de822f045c09341938a7e34d20bac1a5048a069a0b1c61d2599045e2988537094503b600a838881d3064c35f40e18e1e344434640cb8a56160416c40c58b361dac120864f2679028e14c825704dd02862cb8751109e1cd203dc38509b101a694f92a500bf150c8cc403387ae1594018c7e71026151a015c069018a01ec0658069018a0ac40be817906820d142e4805f064a0a54361802b00f60384018800d01ca25140198d190346033c0538dcb02de250c9ba89470b4e252424483931dfd00ce062832500f600c40cf8f22806301a4062832500f6021c02f85cd068a0cd42de817902fa02840518095127a068c4a18dcb02de251c01e85b3128225341c68655086608543e7880280570044018803300560a1449d8941129617fc70f86f481c32174065c03703c1031603d80690562017c0bc817d02ee24e48278887293200dc01c80c3018a031c070832325b6025c530800d27220a540bc817714a217342e483450682032c534868d0bee185c0d686db0f7a29943f9838d075d032e361817902ee0ac40728a630b920d141a085fd019606b441586671bc220ec32786f514de1b6453540e3871a10ca070c17702f2017c034817d03a624e2065c8070fde1ee49a8817902ee221c2e685c90b8a0d141a081af07621bd40918a6b050a034c07180cf0972295c1318eca80f701a402f85cd068a05e40be817700f607ac49c9499006e07dc5288a690bfa032c3dc882b0d01032e1a28341035901ee03d8ec300f601a402f817902fa05dc49c8887293200dc06580c914a203842fb85fd0bfe29a4535868d0a7a196c77840e182f2017c0bb806902fa24e401b949901c205e40bb8a510b9a17241a28341035a1ef43f98391075d038603d80690562017c2e685c9068a0d040bc817502fa05dc0748037019607aca4c8a5114ca03b429885a905b206b43de87f3075e0e2c22984590a161524312841112e901ee034805f02f205f40bb80e101d207ac01c9499073601ec0bc817700be07ac1c78a6081db17dc2ff8a6b0db6379a074c9391d92251a070c4e326ea01a402f817902ee07aca4c8a61071a01ee6ea80231c5501a602f817b02f205dc4c2832502d605e40bd805f02fa24740bb89850136262c03d80691312071c4c88325018a05d407082d705ee38d40e2829502de0a0c2d98695276d03860bc817b00be05f448e8177130a026c4c5807b00d226240e38991038a0d54139406982f205ec0be805f123a030c03d81c500d20d54076406982f205ec02f8177130a0c940be891d018a05d416b82f3052a05bc0bc817b02ee26140be891d013a265c04d898b0b4e16cca4389a51cd219547a7405f82f6017c19281df00d20384003800303a205bc6e5816b0ba216cc2d8815502a20bfc17a8303019e03a40488163022e275c4ea89d309123cf20b1c03f033e02b208bc07b03be017c192816f0ba205542d88dcb26ea07442d982f5060602441ab85d502d601a40bd809b034639a40e0803b0d1a045c0e389df13c2278c1c68f1a822f02440bd89dd141e285c3298f4e81c3077c02f832502ea038415682fb05ae045c06281710ba2055208bc11700d2017c17d817b02fa01ec0e284c9064a05d415682d703d207d40b1411785f60ab4009801104f5038603485c5068a0d0419e817b02fa03840d58303032a045c0ca81db03c2017a0cac1db03560bd4070806900be01ec0bd817d033e058c04a802d0329076e0d5830305ea0d5c070806903be017c192807b02f605f40f8819f02c6076c06641f180d2077c2e2834506820cf40bd817d03e2045e4938923124224dc0c48116835701a40ef81aa842706e410d81a283e307dc066847f0c9507a6122803e8357053c0088b30832b06540d5800c82c7249449181c7125103860ba807b038a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x79c6cf8ec480db005479a405b838a006200dc0eb0032016c0368057003601242c9824d19a9016e00c802706be179c044818b00ae074c261870b04a21a640758da9035a0e4c7888593049a03ac0448f171df6179c2ec8511030a06040e88007094e14fc0ea8f070dde2a144a5805b07b907561d8805683a703ac04481d4831702242f385d901d614440c581d303ab00641388f171e02394c8e18efa83a71a6424f41c5804e06b60758218831717642f085570d32015c0c1c36b263903ae0c18057030a03aa082c40b28d5022602b836b0bb20d642f0835103be1a5c044826716be01e2044c05706d6077c34b85f50c3e015c1b581df0d2e17d430e81c480f3156ca57406d804e008c6eb405780f20e840f48079074200640c28183008e004c00881a90046022402b83ff1b7237146f98dcc80af04140368057035a179c0c285eb0306062c00994e2820b09c473c8271020a022402b841303a606a41af835118660a5441441d39b52074ca398ea283a706140bf855f0431062e00994c6820b022430f836f0bea1a5c0ef40898bc217ac02b841f030a003c0c18041074201e60368b6500ad01b602b80791b4611646e88049046601b40078cd480f317842f5805700aa08cc20f406d83e2093202bc01900da1314036808900da00640c28181030611646e88593049a020c03c8da3020a015c0c5805900ba248a0c5c1850302060c02b898900b6247203cc06d030a0604041818b1b4501b600c802300f200640368dbf07fe5352036c1f500da01e400c81d300a20e0c0ea8dde83a7006403680790b96074c6ef83ff0991074e03c801900d6074c00c806b04fe13b4762427f80f201b4314939307d907d60368079003207b42c9855308b2377c6df81d580d6373203cc019030a060403c81d51b2e020c168824c83ab01e40ea83f71cad075600c81d50b26093402b81050317062c1a240578302060c02b899483ab006403c827e80af06140c189d100ae24aa0d7c1e51dd5062e0c2817f0302062c52f805712b5062e0c2817f0302017402d893880f307d42c98079030a060412680830032060c7548dab1d6239f40f38345020a0b4a03cc18503ea164c0bf835906a201e4055842107be14fc0d740799d6200040fa8593030a060c01f804103520e8403c8363000206140c0824d010601b41af835906a21dd43b98d991b5e062c0c78d8f04be07520fac019004606140c18ddb1d6207d4000804107420e3c3b98d8c871f0004025838e83eb006401180271bae01b40fa8d8d0eea3ac46e283591bd24fdc6dc801118d60752208c05126b10b4e1698922868b06140bf81811606294c02c895085a706040c1898900b22742138c027003108ce00c84c5011300641ff84ca80db01b400c818502fe0224011855f1ba102260368019030a05fc04480230abe37320e9c3ff1b9902261a8835905a601b42ec85e10112156c13881d30d26099a0e9c35106b20b4c03685d90bc202242ad823300a6164c0e98452846700640c2817f0466008c2af8de8846700641a8835905a617642f080890ab609c411982d18b2609fe0118dbe846700641b88023046609fc0678053272d09fe0c2817f0abe36e2119c5e706be06041ac85e101a604dc13284b304fe138454c406d8bce0d7c1ac85e106a20b44208841b046609fc270834508663af40c0818300da114472f8e11026e2aec4c880d91521114603684510a1637da228c1811c2a04dc2598aba886706047778e9d1ca237fc132806d026e2a421a2c41b030a06041a28da31d3a11447284345838a0d1402881d31b690d160e2843308a508ce1198411068912660f38d9e868b0d7c1ac8eb100220d1220dc01908360712119c41106b20d44168808906be08cc13880cf093209fc76a8ebd1c2a022429f801902fe060c0368b2f04ca397c9798dae8a1712cc1328c668823104413844cb804e3b62264c0271e0113160118dd0893b17bc324445980460062229c01900463632228c08303ca367a219c04d03a5106e0118dcd07fe009c7624411838a091630f8e1280db0b1c733401980da006424e406d883638cc20883f1030a060471483f71b26020c103806c8033106c2c980191c7a10441f8824d1dd6091426180ec8837187c1b785f5003238f4349869104e110462088dbb003238f40128e2d0eea3912208c41b1b261044719818502fe01442af8e210152083475981cb83ce072a20dc4111c6606140c08b3f009a38a40e9c00f03a51046208841b1ba6022220dc35906a20b3a208ce45003238f42c98dbb07b6109c716834186da51da128c0cf0681006612880190d3a0d7c1ac827c8033094400c41d58bce06042f08183082203f200cc1d50d3a179c0c085e10306386c22980191b26116422881d50d3a179c0c085e11bea13841349419086500660ea8459098a0fc4714869d030a060420d804d010637d400c81e52706386a262c3f11c5206140c08e3307ee364c04193b100db07fc036445988a207541be8e2888a703f426b80cf00222caa228c1d51c5206040c184a90966532a00cc01903a507560c2818108a236ec0ea8d930036012465a41d588a236ec0ea8df508a6022429f8e1708b24bca229c1d508a637d224ec4511b7511662c98e251c420b1c70b44539c4a0994a3844518306061407580251c5910ce0c28181030625b44a280d5125d) (ReplayFast.packedGroup 6 0x168c1ac80eb177e14dc4e58109055605943d787970c4d06b618082f705fa2ed4186830314ea04a41a585d50bc617fc2b9856917722f040d6847f08fa11cc5db896317862eec2fc808f02ce1ec441693a70c9a193c5e487130ec917fe22e830105ee0bf45da830314ea04a43b7817906aa0b6c2ff87ad0f564c2c3f281430a3614a4069846388c62efa2ffcbb5061a04a40b3802302c90aa65da81290ede05e416d8bbd0a421f9c2e7930b054a050c069808d0ded050618082f705fa2ed4186830314ea04a43b7817905b605045df85ff05521e7c98593390f5620440b3808f12c61ecc5de852105aa1f9c4e5846100722eda3d9c30105ee0bf45da830d060629d4094835901962f042d58bc90e5f1d4c21585468bff0bf41808141177e0c0c53a856f0bfe14ac5de42a985fa0c040a08bbf05ee2ed41818a7502520d5416d814301a60aa465286f685530bf41808141177e1dbc1aa835901962f042d58bc9055214a4231cca513950aa618082f705fa2ed4186830314ea04a40bc82db06ae1cbc22987531772193c05a414186020bdc17e8bb5061a0c0c53a81290ede05e41aa82db06ae146c0a087ab0f661f94231845f05511ede31d8bb88f670d5c16d835505fa0c041818a7505ee2ed4094830d02821ebc406851b069615bc2b48bbd178217fc2e985370a66272c5db8109071a13e436186c517921c4c3b145ff86020bf41818a750ad22f042b087b701d5050628d876f02f2059c0b28087011e04244b189cb019a00dc02a803916c62edc2ff8461071a0ebc3f687f12616206c0a0856f01a651045de472f82f2214c42c930b0f6620840a2816708ca0154043872e8f6f0c0417b82fd176a0c341818a7502520b6c1ab85a10b4a2efc5e4851b0d8a1edc988885310b24c2c3d9816702ca021c04781130212258c5d989cb019a18cc02a80d302811ede18082f705fa2ed41818a7502521dbc0bc82db06ae19343278bc30d1a18ec2fb8bb90ae6117c3f287e70ed21eac98589cb297e02323c2c6b10e151e0e094812d15fa2f042d381708eef0c0417e846708da0aa65dc80b58c762f0a046cbb5061a04a40bb835505b60d5c0b28167010e049c1428ca50bc6145429d8bc5177e2edc3b78113176602344b18037019a2d8c02a82a90bfe05143d187830f524d441a487870dea08c45dd86c30d8a2ebc7ad8bc8811b1dbc5da830d025205dc16d808d08de2ebc3f3930b028a02d43f482a9033e2d8a3b9c4670fce4c2c0a2805500b21cbe06689628def1bdc4e580d717791bde06d80d513a51b8637086f7159e158c56946f78aca15ac56e46e18ade15cc2b48d388d6f041c14e811e8ce312242c694a8893b127435c40f78252166407b46678afe11ec075407f801e012422d82ff00fd199629e82bf0e151986365875081c71654071465b82f614a441046558aee12442ac4653871a043427c46418b32044ca1f46398dae14bc2d5949488e335b406c856d0d4a5374423443b88e210ea162c2a30589189e084811e8c33159c39a41e385e20c7405441c58442189c0f18e8706360712300c683277d17f66d6867d030a0bea2fdc56702f6036435284c48bdb11d40754169a74a05a22f5d13f21f2098c88e45e788f62df22f0c25720d5176685590b920de4284035907e8baf035c3d042eb85c20bac1738bb48b932e742b58b908b7b0b1c8de4593804e44522c4c4891dca4d222c1d09123be47f4259908e8a172ab490c84b1212513c6731921a899f420c130917c858b03649b442c385860b12265d0a904c6435a162c2c5230113267ce82c71f0513162c684890a2e3f8c40c44538b1e117c01944518a3a1f9a04fc451013a027c57d4451960a026c5d843438a2a05ec1a180d501ae2f045de8bb71786163429a87710b9e20645e2879d26a21fbc15585f902be047c27883ae868714540bd84510b1a114c2e7877106862f7422cc12d0f41114e3d4879d1afe4da41518bb488a314542e9817b17b62f045f38c0b05461dc43d0936902521e643ce8aff0f1a1e1c0b88bf5010e02744b2843b848202fa219c009262906f60dc81bd0151054e2c4830302a5107623983c50709106e2d4838508e60e3a00cc69309860062203c3710d324c721ffc6290801006600c84a2876f11d42408660876323b42fa439385e202a200cc01916210e3e00c8ab6835700640d540cb8032032a1c1c0191b0d0d8e00c8b4886bf006480d4359803230e21a8c01912f10d1600c8fbe85b3006458f42d780321072169c01926410b4600c94a485630064997427f803220ba138c0190875099e00c840684a3006440f424d803220ca119c019161d086600c84ce840300647a841f5803208020f8c0191e1107a600c8e8283bf006475d41d580321e120e9c0191ea9074600c86b6838b00643e94021803200820d6c019189d062e00c8c4c830b006440e418180324df20bfc0190bd903ae00c82d88153006416b4079803210f421f82d90b0201e2044c01908160e241c08001076e0ed41d9872b106619f416c857b00f3190c324824f1e85016e4148ab90562039202bc0510e55006e0668f3b0bad00662ec83590bc20d4400d807901d609c402b8181030a2cfc6d4801902fe008c6eb855f1d6201447518e790152079c9b9401b81d60064a6a8019004e03ac00d805b0b26015c0c08185167e36a47518eb11cf2)) (q (ReplayFast.packedGroup 6 0x2dc18082fd00ca2f1401c8bb7060629d41f880bf0b3e165c57e8bbf019614c45de86f701fa0dd46e58bb30d8e0e0485940bf86060c0417e8a7502f200cc0478039176e01945e2852508ce1f9499c83f10e9203ac17b8bb5061e1d443628bbf019614c439f80be8283119c0bc812d08a616443b98bbb0b9e021c3d482a50c4e051457e8059013a258a09dc59127e502de18082fd00722edc0328bc50a4a00cc1818a7502f20bdc5da86c3027603ac2c285810af602da09dc6c306020bdc17e8bb5061e00e45db8065178a1494019808f060629d40bc873f0c762ee4233813b177e165c9b5413b86020bf401c8bb7177200cc1818a75019614c405fcbbd07021bdc07e808b86ea42d2032c033011e0c0417e8039176e0c0c53a8179117e0d541ab80650d1a022c3a2863b17921c3c19787091772145429a852f13961bdc62886d508ce2efc5d98597053a043468b406586020bf445f8065299d023638080ea80cb0c0417e88bf006601945e4860b16c6023c01c8bb7060629d40bc82f7176a1aa404686c30dfa1b4c0758bbf0b0a16042bd8519016f2ee45de8bc108ce1e22046c30105fa0c0c53a817906aa4fd43858665177e145429a89cb0dee165c15393690f2e1ddc40c406586960234032408f85fa0c0445f834b0ee21dac3b78bc317922f14032808b011b1bf4a6c876281170d5c1aa868d0c361d142fa86d10e1101961a580eb0e821d943b18659027500ce18082fd00722edc1818a7505ee2ed416d83570ba2174c0f080651772022c019876b179206042d28bbb17820f5c72c861f07cd022e2e985d106020bf41aa851f0a4a14645de8bc5177e1ac43c2870f0a06040c26b403388ce07842c581790ee6173c04382a50c4e2bf42d385b1178200cc5dd406585fa0c0417b8bb5060629d40f0858b00722edc0bc82db00ca258c0458afd061a023442d808f016e173c23680b4816f0bf418082f7176a0c0c53a81e10ba617445db876b179206042d58bbb177e0e341cc8e54811f174c2c5830105fa0d5428f85250a322ef45e28bbf0f0a16ac36187511791023616d83570f520a940a2862700aa021c066408b83c2162c0bc85b30b6216b45e48bbb177e1dac18784610f0e146441087dd10b20b24330825880cb0fc417e830105ee2ed41818a7503c2162c01c8bb702f20b6c237808b028602344e5852701ae019457e85b30b6216b45e48bbb177e1dac1c688190fde0df41d640658ba6162c2e8830d016e023c5dd81810b522f245df876b0212019205bc1670f621eac3c687e5068e02fa046c2db06060c0417e8a7505ee2ed40f08039176e022c0a180d308de162c0bc816515fa023405b814082cb174c2c585b30b5a18cc5e48bbf17661dac1878519267e198205bc46f0ba6162c2e88179011e02345dd87ab030216a45e48bbf0ed614643f2408b88de2ed453a81e10ba6162c2e881790f3e1ea42729339102217fc57e808f177606042d48bc9177e1dac28c85ce80730b6c17e830105ee2ed41818a7502f21d2401c89630a7603ac0f0872f028a01645dc808b0b1602dc5e485b315fa0c340b381418a521ec205bc2db05fa0c0417b8bb5060629d40bc87490072258c29d80eb03c21cbc0a280591772022c2c5876b016e169c2d181f115fa2eec5df93cb028211943d887ab178a1f943c685170a3a10ec5de89cb17861ac4304832e816f0b6c17e830105ee2ed41818a7502f21d2401c89630a7603ac0f0872f0286051402c8bb9011601542c58bc1016e15142a383d51bde1d1439f8bbd096246ea05bc30105fa205c3c884688117015407580b702ca2bf42d8808b17750596075858b061a023c5dd818b0302168c5df8bc917821dac3cc88171022205415287e510b2059427387508f3315142a3848907aa37bc5de472f976a29d407581e10b161e7c99c87ab102213942ff8afd061a023c0b28bbb031606042d18bbf17922f043a884ef0a8917fe2c585a70b6616c45e08bc917760c3c39744e58f3e20443d593390f522ed453a81e10b1605e43d68bbf0c4e2bf42d385b30b622f045e48bbb0ed60c3c3a884650a8a13942e7453b85fa0c0401c8963060629d417b8bb505b60d2c2e985150a7214b429d85ff178a2efc4e582ab02d6021c6a1936900b21e645dc85298f1a11a621d80b482d71e0c0a187a30f2e21140b88afc807705ac0a1403986060c0417e8a7505ee2ed416d834b0072272c01d85d30a2a14e42ff8bc505561e840b5c129013305bc57e403b85fa0c0401c89cb0e920c0c53a82f705b60d5c075816b1e06021c01d8b63054e11a406980990ded11a65da8a7503c21e840a1851d0f3e2efc3d587ac83c304a40968afd0b4e2f0204cc30105fa0d5c0b5803b1e061d24075803913960bdc18183550e8a13841bf810307722ee43878bc50ede14a402b81e108be11a45dd8bc30132113c74b41e196c60a9c043858b14ea05e43f285cf0f561e743d6811f177e04240f08afc82d71d2407582fd060200e44e580550076030c5b182a706020bf416d830314ea2bb45de82f7176a0d2c3c181450f3e4ce43d588110f5e05ac57e47af8b160c0417b82fd176a0c340b2816702122efc2d487b317751eb62c58bb50b5a168457e812f0c4f0c340b345ff8a6614ec37b45bf86020bf40d6814117760bdc5da830d060629d409485610b7e15bc2b48bbd1782) (ReplayFast.packedGroup 6 0x1e1431c86c319be2f22032c30105ee0bf45da830314ea00e45e0812d0ad200cc22e82db177201942c78bbb08f2258c02c8241028a1e943c680c080cb0c0417e8065178a0d2c17e8301006617540d6809880cb0c0417e8bb900ca2f2417b8bb5060629d401c8bc10ad21dc401985e308ba17740bc88bf06aa0d2c35887850c721c3c3688bbf013e034c6bf930b0fce146428e8bb713960f1407284a709ad027e2f185dd09b6138425383c500060e12032c30105ee0bf45da830314ea00e45e0812d0ad200cc2f185dd06aa0c3c2c88065178a1ac43c286c30ea2214c98588131afe1514069808f890e136a032c59106020bdc17e8bb5061e0c0c53a85690ee200cc22e817906aa0b6c1a581ad15fa0194069808f10b2208432d851b08c5023e3a887530d8a1b1c3278651177e2ecc5dd8baf014e3b22032c591061e01943a886c30d8e0a545d940398e7e00e2032c57308ba05e44298859261620846bc852512c6120c5db403986020bf401c8bc50066175422e85dd0696019423f847b08e6258c5db8bbb048214942fc84050d02155441384870922202c5df838d0b2a13cc36186c50ec62f22032c74506060c0417e8a75177215cc01c8bc50ee219d401985d508ba17740bc82f7176a0d5c1a580650ec62f2418786470c42186c30f855509222efc28d86c50b2e06b49b68afd0c9e19445dd8baf014e08b2032c675187617542ee85ef0c36187c3b2855509221b9201cc675006617542ee82fd060222fc01c80650c8e187c2ad40658baa177420286350aaa12542fa403986aa00cc2f1878506020bf445f8719264900ce17e8301060629d417b8bb506aa00cc2b085b50b8215bc2b98569177a2ee45e0806517920c3c0478bc50a6a1ac407587850e1e168c36185f7177618ec5e1864f261e00e442b408f86020bdc17e806517920c0c53a80330ad22f042b78bbd06b215cc5dc85c30b6a158416d834b0b7e2bf42d380eb0a6614dc4e580b5176e2efc3628bb5061e17e43dd8241046a258c5d7809b02e1019618082fd060629d40198569178215cc5dc856f177a0d7c29985350a6e2edc5e289cb016a0aac1a5830105fa0c0c53a85691782169438987650ec61b0c32685c10bf207c40af4039905a19ea019c30306020bf453a82f7176a0d541a58039176e00cc0478065178602fc04f8bc9019603ac3a085810e8e15ec3b2870f178219345e285f901ea02dc5dd40cb86020bf404f8bc900722edc0328bc308da00cc1818a7505ee2ed416d834b0196039c297853d177e272c37b83430e261d943b186d917660a747a0816a81cf0c0417e80cb177a145404f8bc9017e00e45db8065178611b4019808f060629d40bc834b178a17e40a088210b9e1f9441e88310f5220440b28bbf01ce1d943b1864d0d8619fc19f86f481cf0c0c18082fd14ea0bdc5da8713178204b4073416586060c0417e8a7505ee2ed429886f701fa35fc86a87131781050618082fd00722edc0328bc3178a17e4065809f179202fc1818a7505ee0b6c1a58141177e14c437b80fd21aa1c4c0b3414186020bf41a5859926b62bf2065c30105fa027c5e48039176e01945e1846d00660d2c065853502ca14dc5df8bc50e26272c2fc87650ec6193436187b50ed208d42ca8baf0cd22eea04fc30105fa01945e1803300722edc0a080eb013e14d45e285f90301027e019814101d6145405f830105fa00e45db8065178611b4047830314ea0bdc5da82db069607845e285f90e7e027c2cb8bbf0a621bdc07e90d483e31df433d409f82f20d5c1a5882105521efc41889630cf6208c326864f175e2eec04f92db1b7a08b20f0c51502f214bc29e8bbf0dee165c01dc5cf0f5200ea05fc30105fa00e45db8065178611b4019808f060629d417b8bb505b60d5c1a585f7017e1cfc3a4876501d62f2430885350a2a05e4297853d177e1bdc2cb88210b9e4bb43df88310f5201544b1867b1046050c066864f0252027a0a0c033011e0c0417e8039176e0c0c53a82f7176a0b6c1ab85850b0215ec5dc8bbd1782147c0a0418186020bf401c8bb700ca2f0c23680330b02032c0758bbf0a6e165c3628769139502fe18082fd007201945e18033011e02fc2bd80eb0a2a19342fb830105fa2edc236830314ea05e41a5873f174e19ec37e852f10621d8c5df88210b2e2f2205fc0bf0bee019401c830105fa0bdc18182db06962f0407a816502ce14f45d340f58c9a0c0417e8039176e01945e1846d0066023c1818a7505ee2ed416d835701d616142c08bb9177a0dd428f8141179219a45d780f51a3e20c20b3cbbd176a29d45e0812d176e2f0c23689cb06862efc29782d51789059618082fd00722edc0328bc308da00cc1818a7505ee0b6c1a580cb02c902fe18082fd007200cc45f80be82cb2efc29b8343139502fe1a5873f0c0231445d386d10ec502de5de851f08da05e42c788210b9e20c43d48de1274e35fc5b18963006e1bda032c03306020bf401c80b7179202fc32c865d00ca0c0417e8bbd17762edc45f834b0e7e18ec3b18bb9070217d41ba86dd177e0e641c6927c80cb0c0417e8039176e02dc5e48033017e19745dd84610cb201945e28525011e0c0c53a8179117e0d2c2c080cb01d62efc29b89cb0b2a1cfc40c87630bea203436186df0ca62eca05fc34b0e7e1d9205bc30105fa1edc019874901d6))) (q (q (ReplayFast.packedGroup 6 0x134133429f85e20d4214dc46b06b50a2e2ca851d02f611841c687e5101613d2120c0d505ce1bc46188142847b168c23980ea846b14e4385422d8b520e3a0f8c015020729b49fc87a7275e14ac2bf85a9083a03aa07ac2d90be9016e0d1836b079a00549fc810300b6010c23f800d012e019c07a41e18d2e1294251854909fa03aa0e1c40b225106b62a6871d01d61204335418180a609420b5d1e904c64a820b4d45f01f5059e618814682cb0cb49ad415f84a60abc054414585c204a4084943e8283035c2b78d4f028504663ab86230cd9038e23080e2817b1dac16e933a812702f4049831502d1045e3a887db051503d612380cc81cf168c22b40e58d26505a065c32b0ec5030625f83810182176c2e88397282e1a5c28840c1a81e128205fc3e900020e2205ac433049900f61b8836b01a6137401e9187231212c446a826522e500f60698153017e0dac1b884dd018212cc44b88d5016a0994440803d06da45d2062c31b03bd00f6002803d0336456a01ec03d11de0e948ad81c322f5030605f836b06e2034c26e836d000a459c8ca91a7033612bc44b80b5110200f447783a5184a46b205fc36b06e2034c26e80bf0182469c25784cf11a9030613484b311a902fe1b5837109ba41f48c39189017709a425888d4816f0dc41b78fdd11d222cc44d812922d502d606a80d711a902ce34984c71d49027e177883e8137166c04cc461104102560bc8575182e10ba047c2530c1a3d0a032c51f06ea4d1a01dc6091e9900e6358870e80670c0417e830306aa29d401985e30072026418082fd006600ec4b18483176e00e45de847f17720dd42428bc30ee211e41a582db06aa0bdc5da830314ea023c2b785d508ba17740bc80650b9e20643d48807028635fc25b81290f062f042438afd012a155c2ac871907d5019618082fd006600ec4b184791776120c5db848517860c0c53a8039177a15bc2ea845d02f20bdc5da88bf06aa0b6c1a5859b0b2a163c2ce8bc9177e2f0457e87130c7236dc3b28763178a2ecc32686c3053e17e4184815f261220d411a930b175e050c04d8782807700e401982fd06020c0c53a82f7176a22fc1aa82db0696027c01d85bb00ca2edc23d847509022ee45dd8bc300b235e42cd85950b1e09043d28bc9177e2f043c687130c7229346db8bc5010e2ecc14f878306124b92032c34b05b60d5418182fd06020bdc5da80330072027c01d8a75177a15bc032878302861e8c3d293510ff202d45e180b7177611cc05940b78066175417e8301117e0d541a5859b0b2a163c2ce8bc9177e2f0457e87130c723b243b18bc517661b0c14f815e816b0b6c181830105fa29d401c8bbd0ade0bdc019809f06962ed4032878302861e943fc847d01672ee402c883880cb0d2c16d835506060bf418082f7176a00cc01c809f0076175422e85dd14ea05e445f808700ca2eec2cd85950b1e2f245df8bc10e2618e46db8765178a2ecc326829f061202cc5e1847d0822156a059c2410bf24c22032c47308ee2ee45e1805910a235e201dca75011e2ef42b785d508ba05e403280b317861dc401d40b3816629d45de856f08ba120423e8bb71772020c1ba805925da4ff46d2406594ea023c53a8bbd0ade11740bc80b517861dc440d85cf0f1a1ea421d8065028502d60598bbd14ea120423e8bb707022ee4041837500b23daa04fc35514ea178c04cc0d3024e1bda047cbbd0bc622fc2db851f0a42148c28b8bb7178a272c5df847b08ea120c240863917722eec4b18bc317920c3c327808f1af2034c652408f8f3e1e9499c882d261e4e9c36185f70e1900e6019830306020bf453a817905ee2ed41aa82db00722f0c240848508fa2edc4b18bb9011e171c29285190a4e2f145df89cb0d620c2c09e944117662d8c0698309047a0a6c98d408f86060c0417e8a75006600e45e1847d177215cc23b8bbb090a258c2408bb70baa11740bc82db011e034c6bc87a50f521e3404c85cf0f0e166c2c78bbf17922f04389865481330c0c18082fd14ea00cc01c8bc308fa2ee4242896300b211741a380c0811f0c0c18082fd14ea00cc01c8bc308fa2ee42b9848512c6016423b8bbb09022edc2f1845d0bba0bdc5da82db0696023c3fe80990fea0dcc1d683fd071a2f045df8491002a01ea04cc34b05b60bf418082f7176a0c0c53a803308ba00e45e1848512c611f45dc80590ae6178c2408bb7011e11dc5dd85dd02f22cf426c86b1178a1dbc2e787870b1e2efc2488bc0811f1ea43c88145017601960438782807300cc22e830306020bf453a817905ee2ed43b88039178215a4032847b08e62edc5dd858f011e2efc3c38519071a1ea440c8d7f0fde034c1d683af06e617e459e86b11789023e18082fd00722f04019806508e62eec2c7847b176e11fc4b182f7176a0c0c53a812d0ad21dc42f185d508ba17740bc834b013235fc069809f178a14942fc88210fca20c440893a70c9a193c5e487650e76023c2a2409f86020bdc17e8bb5060629d401c8bc1013235fc069803300ca11cc5dd858f08fe258c2b487710bc611742ee8179117e0d5416d834b0d621e1431c84db0d861b4c5e48493061e193c08b80c526da04644e5409986020bf401c8bc1006601942398bbb0b1e11ec5db830314ea15a43b885e308ba05e417b8bb5117e0d541a5879f26164ce43f38525178a) (ReplayFast.packedGroup 6 0x173a15fc52305890196233856b00c9059e3b583172709056e3b5933a828f0ae43598708827714f415f870c8273142c2789236806704e40198695299d00ce09c86c302b6533c34786970da61b4436a832f0c7618f409d868d0c9a10ec1a582db06aa0bdc18187490e1e174c28a85350a7203f41c0842f0066051c0b380db01b2266a0b3c297083a095c678816719f11076663816719750a5e85190a5095a427a0a3c3e3051a036c14b814702cf0dd484f90b1215e098c796949a828f15bc0a38beb144e330402e81670555051e2b78597083a2f2c655805d061e4c140a3441d8ade08dc429885526161e5c0a3845d00ba273a14bc0db08a6107450e8297196d114e5188ccb19fe0a8c155810d0612095c3eb8792883b15bc06d876b0b2e10745e689ff195a0a8c1878779261e4db40a2897310a61184591930b198602740a3805503ed10763b5856f01b608dc3e3885310aa216498587970136117451489d1141a3a4c2ac822f1afe30ba146c28d083a2b5c4ca8aa901b20a5a146cacd154e2ad41468992883b15ac2338375083626945598ac501b2095c84f441b8ed6165c9b6830f06262a92019c3e306060bdc16d803308a6107420d8c8313f2318463c805d08ba509441c445398fa2a6c4f98c730ad6017406b88392626051a217c64d085e1164648442f8c9a10bc5558adb15c2266455d828d853208dc189810d04ae21543ec828c885f1934229846501aa118c217446582f2287c5208a2b1422119c3b585970ae60c3c9b644638c9a03542318d3d052e3312231c0d5054615cc02e81470f461e5c15588451e8205c4592445397f634dc51d857300ba0a8c06a8d42883b2a8c54a8a930ed6165c20e8452883715bc3b58597083a4c3c429885526161e5c20d80d708ba051c02e8c56883727bc4f6805d0835117606b82aa88b327c463d8a9918b6325c638817b0ae60c4c228c76b0b2e1142229c56b08a3119c9b6443b8e96176c219c429034910be5e7829718050baea5c8236852f08dca5c82aa84d7423c8668263214508de189875482af27d409689ea827f1e5c155413b86ae0d7409f413982721c2435494ce82730d741aa8297057e0ae415e82b30d1a18bc31d863d0c9a17d40cb86a919a21c1c2ed85150a5e14d43a5813907021c4434c871502ae04ec175826b18de2dd463c8c831942318464b8c9d05be0c2411b84670aca0dd42c684891dca1fa2135c42f04d633046658ce719b6282c2018ce2885f2e545d58ba117162ea44e4840388ce0dd406c858884d708dc0c4840304d6342467a8d151a1a33fc244837523bd09ae12b8e71239e475c13584b301a603540a98ae08807289c5188a1b1482095c1ba91ce85d705ec50589f91392286c0c482571cdd04ee175813b080610bc21986cb1d1e3d4a219c17b138a280c503818909123a02217c2e50b2e1dac21782370f8e10cc6598cad195e27ec233837501b24d22219c76b061e2d746f8442f8ed610bc3a9885910b6333c1178433087615942b58b9e88772e4c2b18b8e88671dac410809b08ce2e347498b66885f0c3c1898b768807165c3b5841d0ea62164217840316e62dc42b28467104110be0bd85c50b9a27a44f789f106ea10ba201c2370b2e10743a9885b0ed6333c16f840313d51076187831318a5100e2cb876b0ea6215442d8797199e047c16f810d18a504ee3b5813b046e100c64c8c7d13e631a42c8856508ce05ec18782df0fd104ee3b58b7b172217244e38ba30626119c0bd813a88070b9411b8189080632c466e8a05061e16440bd80bc88071dac18984031a1633e450985910aca119c0bd87e88807095c8e791d726964752175c76b05d632ec6398d21144233c45c3817b01b208dc0c4826a85d71dac2cb82eb18aa318c5b789ed06260b7c11b817b26750bae1758b7f16f22e142198b8885d70b9411b8189083a0bac65c8403143d107665e8a23080705ec3e342eb8b2e12248ff8e810d9632ac18780bc82af114c0ab86e10806107437b82eb02f210ec4ea8c0508b22f6221dc76b0b2e10ec23384511032274c3cb936888a72f4c5e48c0f18122fcc5f08beb1806095c24483752491055e0ab841d97962f8c5db8be517aa10cc5f341578ed6055c4ea8bfb17de30145df817b0ad6119c2c893ab0589055e3b585970876119c0ab80d3083a1146233876b06ea15ac21789cd17a205ec9a4442f8b2e1dac18986cb1de64db20abc15700aa10ba21dcbed17e22f345eb8bb908671224365825724d110be2cb876b08ce106c20ecbcf13a62ff418986cb02f615949b6441b88ce0f8c41c856b2619100e53b8a7d14f603f454486e1150229fc189846707c61dac2cb86cb26d90ff620180ea870f334438384bd070d0fa634893ea87af1d1435c93b90d8106d6348861d03690f361f3835926e9086621a93fe80af015c0288219087236b215ac2f1162e05d415a43c580a2094215ac2b50151037e13080de875f17bc35e43ad88720faa1c7c69903d10d7e20d839a86b71d841498f2a8107020c0a9864886a31a641b89314868f009c73a4343a0260cfe0119108865b008c81943158bc64d0a02dc1c100b5029e2d383150ab2058402880a70af20faa18ac5a728b10c3600182d98a0a0b5625384a305934dd4a4585a30aee4e6c07542ab853a043408e42a98c423102153c31d03bd0a960bd845084cf)) (q (ReplayFast.packedGroup 6 0x244c47a891b11b623fc48a88850eda119c2fd40b78016001400480ef016e4c3c2178853106e02ec6b688f308ce23f205dc8cf08ce234205bc307061e0c640ef84968147002c002800911de23dc48681d908ce1e2a01bc25301061a3415e80330a6a1c3405d80370ba215dc05182bd0e1a37045c180b681df16442cf88b2816f0af438681eb03ca06a40fa81df031a02da051c2530d1a0af429a870d014200dc1b885f306da344c37540a18db2197c0d3407b838a082a01bc2bd04a61a34041863f0a6a0db41b594150e1a02ec09e869d06e2002c002803301d601ec06980f9006e1d7c2c5863f06e217cc1b7861b0c9a0af4077812b05b60bcc3928161014223f444988fb11ce04b435740a186e20dbc0b086c308ce028c36d819f0056028419b80f70aca0504410884b0e6a233418b891a81ef23a418789148147119c1b8836f02c2045c3b6857101461cd419a8331108e212c41093270282235c07b826e82830dc41b5836d06de3ff41d18068822f246c47088d911d60c4c14c8257022d04ae12980a9044e04aa051c5710146219c44780590fd5028e17187351082211c99c9327261e236c05188e282571d7c2f98e690b520a4c37540a18256222c44d889f113222841748565014104ae2338573025601643f5891112361464217412b90e221b443982ef014103be2f983b11122017402c886881770bfc5c180a881070dc41b585f306da00141b782530d1a186c01986750c9202ec09586bf0afe14d4a0a84d90106107c0778073008104ae15e800506d617cc1b7832f0e121c3c199804106b6176c0a580a900e60c1205dc2bd000a06741f8836b0be60db41b781a90dda2c5c05482db05ea020c35f832f0e1e0ccc02085db0a2a052c02a86b5062a02ec43e88cf1122530447740bb800a002c08085f30d7e0dac1b6812b028202ec81b837106da12bc95083a5258502ee25980ba8283235444b80d5110102ee1b8836b0c06478405d928682570dac1b6836f02563f14856943d215504ae095837106da0dbc0a090bb2196431c7e68ecf084e24020a0c37106da0dbc1d283a91c0a42dc85c84ad07ba225c4858541012904ae1b5836d216242fc1d290d281070dc4005836b000a00241b7857f0a6a136420f80f9006e01f202ec8910fd623ca01ec5f31e561c22019c03305ee00f415e8253162e02a201ec03305ee06941598383034500ce01e818900661d0c0754033831200cc1b5863b06e200f40b7812b0e6e4a440c4803d00ba00cc002836d06d60f4c02182550e6e06543868f1f0ebe10741b8816f010618ec31e81470be2069419183250ce6168c0a088cb11ae22f447d88c7121222cc48a823105ca0a84233856b0a3e1f220cac03d00ba4b820c4c03d00ba4b84387416f8d62160426b412b807a0174970870f025600f43a180eb0e6e1d143468033028e020c02e863d02de00140ce83710be20dbc386875f03120e0c33985a31fba23ec1ba8908831300f40d2805d857a094c214870d083a1a34113805d034d05be0b78195031223541ba88d0832b23141ba88c282df22ec1ba88b882a71d643ad870d06ba1a320a0c37106d60db41b78ffd074a01a207bc8d711d2095c46f4083807a020c219803306da0dac01e83d3028e233c472808311ba095c16e86b111de03dc15e8253083a2e0434640f78d3a0db41b583d3119e237414c83710be600142f8836f033622dc31d863d0e860ec446080eb0312162c8e78e6f04da47548e98e7109564c9c1fa408380660db41b5803d07a6051c46788e505ba0acca31870f00721b6436d88ef11ea23c4187851700ba020c07b812b8492068a07bc033028e233c02e88b705421b6c47886d911ea165c34e86c30d1a18f432688c1261e0a140c4885301a61f42041c36d06d60f4c45b88f50ed617c443e80d90f2a21a412a8f1f1e92107411587430ce6113c075405d8566094c149841c807b00cc0058147000a14bc29a853d0a72065401e87050332017447888ef10fa23940bd82a301b203dc0418253033e1a3420e88c90c7a19341838327118223d41178597017903de43e88f101ee237202ec03d00ba05ba07bc10d0bc1020e382808280bb066401e8705028e00cc0058005032a14e429e85350a5e14542e985db06e20db400485f106de094c346841d0c7618f439b8555044e069c19383250ce60c540a986b501ee231444b81d911ee242402e812b1f0503de07b88fb11f221fc45688c31126239c09682a302120b7c0a040f786e20dac1b7846706ea3ff4459890f118e23a448a889b0ed603da0ccc03d0a7214d42e985db0066051c1b8836b06de233c46a863b0e6e23442aa83751ffa235a0b7c705034a020e0d182490646107201ec03d0e120af4970403d828e00cc0058005032a176c00485f10df61bfc0b786d9007a18f431d830327b61d2c0418d010eae3c7a01ec5db0c7a00140ce85d3007a10ec0d2403d86e20dbc1a5873f0aaa00f20b7c5db0c7a00140ce85d306e20dbc0cc874b0aaa0d2c181803d82de02dc01e812f04fa0dc41b5836d06de17ac17e85d917f209aa17ec26104d2448213ec36d09960984134802724a900f61b8836b06da00f47bd85d8833317cc795873f070610ec0d141478066001417e82b90d66051c31e843b033209f221dc5f304a61a341ad80a8885f1dac9b6441d8e8a02a2162c76b0b36) (q (ReplayFast.packedGroup 6 0x2ec3b58077190231dc64d859700c901de3b580d7095203f404f87eb108e20dc4038559097612e403b812b07f2165c152407798fe122463e4063895202ec0be80631eae05bc3b5859700ee2a545508a93131a2a4423382e327aa0a9203bc76b00ee05ec06c811f15aa019456540778ed612a405d89951326268c23383751ada3bdc60b406382fa12a407e80630d9605bc32e8361073203cc2aa813d00ee26744c28db1132101de08680d920de13ac839406395522a9c4c78ab102962a3a015c2bd007a00cc12984a90d7e1a3c38685d30bb6379c09d869307d218fc1c0868d0c3600ac18380a905fe018c0d38e9301e6155407740638952094c18380a905fe03f41ce85d30ec6077c31f868d033e018c208807b00ee036c06b89db062e27e203bc16f061e0c5c5454063860e0a1c254825301520bfc07e81f50ba61d8c0ef85db0c7e0e042aa806321b201dc0b7813d061e03644c8407781b6035c0ab4063a2d245fc9c7908480570af401e803304a612a435f868f0e1a174c2ed8de702761a4c1f4863f0d1a186c0318559073a3d5c01582ff02aa4ec40ff8975016e01da015c03304a600f425486bf0d1e0af46f3806307d204ec31f868d0c9a00aa077c135028d02de35a820a805712a407e802b21b101de30d8315033e19ca015c4a9017600ac03b80db01ae03bc4f94077895202ec0b7817d0b2e03e498788550f2e04fc2338a9501b22652038c07100ee0102031c2bd007a00cc12984a90d7e1a3c38685d30bb6379c09d869307d218fc1c0868d0c36018c3b1865d069603cc2aa8135057a1c342ed85d30aaa04ec0a380b702a9051e25480fd028204f406c899d132a2c6c4c9413d952a2a7458d8a92826b12a409a80fd0282036c06b813c828342cc86790a720ee01ac842413d93de27d458d89ec81e715641f340638ba6176c129863f09520e04346855900c501ee86080251fa1018e326819901e601ec031815d028e0502031c13d00c616446b6884f261d04f60a0811f193a04f463c4141948e289c09ec48906ea4a3203dc19901e601ec09e8a4b1942052c697413d80c635b4420884726721e5c98782bf02d901ee0cc815d1af500f6129863f006e1a3432682bd00660cbc384870f027a1b0c2ed85d30a5e0e0462886950d2e1b4436a8559007a0bfc054830700f605040ccc5630ada15ac6a0414181e605040ae80631ada06564208189a6721d3a0b6c5971485018e0b689f313ea27b4244806301dd05b60bd816d0b72119c9878c7318aa31d442a8489021a13da0b6c76b01f24db42c88c9882bb057498788550f2e05b40bd82bf085e119c63b416d948a020c5248a250912018c07c415d8b22165c6b84141828235ec5278147995234cc6bb817b080505063b6814113f2328464e8c7918c205ec233810d0ce105066b686a5108e1e5c15f8a471496289c2448375251503ce0798c831462047c6a440f381e6320469f8a2f19920bac15f40f381e631fc516811f857e3abc6b640f38b224c3c4298855106e1e5c3998d6d067231f44f78c57021a047a03dc2ff01520c1c326807b1a7234f469d8c7b0ace164498782e90147213c399407b85fe02a4183864d00f603cc051807102a903ce0798d651ac2359c51d876d0b2205ec9b640f381e635ac6b78a4119b6325c2c6876d02f60a64086815c81e7165c07c930f02f60cf44298dd9147d01ee2b285711ad100f6129868d0c7e176c2e985590702193437080fd00f603cc0ef831f060e00f40a08143959e2b6c5708451158d05060b7817d0b2e03e498788550f2e04fc2338aa9132a1adc52f413f93260afc54940f381fa03cc1f1816f02fa0a3420d8a9508ce2a4a079c13f13322b3c56d8ae1158e05ec228407b81fa094c31f838100f60c1c0ef80f3027f04fc184830f19b504fe6848313195d03ce18381a7041a02a40fe81e502720b0c0e4407b84a6176c2e985590d1a01ec05b8f411e7503be4f789ed08a227e205bcb81046501ee0bc80fd0c7e1b8412983810ba6193407b80ef02820104007801300f63d04179816d01e61b8c0a3859701f24c3c3ed80b681df18fc12985d30c9a03bc07b839d0082003c009858300f63d04179816d025e036c57a80250bb103de000804081df065407782e701b606240a18597260903be09f80ef01ee27ba09fc179027e03e46508ca912e216343b682ef0535062608b82e701b60624527413f88ce04fa0cac195193631744f982ef053a175a0cac11705ce036c522818985461e820beca9b15a22b944cd814b159105be56b89a5159a2a8c578814b86ea11c20a0c0bb0282052c5678adb15c2028c07c414b817605bc6b28c9114760bbc0a5416f82821164173814702970a8c06a87a0828f29044978a1f08de03e20a0c17d02f2251209fcc7912d611ac07c412b953627cc63980d70115045e35280db0d5d03e62cb842e81ef0bbc06b86af02861a943d18c7d027e315a077cc81145e34fc56a8cc9021a090205dc0bb01de15b42b78ad481df02ec56785751a7502ee2b585710ae62b7a05bc0a3168a1d3466240a388ce11ac4bd4083945e119c512403d82ee05ec1f189b6806f094c346864d057a00cc1b785f306e2020c31f80370d7e0cbc384870f066602842ed85d30a2a14bc01e8557000a002c07f8e0d0d86001400580ff0be61afc1b8836b0dc2370405183e3016e) (ReplayFast.packedGroup 6 0xaf401986fb0d7e0fa432486930106019c038808b013e27cc5108a451ada15b4420884b26720334749806f13c6026452140cd8ed619cc51a82270452026c0bb81711371027e34e808b0c36192428a85d30bb6193404f8c07193634ac17280d9019a19cc6a9819f19c203542b185591ae1035618984610b360a8c0bd876b01360b149b687d50f3a09bc144811c819b0a8c172817b0ed63a4c6238317017b08bc1a4879b057d027e0bd876b0a2a15b408f8bbf18e60bb405e884110964ce404d8c871d2601bc60c8c9901330c5c2c88752811735dc64e811f148d01c601982bd006e00ac129868d007a14bc29a853d0a721bec03385d307d21afc041839d0d261a7428a85db0c9a1bb433a80711d26067c113822901520b6c04580b7019a035404c8d331af632a46af855501b216541ea80db055502660bd876d0ada02f408f809f1096323c2ca809881ab318408f8cec819b02a416d85970176033406a8c5f013a334c67280d90546155408e83d501b71e4c3ff806281ab1dac0bd856d017a047c425809b18b1033665f811f18a902ee3658313053a043404a87db051d02de05b80bb13fa289404a884f017902ee2cb80bb108202f45048a49012a155442b83d51002018c51b40bd8ada1cd205dc59726721ffc04a8a01140e0e34230855507aa10c205bca4b149e027c51c85550ada1cd42ca838d08c20f5442087ff086102563658236811702a416d8563091201dc045876b012a28945048a370d960e349514095813a025463b828b19190276084810d02e22ca2045cced1952293c086809480ef12242b181a9013901c630d86490a2a174c32681a91cd2069c03780710ac6122403b808b013b186404e884a813f31e408f8a26813b1db42c68f3d254a4b1441083a70c0d022e2448563011631dc65489f70ed605ec04f836901fa30d404e409f983e2f1c0ee809f18d9022e03b84890ac6022c14a831b064a077405b817b01b20a8c04a84b90212201c5b08b13045e059a05bc9e71432027e0e3923a813b131486583a72171025606c82a30972048408e408b8912158c4ec8c1517d205ec06c82a30ed6131425c846f1012259c3ce884516160c9404e817080ef0b6c054831b00ee022c17282dd17bd022e03b8bc705be31b203bc2ed05d20b8c5da407180e201dc17682e9178101de60682e5193d01c61438071184231245248d7b181a327c18b822f02f60a8c3b587df270a1f2c993821104de071c12e40718a2a1db42b68735108220dc99c87cb00e231d44fa8c1b19422f040bd8317045e165c3f3821508de021c4b7831508260332038c11f13ca292c18b80b680cf094c34685d307d21afc04186930c3619242ed864d00ce067c734806f00e201ec03b8bfd147a324c6b58c3f02f60a8c2cb8317045e056a03dc07b18020b9464a407b85da0ba45de407780f605ec03b407b948201ec51f40778d3a022c6018d6f192e31143b68619054608bc4268077199d022e2c682530d1a193403d8c01192a310c1518317045e02f43c78d0680f71634129869d0d1a193430c884126721d4c03bc307052901c66b28bfb1922359c51d8c3d1ac20bb40bd82a3062e08bc2c8815a80df174c2ed8c2680cf094c346861b0c923d040d38e9300e20334037806700e6003407e80d080e303dc020800f002a30a420f4063871a1184218405982120434592403d857a0162015c03704a61a3415e803d0056145402cc4291a221c3201ec2bd00763444199402b84a618fc01b868d057a00cc01e869d005601dc35f83e90d1e1a4c3868de70bb6174c09d807100c603f405d8059192a31ec4f88c7119222a643b682ef0e6a05ec233884b1042165c2ca8c970cba321202cc2530c7e1a3403d808300b2290451f8a1f133228ec515876b0b2e119c04a405984a618fc05d868d0c9a022c16e809f1a76348c6b78adf1aca119c3b5830f0d96165c06a92ed19b2051402a8059033e2d444c08e69013a033204fc2dd05461cd4420884726721e5c04f8adb01aa4da204fc09f15c20c3c05bc5970ea5027e06a86f109de4342045c0bb1576342467b8d031a0e33bc173876b0b2e1cd423388370549020e32f8f57034d01ee31f83810c36193403d865d06c23d5c07985550282020c06a8aab14c62aec6d88adc810726dc5088a031b6228f203dc63f00f626642328a3a80f718fc05d817b00f6035486c407b95c2050c1878aba80ef1aac6284063857a01da015c03d0d3a094c31f868d0c360af401984a90d7e0e041f4868f0d2604ec3868de70bb6174c015807100c601de06282a7034d01c617f807102a9018e25480fd0176018c03b807b010628345178117025a1564516408380ee12a407e80bb00f6036c17382a3023e33f43d0812d0ab2350203dc0db00f6047c041808b1a55020e06d81790106434424485591a59020e233809e80f7036c0bc807b01062894522809f86ea38049a384e9215d01ee06d81790eda027c3f588470ab2201c25d837507f228842628a2280ef05e425480bb00ee27bc4fb89ed13e61db404f846706ea211c4258821100e13a425a4077895202ec07e80d700ee03bc03d80b70d5e31a40968559193103be6418c6519020d843578129163102de25480fd00f6027c3578847100e156425d84b9025e0dd424483611a5d01ee6548c7706c23d5c1ba8b1d20d901de06b81790952))))) (q (q (q (ReplayFast.packedGroup 6 0x22c447c8911120e23c448981770b3e019202ec3e900860be4020824f0d221cdc35c82b9001201d4049820b00aa02a418386090d121a0c31f870125ee0dc41b6861d0d3a1ca439292cd0b4a0fcc9c58767011a52242b0857d01a6017404e88b111f22444483890302ee1674032c76d00c9027602e8519013a221c0bb80bc813b1fac47588e1116a0b84094864081271a4430e80f480831a4439b83e90d720ae4021800900ea0dac1b7861d0c86010407481f50236185423d841f0af24d8c19081b480eb0be430e81f301520b343928021293d010639b861d0c861a4435c870125ee0dac1b7804307d20ae406680410c2a0f3c03a8233083e17442bc945480eb1a4439b86b90c3a190c1b8836d07d20ae40218701008218541e780a11aaa17dc00282f90d3a0d3c105805500ea0b5c01f858b016e1d742d185a70e4a0a7c18e82850126034c3f5890b122e2444438851701a9010602187370c3a190c6aa86910d721c042fb837106da00141f482b90d3a183c0bf824b2652015420b807505ae0284020858b016e1d742d1809d0b4e0a1439280d3063a017404987eb1216245c438851f01ab15bc3df4093910e22744448895113222340898092819b1cdc30e864305f2035409280cc81ab08cc10182d70c62168c05b40cd8c3a002417c820b26520d3c12186150cda18dc3ad8f39273d00861958020811b023434640bd912e227c44c8891112a1db42b6872d0b2a118460b40b1836a15e42d385568087010c30e87370d2202c43928e35036902c60b280438d221cdc35c861d0c8a0fa415c804301621c9419386d9052902c6178831b0706057c0d140a18a5e02840da86d7271502862bc85a101d5010e1f486910e6e1ae415c8eeb0c3a1914a3380a10146010a050c3710c3a1cdc34880bd019a1c940508009016202ac12381e2819b0dbc2bc83710b4a155a05ec009036a520c1f982f1064202c405582470151028e1b8836d0a1e14bca4b86d70369010e775861d0e6e191423e86910d72028c02192f70d061c04a2a857901d5010e775861d0e6e191423e869107d2010c129868d056a069c32f872480871a4439b86b91dd61874322847d28ce0db41b580bb000a010a05dc53907a5010e021804503ee14f416b40a39dd6187439b864508fa1a4435c83e9057202ec2e980a30dd61c3205dc61d0e6e191434886b90c16069205bc1b529061d741c940a38ba6054a050c5790b464cda04fd1372282109c7f3409d8c3a1cdc34885d5013a1694392829f05e209cc5fb81f300121914343868b189502762e981b529061d6414f94630d1606ec30a409b8b46153421a80ea81330a4c14880a8812b003c06e408b8c52154c1f3408388160bec299838880e3102c6d6872b00e101ee001822d073901de028824c80e71a5c2534071a7420d4c23a81aa80df4ddc029861f043219f43958dad01124f042bb834480cf0db4085800c80c707541c4405981560ca4056403d86e21a5c6284037800e000400c4033a20243cc1329066805700cc3768675057a094c346864d006e00ac01e85db0ba6145429785350a7a14e403387090d86028403780630b2e0e7403880731d26067c11382291e56144c34b817100ee01645018a33143e26dc04a838d0226215440684f880b302ec02c8ccd19720e3489c407781520b6c03d811f0d4a01dc05b407b8ada0b6c2cb807b01464c3a03dc319062605c458a4071807a14e415e870900de018c361853d0a6a14542e980710b2e1934749819f044e08a403d8313012a02ec42a89f70fb20a64147811302e2270203dccd91412317c6698cbf013a0a8c06c838d023a13e4405879280c70af4384806f01421b0c01e85390a7a14d428a85d30c9a018c5278d33195235bc0388e931abe16541c6807b0f261ffc40580e30ca613e40438ced02120c8c0b88b6080f703641558aee80c70af4384806f014200f429c853d0a6a14bc28a876d00c6290451389f90ada1a946b6884b00e63a4c1cc8a390b2a0e342308f0f1041018e15e870900de00f429a808b00f601c401e85390a6a028469286c30a2a174c2ed864d1d2635342ca80831ad6314438b819f0d2e336c2aa865307aa203c4008062810711842ca876d0ace020a045c76d057a1c24050803d0a7215b408f8bc918f20bb40398e93191e165423080839bb20a92039c2bd0e1201c604181a680df028401e853d0a6a14bc037808b1acd01be361803d0a7214f429a852f0a2a174c326806f00e2359464d807306260c5c04c4073980e193404d807316a9026e15182e501b205ec3b5859f261e215442d8797199e047411781070133311c0cf8ce080e71dac0398329188d01ce1518c0705ca05ec05e40718c9a00f428a852f0a6a14f429c806f02f61dac361807100e6026403d8bfb192208bc15181890fbd026601e852f0a6a01c4361864d0ada047c5df82ed032a1cca041c6d518a101ce0bd876b0c9a01cc2b6811f18e630647498c870b3611849b6407382f61dac326807b17f632446908c3d05463a4c6a5859b08c24c44217885b0ae215d46678d3715b608e44bf8073045207da038c313062e01c408f8cd7033e30f2038cc5d033e3062037c76b147627cc5108a451ada15b4420884b267201bc19a83170136278c7498a3480df1b0c3a7406784a61a3401b803d0a7214f429a852f0a2a174c015861b0c9a) (ReplayFast.packedGroup 6 0xe0423993fe8117053425f808b0bda0e120a6c40907f9026e799809b03d9049e050861f02ce049c1f541479e6607b4093c4350169045e07584c10e861ae2086c61f0112102c10c83590cfa0f9c000839705f5041e2d085a907cd03d602883ac81e710541e38015070903a63498c5081b3130c00240d58d32060a048c699083212fc2a5941680ef1a5c0f4403b8076024421f80770de640e4065c02322590276a5590ee807700ec54384e3013a123a051cb3921d5027621f86250a7e0f9c1f8843f186d013601190fa807710fc01d839b0c4a0f9c1d083f106f2028a022d02b0046447a01dc013013a09340268091150e16842ac857b07ca014c312803b0c861924343820a80770244126809d150e16842ac857b07ca1894324862506de17d4048824d013a2a1c2d085590afa055406c857705f204040f283550076013421f839b0a5a189403b869b0dba049c339804503520634a3d403b8122093404e8a870b4215642bd85770bba10fc1cd852d07ca014c026862506de190c3248687041600ec1eb40a3813a028a05ac54f0219028e0518091087e189405a83e7150e16840798577011244a205ac1c3014701dc04e80a30816045a051c09d012210fc31283e7150e1684079857701124a3a04ec091087e18941cd8a870a5a141428080a107ce152404e80ea8143103c20280ea813b12043374091820e027421f839b150e14b427183a127821fec06c80a10c4a0dbc38b80b513064d5c0a683e707e211ec065840f0816054407580e9014616ac31d863f01220c74167801306aa0bc4652829502ca051c06a80f523c6459c8eb806b220103d607a81e71ede35f47d040f581ea0de485840d586f203520a3c14702d205b40f38fb70c0a3ec20b4c48b293612c425681e71ed50596084848b15f248620a6c43f07362a1c29686250aa206b206cc0070499028621f80a10c4a0e6c1f3854d0aa22a1c29680eb01160edc28640a1814210fc0aa86250ff60e6c54382010a5a11ec06581650ba203a405185ab02d21a1c31d8091056e078a050c155087e028406c80ff02021b2417a8303029a06641cd820108f602443ad80ea833310fc364862507ce15441cd83bd01d5036621f862528ae0e6c54380cb01160f9c1e685770766041c26b40cb87360dfc06c40a182aa032c21f86250736028410c837f079902860aa80cb087e2a1c1cd862501b2022c1f383cd0aa2028206cc39b28ae080406c857f0a0216ac0da84d682ab000412640cb887e189407f81010d92099c0aa8e2f0b0e0f9a04ec43f0c4a18dc3008683013a066406580b50e22190c202840f07360efc0754199887e18041b78a870dba314204ec625013a2a1a03fc0c300fd0656028840b010619f41c48e6500ae136a0c8c30b056608d41ce41898d221cec35d40d581aa4a2a049c09324d905fe8e9916123ea01ac87c417d951a14cc0754097850e2af2022c001008a00fc04b82471e0505ee256902e82f3003c0b7417585e209ca052c637014a186c651414f829e40f20b8c1bd034505be1b783aa82db17bc0ba81a5034e05b48e28e87043a4e040de81fd0e7e19120b6d1d5034e08340e782c722c5059ea4283ed02cb103c075415d888a03aa0adcf5923a1055e01390da82a70ed4557414f804644c20a5c44301d5051e0a3814b17fe1a94609414b8d461a846004147978e2f1434f8bbc828b0aec97c4143804644720a0d26b0a86498209fd1470046415209ed1a7019e420a09cd015026b008c885412f804643d2096c023224904ae2a18ef882532d4c90b412596a64862090c0cf230d047e5a98ff0823b2da4926411b8466116a08bc02320690166003937503f60162086c54901d5042625480050271041e1b6940a81fb1aec35f853528c503862648f8e80770d541ab803b0c12038207dcf6303ce401a07cc015283e0ee41af40f7a07e0012046c69d011903d637b8390819b1874066402b8c1600aa072c4c301c900e629a803881df002c2fa40898c3e0222074c6230891004e00994ac818b0abc06240e38d2e0c3206dc57904790366299866681af15ec5ad40d58d221ce2066c69128a902f610b82a881774dfc0d140b7800e0b42058c5a307c1028e2d485ab0ce502861db8e5c813b16a42d5866a8127453c8d9929300d64b1a046c297096212cc9244075808249546ad91d080cb33ec876404389520012020c04104c2098c85f4041a8a6422a002c00528cd00862d59490800b0fa402182f90d221cdc35c82b90c3a0dbc004836d06d60dc403a80410042019400284e3011a0d3c088408d85721a44054829f064206d4375870d0bb60642032c61d0e521c942d285570bb617742bc870d0c861d5c02ec24f0d1900862f380ba800b1a4439b83e90d720ae4021837106de0be430e8005063e02a4127864326b602c2002c6910e6e0fa435c82b900860be430e800500ba00840a78643049e02a419082850d221cdc35c869d01460194483889901ae220a010c6910e6e0ae4004807500ba4ca41b8836b06de02340da8021034502362bc85570baa107a02ec2f9040e09ea002c0410d221cdc1f486b90572010c004807506e2002c1b6800505f21a7413c82cf04e60d3c190820b036a01746aa841701f60284375813a80bb034c1b8836d00ca14bca4b40418d221cdc1f486b90572010c17c8041049e02a458b805c80cb)) (q (ReplayFast.packedGroup 6 0x8b6163801c8457030c6b1834d06aa3ce44218d0e84474b547c9421b8006077a103c54303bd080696e94731f2507f624685430039023614b808d095e499a0fdd253012a3e5a0fbcf8b012a48820fad2d51f4d008639180210e5107ce275931e83d714fc96f41d586d64c020dad483004206d20e6d401000903de34880f6839309a474c41b3800e102c2e541afa69e01020d5d1c10076471a0a9c4a9000a160a04dc0a101350486314822280e30144038819480af015c0024117887a15446a840a38a062d0c24f409d89aa0012032ced31a3a013c15781b30529007600e806480bf007c0ef401d80be084400e405f80be0196032820680bf007402f8065014645a48bf836b28ce027206acaeb099e2b02051c36b28ce07541b5915f28ce13ac02d8236813b2bac8dc406581f2007202fc01d06d6035408b401d803a08d400e81532315007600e820100bd007600e809d00be18ac3f18346803b017c04e8065068e187434a838b090e4d3400e87571e8208a49c886730cda113c343815f0e7e1c940f5829f0aae06ac6898508803b007430e8695090e028c07b87370242044416786490c8a0d5c74440a383da05ec8d9405f80ca027424381af02c2072400e81cd0676028c02f917503ea46540f98f0c83eb0f7497383f703f507ce7f9801d00120b448c9845508562412051c36d1e1a028c8c041cd839a46620f1c0490f8106be04e81c900ca00740d7833b03e645d47f981e30d2a464c2158c1d07b607d47bf83f1169507ce19d87750482028e57580a2835f019424381c9013a3cc48ba81af22d9054e798809d80ca027411681530401077610d940482a707740a991af003a07b40f991b482a73c6474684a902a507ce0e09391045d07b62128395205e12241ef41dd89d60ddc9a58027095200148754171859605c204ec065039202748c181dd2331078e16894c5001206a40c7946704c646520eed197003a438c011944f008607ca0d7cac104c6465406ec69101ee0b040d7409d813a462c3ba81f6813b019406e81cd067602720e6c12306da073206ec0650eea03748dc8aeb22fd03763ba801d29e634141fb812322fa3e0456084cf002e037412590ea839301948ae915f22d607b426f41c78c421f8a032c06503b9045e08b916282431a5437c80f70e6e1aec58b944880cb0194090806503c600748b581fd038e07241218ac0838f1a5c1b880f1004e00940e341fd848e06ec8cc41e383c60192090d0e122e607f48ae8121157e41f20fec1bb03f9019603281dda2c646ac0ee836d022f519c8d38aeb22f1019608b8407045601948b4917f1582098c13091b9210a1a4c2638d35016608c4a40424d8abe013c769802d0019090e13081d88457101c121916b04560922125d403167109261b88bf68487101c8b58243048f460455f94da8487101c8b583710399090622690de839b43bc8b886790046073211ec04b19d508e659994c483c300940f041f7a3122bac8b941d583ee2bac0ea41f783ee465211bd16522ce436c377836522b508d68c1822d804e438208bc117045a081a08bc703045a045c8de41d78382075a115c6930469045e115822d022e08d68c091bb280643ba08bcb27230243bc1448a6d09c6140436786ed022d08c62bd9394822f1a4c1dd8116845b08b420381dc845f00947fc422d84561dd420391a7235245e4a0190e68457458c203916a83bf123425481de844f141477a421586da3c32108c6950305081e8cc8201804e43ba0e6c1cd1ff507f6013918283f70b046de8f7e83ef009c87541cda5aa3e0a0d7c00509520df41f881af039907d68ba86a7232907ce8ca8ff3095a19dc1be83a107e20fdc7bf84410dd107b625484ad000a459a0f1c69506e24c720f0c02321c5077e971838881cb0dac62840db81ca036a0eece4f231d0766013906483ab45d40e4c02721bd071e7ea92d51ee107163498bf683870fdc9da40f187ee03c41ee419786e2519a0a9c005237105360a98004803b053407c9185003a43940cb919f03863ba48c641c3a9e600720cbc14d0eea468a0b2c1c107861c6a0a9c4a906ed007600e814d9fb6463200ec197230a507c0cb9185003a46748cd84e30a0a039487291a1233e2ba48bb40db82ca1dfc0a980db26e90396282850109f6130c072814d01d506de3498005272a127a0cbc01322ee45848cd8197073a0e840db919f21ca500c8d081c3037506de0598abf2101065e8b084e30a0a43948d081c922c243940e28730803b45dc0e3916123360dc40db944b28720b4c1438323003a038c14a9081055a0acc0cb86131ab21a4c9f0919e838f466c53685052342439427181c70d260726a01919e838f1c7c0e2c28904b20d9412f826104c61bb4840919f098e0eba0e1ceb921b906ee34b82d883730dbc99941ad9fd6008c86d41ab88ee00aa064c0c9037200fa05cc0b903564aec21392a6835710b42159298834f109460e40738d2e12941b1807280d33ff407c8068833f1b9498c86ea833b187c324419b86063c520ccc69703c2153c252414b8c4a0f9c21b814a8317130c3bf818b0701057630f8c3a818310e40ae40bf8a92030405f41859e6606140f64107897e02d407583ed020e001c253416d897a0f2a0b4c5790afe12820aad19902aa49620b2c4c30d26127a0aac2c72451039634994810b0a15ec072414d8766) (q (ReplayFast.packedGroup 6 0x494040805900d2491c0918143006a40a20a1c05900d2050a092c05900d2491c9068081001e53cc92e80dd24c101a6040805900d201ac0b28069010253cc092412980d6450a092c12500d20204035805922850496094836d16be04a4034818706da003c085823d010201ac02c8341024e2afc56084df024a4322034c129010201640a3806900b22bac9404069801e0db41c5947700d2085494185e9224d059600990f8828f004c8ee4129825202040358059032504a602c8128824b12a412f801101fe040409d819b0d8217aa040c059001e496c5a9922b06760202058caeb2571020682380232275016607c801300b100d61b681731da6347412680351b960e7202cd32d001e049402c920f067602c202cc125001e475402c81250162003c1c5935d03ca079c0fd8f97000e000c06193ed01010166092800f00b1049699680b1024a0cec007810b16a6003c1c593dd03ed0496058800f0676049209fd47101ed02c600980b1265a003c82c800f0046452a093c00f0e0503ae166822102e102c63ba800f01624cb402240b1a65a02c4007947a8163003c575813e80b34cb4924400f80b214145368059001e51f427f82710d2e0db42fa81bb019e14141ce839f269a084c009824701d60d5430e93411e4e1c3c3758745098208ec35f80b12912192a075c099037a069202cc00f00ca0162057c62b0dcd0086644873d0041016600780af01d601640ce926e81d7003c057805901d644445a990e881d7003c0578059033a4b2c00780af00b2067491f941b236d016602c800f20ae0386009801c812b0b045a64059812a067402c911716a6448a04ad057001d016607c8013033a025406780e101d6067404a80cf01c2506c9308127019e000c003800f018601649c4842107b60fc4115807f0379038607091cb24222afc84d40e1a4260384a37941c81c32afc84e4095833a038404a80eb96a649ca04ac0e1033a003c0758095024f08148ec40eba83603860ce9243033a484c0078213033a0a2407085ef0d2603ac414819103ad03ae00780950c9a4e0409384e326ea0e74a45844b078203ac0b486470c860c0410540e1833a003c04a80e0824f48f468d924081c3049ca0e80e101e248ca093cddd283a4822071cb531fb1003e009800e81672afc838400f81f2003a051ceab158100ce0298a58801f003c019803b01460d4482840a3804600cc01d800f06a2450a019c0330002000c05180b3001e40a41289030816702cc01180a30066000c0008251224502ce01180a3001e4472051c033014602cc0018001001e412c128905c816700cc05180230166000c000825122a102ce007913c814700cc05180b300060004007900504a2403a059c0a3006602cc0718003000209447f440e3801e3f82059c127014600cc0b280e3157e2bac7e8905f002e34d40598f67056213ec33c8147204105961448003000209440b281d3086a10f4127869326be41820b2c165002e08c2093c0a30066003c093878120a1049e0db8abf1ec2005c7e440a38066028c0118127000600041289104824f008c00790f8814700cc051800300020944011912d04ae000c000825103a610d421e824f0d264554131862d21de00440bc907927523b5c7be84b3026e049c9cd8a9884af445c10781cf04ab0b1c87740a3804600cc007825522861a640514255801e443455f867920e2005c7bc424f85aa13ec0a38ca701d500ce0ce8033046a40c2125d107044f19e47bb42058cf23e72019c22700663f5c0198227040a06741258abf1505092e0df816f02cb408c33c8f688067089c0b290ff02ca089c10284870496001c067909921ea187c13f871f087a1a5c3498127220644040198b2709664fa487e424b82ca08140ce81bf22d6090e8e6946f0bc90596113819d22a2089c102819d0486001c30f816504fe0e7421e83c1024d090e0df816f048645c4124c6791f05090e88b8233858e1792113c19d0046403c0118205033a089c0678231957e3f4a113c1bb037e418c811941b1ff508160ce8205001e450a102c00f0a0d06de33c901683272d4c88640db9cfe2cb4a0640a386da4c8a01cc20f0395003e0ce80a3032600e4282839d0d2e0f54a3e948b06da17d411386e50a721bac148870f01b606ec06786330526108481c8c1d1ed2003c119803d270202643a289688073141434b83d528fa522c1b685f5044e1b941ce85390dd60a4438780db0196141434b83d528fa522c1b685f5044e1b941ce85390dd60a44387829308420f6c1fb83f1007a081412381b70072192c11980231ef9089e2d7866308ad064e0c9903100260f54113869320c63fa4144877b204608b412e4227a01e07c65759060832708d4011801303e244140749151157e3be40c9907883e345545759104833b1a6476640a3880e028a045c4bd0115041e25e8106811b0dcc0464185830a0e120bbc40b02b9059e30f81668193102c0ce400f801e0322074c37101d105961b8849a817f102405f407988ea01e2073c1771c39028e0f880a3164e092434b82428147028c34b816481470f541b8824b019e08c4282947d2916314411380e70146115a118c37118a208c2125c1bb02c9090e349824303ad091e04780ba84871c2ca10945a82cb0594118424184c2132a11bcfff004643ca11ac023224508c63908829284e0d9a117c0052405) (ReplayFast.packedGroup 6 0x1c4030402f84523d0422386250d9a3afc6e0400d805e06b4006802f805e00d2006c02f001a0074060800d005e00745fc812924c1030692c806b227100be79a8011005d0186030927c801b06d4017800d009e059a006c00d1bc648a2006c02f018206f400681c11e82007414392ef01d90036141816100924b7400b800d1bba3ff447441c1803a03b41638b471f723ebc6798fac837b004479a40c1805e030401a8f35003e4792060c02f23e645ac8f2801f1e6a03020d6cd452549068e05f91e8832b482c8e886791f2505ce013824a82cf4e5c2f886e6807f06f401f4153a44a19e47d541439cb6494a059c0b3218100be01781c700ca00ba076c0a124b102ae71c9250805f00bc01a9057005f00bc8f990c3157e4962017c02f285a434455f926a805f00bc00e80ed17f202aa083cbf9014d03b600e80c1a3f24bc488240b3804e41da056cbf9003902ae71c80270165029e01391428143009c8914061804e44b2023caeb254100be01781551e6a00b40148047212a51349054047805e49640178155169900be0508061005e011c79a802d01160dbc99980c70159028679a802d0116028479a802d0116029c854943100da493a053cabf16a6421a050d09d157e484a030c02f1e6a00b404581b9004e20a414380ab224500be01792a500a2011c30f90c324fa12bc3f0402f9a8a011c0178061252a40bc25790d880c313ac0a984eb0c3e01849c994cc80c33cd4016808b09d60144124848f06ee14fc25483ed07e201849a584af276a050a030d0b51f46079c030404780a2187c076402f9e6a0dbc96a81dd06ce07044148225008e0a541aa81070566082c1e8802f00a2187c0ed80a70d3611140608167014205f42bd849c82e32afc8684029805247b20a9d09d26c24872016c051088e08a401641219f2e19e490740c7957e09ac56040478bc60f3c0638633008d02b69319249011a3c62055c24104b1029e02880ab014e0fba016c0ad005a068a068c64d005100c696791f0805300a4007808b2392022c014800f23a20654018862b1822087c16082cb059a06f45cd81a0806300a4007808b032a422c8e883712382457c730946723dd00a60ca80290062034401a8629080251ec01a86292752100411b8629080204840a9907b00d6419a0a9c1d1042e087402987750bbe02a459b8d47278d04860298629211204840a987751f0a3b5c26e91e31dbe4572068c029032a00c401a8629080251ec06891cf028b53cc3ba91d681a303440a984de81a346fc5a9915c8083075c5369153061620a2018c0f90053022c0ca80d10062422c8f491db011605cc257808b1cf639dc043837b091a122c1d085190a820df41fa83f107ee00a47c38fcf0dd201fc9a681bc807f00fc0a280a88063422c8f491db095e048c8e891e702f23e1c01891c100a6457c975825f03de0102018d1e7024605e47c3908b095e39ec73b81712006083c0d691eb06f6123424581cf0a320ea42c682c706fa0fec01841ad9052454c14393e123dd05c684584af091a14fc1be83f11c15034604591e902e2479c0d680d102e7400c095915e81a300541b580d102e505c600a8171031606fa0b8c08b23a247040b890030466457a0dbd0010eea53cc80540bb8176094c9c041ad811647048af91d1032a18740d78ac2832b0654045800f23e5006600a8018832b47640d681bb201e48040ca80350486014c0e98435036e47940359104837706d40ca41ad832a06d40d641b786da0ee403d9300836b415c01a41b380d63f5a0cac08b23e505fe00a80530bf905c600a8194821b043433e82c9011105b629a86e4811f06cc0c0408b81160cec04740d78c42035a0b4c371038902fe05f816d240a022c0b48621011505b60b880bf23f605fc0b6837682e302fc90341698fc605c205fc17f02d2023c01390fb036a05fc04586e7009e17c49cb81ed017d06d604581a58c5a1b9a0bfc17f27a10646001820682ff50240bf942d004e064486d417f8316009c045817f034a02bca1441a5811606940ea804f1e9506960bb81d5009e00740128cf32009064667990f882ff43d4045836b004a00540b9900e82ef00540df408b82ca101c0454169804e048c87d408b811605a40bf8177024647540abcb5302ad05fe8df8123238905a69e8808f02fe05a4045837125aa50240138425183a3dca010c61d0d32503425281b5004105fe6ba808f02d20f140b24177811650220b4c16927a105b625484ad045d05a6a16808b02d207b4a044169811650240bf808f06de01449cb80272862419a083c8290566070430b40bfa862423205ac4a907e24e82045cf591da2022c092408f804a1fda045c0bf011e102c30f86990b96157408380010baa022a047c0370816187c00a805b01e605b41c28389016a05dc1f3808f1d26068a05fc18b06d605a496780bf0316102c00a806d03220e220cec051018209d20c9c69303d10646254802506ee40320c5c003000e01c42fe4171804a40220b4c61f01da01449cc40bfa60201447a540378816130c01b80bf02d1035e06b8dbc81db102c33e872b0ab22a3407640d7882653340ff80d70c9105a60c58dac82cb009c88241478c3e014406080a107d5050e869800521a9040e0008102824f2bac82a412596a60072070c3d50069020633c8f9480d353dc0934059a6f64d7a01ac0e101f2)))) (q (q (ReplayFast.packedGroup 6 0x3d043e68287007e05ac12c403f8056003401887cd272206a4016803f00fa00ac01680311e821c9c01f9391035237cc0ec403f82ae4712018c02b00160034967802d0056068c0189221001a4a8c01f801d142a537c950403f80ae2d6456190e28063002c00692cf006248e402f923704c62d6455f93068063017c01f80311ab9017ea6f800c807f0b1c01f92e7259100fe163941b223100c655f9065280604f2016c02b0006048c016802f00be00c401f9244806300c45fc802f1c71017e015800d005a1f347a0828700c2017c8e0935f24490186006800b0e2e00bc02f801d1f8607cc978911480bf3d0414392ef006300bc00e402d805a00ac091800300624914038803fa4a2077c2a19174806300b401581231b0200c400e80270062064488e40318246062c6c0402d8056048c0168031007e485490f819122d90126a11910a807f048c71d80271cda06448864031805a00ac0918003006201c490a4031805600b406081bc805b00ac091800d010e00c4016803f1db649d400e82c70a864bbc098813327c62e5c98f80e7091900fe005801d259e064494e941b225d00b6018802b005a009c006800b259e00741638bf925ce45040a6913e806300ac0168123001a00c40c5915324f64b9c1639182806300b400680310316002c3149325000e03240464031804e2d4ca22402d8246002c00680bf23b6457c87b80c123ce150c2f48030805700b402f803f0092494c030920f24b647549c881a9045249a403f92490056499c0c681e5014a29e4931407fa72206a496e94731f2d01f652e9236809300b402f8081009200fc9c881a9005605ac0c74061807e00b4006802b0169012602f942e807f017c01681a300c200fc907926524a6496c33c8f970132109498b83da807f017c0d1803f008e017c01f81a300c2488405592770cf23e9c006861d000a1cdc04c8ad8807f01849a6800d0d2a017c0d1802d012a48d491580ab243210940d38abf1f16425c02481e3002e17c40618213007e01fc0a483f100fa0f64179830127650256030805f034600b40628095016102660f28203041202649bc4095812a034c0669145269a10941ed83f101ea362408d40f5841a08b40e740cd819a3ecca7392c681a74a2c50a801c812b003406e8094819b069c79f4095801a4a2404a92de81630034016805f03460184062927f157e4314058800501ea12a478c92b6818b0184055c2110019018602f814300be068c016800d01024884951806124ee03749509403226101860d1800d25ba3e9c030816b29c9020602f80d31b05018639b86911c8651cc0e582c1035208340b181a080bf00b4006805f00c202ac01580b5010249449059255020e4e440d48200816b4e447a082290c3a1a549a681190eae1a0c0af8e690e7e113c39185570bb6344c0cf408180560204056924724be390492e4081803a020490681f32421020696e801d272206a4040854328e62e647cd402b84524e447a0802b001902ae02f815a80c3017c01680b501560314905806124aa0334083d245095a07f2066d2dd1f262da4850801f040e0072030c05f018a00b400680cd269a0182066c0050952495ca27911a818b00b405680ab80be00b40554081a5ba020205ac0bf23a1017e016800d019a007402f82291e824e4414381a9005602d40898a5d244902d697791c080571a4407b8737018a05d408c86bb0d0a00aa02fc00d005a00740838543019a017c08480d5244a4bd45d293e3091a485405a90948213150c16380d502624f8c5cb931f091a15bc28b82c7026628540e78f13021e29c202fc54323da034406a91ef25ea017c8ed4107801a00b400e80cd23ce487c16392e72536037493a92dd1c863e9207ecaeb244903d69a681dd19161be405482770311033601680ad0199018607b806106ae0b3a06ac5430399025629f80952905031630e869101ee1cdc06281750c8a1a0c07e40cd805a034c7e1406181ee1cdc16780610199034e0168124819b187407b81111d21018639f80f705e206c2016cf35005a01840d180cd02f20482066c06101aa4884006805706de3cd401680cd0345015e028825f02d6015c06481ee819b53940fa40c9800a133426981470aa2067202ec0c900ba0412046c629000a12a454684d9091a174c29f80cc80c3034c006836f00c2023490586790445023679a836f011a005ca338075158102361b78aeb28ce054a030c17901aa034c0308f35001a0dbc0089467011a04248179208811b023484f811d1f210236046902e81ab03540698f35001a0dbca33801116a6028a06ac0d301aa05e40b940d5801a034c79a801106de519c06a40d39e6a00b405f8f35005a47b406880d3256501860068f35005a014431481830cfa102c39587150a7e153407a80c9020a051c02e83c928020e02006c1b5035a003401a9057001b0cec030800d0246041c0a0927c81cf1664188856f08be039a0a0c00d024600747f7812317f2123c2769126820f0184083800d0006007469381df253d041e6f1810700c2003400e81130282086c71c41138e4e3d02083c061010e041c957925924523c7494f801d1a4e0b1c977813302622e5c247848d0b320c442b7842301cf044c28b80e6820f0184083801c837b048c71d416782aa009c12a4161a56a506c89c41298b26489a060c00300e1018600681230006) (ReplayFast.packedGroup 6 0x2ec003812302f253cc0154007a49600e49fd8f9103ca104c6cd40018c3a0864021810d08160224000838527360082001c003024a0062001c0170006400c57591532081000e00b801b003e001c8f481230006476a003c0cf06a200a2001c003000e17f200dc017221e454c00b801902f22d4c00d401fa2a6007a016c0f30e6e017200fc0170032078450a907480373dfca739194802f006400b8035001e042c019811f001e00cc085812f001e0454019810b15d6008c8954017806a006c00c801f0eea003c8039055005a05bc00b8abf1f9500b6007900701f6016200fc01b003e03e40db401f803600643ba801f02de005c57a8ac0803f2bac33c8f648037006407c8035001e006c026801b0076003c00f802d0eea4b1a016ca152349007e00d877502f22bac00780391f69006e00d8775003e2d4ca79915c803f2d4c8b3401b8eea006c575803b001e024a00dcaeb041e073c0bc82c700723e0200cc019204e006c00c800f01f2007c9048123241d006e00c90270032404401a81d3086a014c31581790035006600c802d2392000c003800f00ce00fe07c8084805b006401681390006001c007806701f2404c003800f0006019c19f40338006001c314821904fe10f403d817d00c500b600c802d0f02007c019801f0cae04b40918046806740f40919032805b0064019801f00162d7c01f838f005a410c7e394231fbd00fe00f8033009240f401f903a8093007c019802d8c562464130802321c600b4a32403f83220072019c08f0315007e01a81d3086a002c00394770c56035c00dc01b007d006600c801f238200cc01a91bf2382003c8e281ab01a22964539806b21e100ce00c801f01f2470200fd1c9003e00cc0079007200206cc7f54033806a00cc068803b296d007e03780348033006400f804900972afc84a40498eea028a021c1030219008603c83cc8033006401081d303a205e496d803f83a2085c10e8053022e177c05493bd0782026a010c035003300840bb8021003e0dac00a823d003a006401f903d040e40ea01fc01d007e09840218fa51f4e04ac11c8fa88087007401f826100924a5c02580432535012e1308e988093007401f82610c5601249a792a1025608e49564049803a1a740e480c6807f18ac85b8fc72172150c77c90bd035e08e200cc01d003201d4140803f15d6410201fc36b047a00fc34c80491f4a08e47d48ef90a7e50ac06f4049803241d41b5823d007e04dc11c84550032016c00a836b01224b3c06d8151070e295c54b8a9f02b202e4377809e807f3f1c011906e8043007c315803f004205e40278f6c804300fc01090ab206649d47cf826100962c8411e934500be115493c842b11a50086575803f0042012402b85d880bf0884075949e809301d41408fab2542137411e8d3111a900861b8823d1ebe3db413082391f4a3ea42158371259e30ac010403f807e012431585d9009f014ca3f4049807e2bac02780492156015e130813e8093007402492971f1a42da024c04901aa42e2027d0bf24f64a6c95083f71af900fe0b4803e80930984021c04325d500fe02781810d3201545758075050242fc93d929b20824bac09b83f7095212942a58151152a4b4454b823908564ab200fc05701f204e40308057007e053c00f81bf0092017c575809d2081017e00f805f0046027489a405f837e00741318239004604ac89940098d222fdc00485df017a02a202bc0570686017c01f805716122bac032806b0eea45ba032c7752225017e09c805780ae017c030c0330069017e02f8011037e4dba02fc011037e44ba02bc3d5006a00fc02b832d07aa0074035941280af44941ea801d2262150c97a848d008644d2027c1810039012681d8023225d00fe0078781202a003c09a402f805e003402487811bd600c40249469007d012601780a0807f00fc006802f06e24b540138226807f3d64017c031005e51a40068031005e013c0138781007e260c1b8910d25aa012434b8182809f00bc0068983024900fe1b88716805f00bc19d8de2805f04940068031005e1a5c30f80ee805f00fc1148367001a0dc496a802f00621a5c072802722863df48a681c3225901268849111034e3dd201fc165001a0dc496a8049007e029c0138f7d22a2069c896403f807e00c2024c00d06e24b5403681d5003a013c0138f7d0932445a01fc00d0d2e4d34028861f00e615242a781470eca178c27e816d033100c600684070062015c006403180ca00fc006800f00c2033c0188de3244e012484a403180c200c41ea800d003a003c0b0803f00620f54006801d019e0b1c013805f22ad0186006800f00c248a4006800f00c200fc0aa8e4304b60984007837100f901860308de280fb3eb40f190c280e307ac69a406180620f54092403f867600c41ea81bb1e820a1c00e946f04b900c600684070062003400780a7253d00c60068983001a015c0188aeb007d00c6006803100af003c0764031801a015c01f833b019e003c01881290b7a096c13080b2806300c4067800f02ce017ea0e825b04c241e202bc00d00ae09149384057834a00fc006824524820dc45a98abf210619e40f18f80807f00bc006800f011647b406880cf078a47ca018c0cf213a508c88b402b8cf23e62006c02b001a0ffc01a402b801a02bc015402d832244ba015c02d028600b4015800d0062)) (q (ReplayFast.packedGroup 5 0x5c0748014800f001c00280190c42384c0f8400380320014001861f1c26007a001c019000e001402980030461001e008800506a2001400c8001000e0074004801796a6005400b901d00e2405a00bcb53004100263c08004800f260c002c01900022cd40118019000200145738007003a006c003c123002e05e40038fed0cf23d72003c06b01c500160118019000e00040028009003a416400dc06b17f23f82004cae7024605e40048ffb20460b1c7218f688013048c1b780530c5a006a002c02300320004012801d000a002480c8a1501ba4152004cbf9202e05ec06e904c800b00ac093869101ee001439b82cd09523c648298009105100ae0158691005a20a41b383230e6e00265b58008805b00ac00284a91e3241240f6905a80572bac5fc904c804b0064012836f28ce007a012c01900022b9c029862906de008c00c80070246006e027939700363ef2011c001000e0064694401180320042003c019000e004659a8000800f000400c8007002203640138fe8803f2bac7fb801595d62d4c80f4007800200645738001000e0f54056401195d62b8a003c0190002001c52d8015081a0e240c28aeb157e009c7f28fd909aa2d4c7de4007803200540038ff5208e007c0089019058e4b9c82c940720a9007e02d817f2032285482a802d20b1001e00c80010046296c00a840b071212a40418001157e001c1bb801e804700640008a5b00b605fc0118f5d1fda53947fd8263005a3fda011c001004e05fc071400788160e24254800680432afc7e0401f9fa608447e8401b9f763f2c0358fc480330094000400386e2006a000c0032392000400191d90006006400f8b572966008c5a990da803f003c030810b007d0066001800101a200d401d92068007000c00090450006000400c401b819e4e5a00cc0232271005e02982d0802302dc0df40038022000c00090308023000411a8003806a000c0008011001e042c0bc8b530491004607c8b532315000e0008011006a000c811800f20b24524007810b00c23f4a001d0390086000a008c03500d2003c00c8b09002e006419f800f021605e45758ac10046137c12f84a900360044889810101fe066c36081b90275006e8a490688033005c0008019001e006c0858061001e05c200dc00f1c8d0066000800f0196042c0309149210e01ac83c4017806a010c0008003807602ec1b6861f0816022408286ad02b90006001800123a2005c8e7800f028a475200bc001000603e48e840018002000c8134007891a134429f814a80031dd407080030002003c0224001800200ec01a40018006001c8169029000253cc8124007806a006400180410002) (q (ReplayFast.packedGroup 4 0x1c00286990012003c1b88011264a006494e802116b1004630e8004800f000c00283510026003c00391db00ee0042002c003001e004c8f94003802a19e400a8029058e006c1308005030e000c4c1801c8007003c1b88fad0006430a014cb4d0029006e00d8015000a003c33c800b1f59006e0cb8015001e006c0f38ac326f20a1c9af91948037003c002801b00163eaa00dc09726bd0056006800f002a485400d80fc802b003400780150052061c00386971f12006490f40298016001200ac00f001a00140288371002a012a013c0270013004c00480290d86004c0034029801e44dc0078371259e44e2006c00d03f208fa001c00303c5009600182228033000c078401580064e5a005c0190007005c0058013019e003c00180108017005c007818700120054005801f2451002e0c3801f002e061c0678009000e002c34b85f5004a187c00e800f2792430a012c017030e00240079259030e007a011c0130011000e003803d0005008612f8ec6803f000c1b892cf000d006e01b80d90326003c0098009003a430c8f9925904c22b0c00a922880334b541b880178026000a00ac187001900460458028801b0cec0004009805e0002003c031000100160c3800080070034000c01900061fdc00040038002006459a8001003200140018007003a) (ReplayFast.packedGroup 1 0x5c011800f0026000c0008371000a01540124005801a008c0078013032a000e0138013000a000c007800100163e1a002c005003e001c4c18004800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34421 : (runProg 6 (evenMask 217) (s34421,get4 s34421 0) p34421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h57 h61 h68 h75 h77 h83 h89 h114 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u54 := (R u118 Z2734 118)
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
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s34421 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3684,Z7085,(R u65 Z20 65)⟩,⟨(R u118 Z1134 118),Z4994,(R Z7551 u61 61),(R u118 Z1134 118)⟩,⟨(R Z1950 u54 54),Z5492,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z6195,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z296,Z4096,(R Z7194 u77 77),Z296⟩,⟨(R Z1357 u89 89),Z5096,Z7745,(R Z1357 u89 89)⟩,⟨(R u112 Z2073 112),Z5623,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2866 u54 54),Z6373,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z510,Z4624,(R Z7317 u75 75),Z510⟩,⟨(R u96 Z1560 96),Z5212,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2226,Z5727,Z2226,Z2226⟩,⟨Z3092,Z6574,Z3092,Z3092⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4887,(R (R (R Z7443 u61 61) u77 77) u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1759 u114 114),Z5368,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2386 112),Z5879,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3337,(R Z6943 u77 77),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,Z7116,(R u65 Z71 65)⟩,⟨(R u83 Z1187 83),Z5015,Z7653,(R u83 Z1187 83)⟩,⟨Z1977,Z5531,Z1977,Z1977⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6246 u75 75),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z340,Z4188,(R Z7239 u89 89),Z340⟩,⟨(R u32 Z1424 32),Z5125,Z7779,(R u32 Z1424 32)⟩,⟨Z2131,Z5646,Z2131,Z2131⟩,⟨Z2959,Z6457,Z2959,Z2959⟩⟩,⟨⟨(R Z591 u4 4),Z4735,(R (R Z7350 u75 75) u89 89),(R Z591 u4 4)⟩,⟨(R u96 Z1602 96),Z5247,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2254 48),Z5768,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3151,Z6606,Z3151,Z3151⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z4918,(R Z7466 u77 77),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1818,Z5402,Z1818,Z1818⟩,⟨(R u112 Z2428 112),Z6061,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3452,Z6998,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3873,Z7142,(R u68 (R Z189 u67 67) 68)⟩,⟨(R u32 Z1221 32),Z5041,(R Z7686 u61 61),(R u32 Z1221 32)⟩,⟨Z2016,Z5569,Z2016,Z2016⟩,⟨(R u118 Z2780 118),(R Z6286 u75 75),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z379 u4 4),Z4332,Z7263,(R Z379 u4 4)⟩,⟨Z1466,Z5145,(R Z7816 u61 61),Z1466⟩,⟨Z2168,Z5671,Z2168,Z2168⟩,⟨(R Z2998 u114 114),(R Z6493 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z692,Z4758,(R Z7375 u75 75),Z692⟩,⟨(R u32 Z1637 32),Z5270,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2306,Z5809,Z2306,Z2306⟩,⟨Z3194,(R Z6652 u61 61),Z3194,Z3194⟩⟩,⟨⟨(R u83 (R u68 Z1025 68) 83),Z4935,Z7503,(R u83 (R u68 Z1025 68) 83)⟩,⟨(R u68 Z1853 68),Z5438,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u48 Z2462 48),(R Z6112 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3528,Z7041,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z3988,(R Z7171 u61 61),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1315,Z5065,(R (R Z7711 u61 61) u89 89),Z1315⟩,⟨(R u48 Z2035 48),Z5597,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2823,(R Z6340 u77 77),Z2823,Z2823⟩⟩,⟨⟨Z486,Z4508,(R (R Z7297 u75 75) u77 77),Z486⟩,⟨(R u32 Z1522 32),Z5177,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2188,Z5696,Z2188,Z2188⟩,⟨Z3041,Z6541,Z3041,Z3041⟩⟩,⟨⟨Z739,Z4782,(R Z7403 u77 77),Z739⟩,⟨(R u96 Z1654 96),Z5312,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2348,Z5838,Z2348,Z2348⟩,⟨Z3255,Z6893,Z3255,Z3255⟩⟩,⟨⟨(R Z1093 u81 81),Z4971,Z7525,(R Z1093 u81 81)⟩,⟨Z1899,Z5463,Z1899,Z1899⟩,⟨(R u112 Z2480 112),Z6144,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3615,(R Z7060 u75 75),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3715,Z7091,(R u65 Z30 65)⟩,⟨(R u118 Z1141 118),Z5000,(R Z7633 u89 89),(R u118 Z1141 118)⟩,⟨Z1955,Z5498,Z1955,Z1955⟩,⟨Z2671,Z6209,Z2671,Z2671⟩⟩,⟨⟨(R u3 Z305 3),Z4136,Z7205,(R u3 Z305 3)⟩,⟨Z1376,Z5101,Z7750,Z1376⟩,⟨Z2084,Z5628,Z2084,Z2084⟩,⟨(R u118 Z2878 118),Z6388,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z519,Z4656,(R Z7333 u75 75),Z519⟩,⟨(R u32 Z1573 32),Z5217,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2236,Z5737,Z2236,Z2236⟩,⟨Z3100,Z6580,Z3100,Z3100⟩⟩,⟨⟨Z894,Z4906,(R Z7450 u77 77),Z894⟩,⟨(R Z1763 u114 114),Z5377,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2390 112),(R Z5951 u61 61),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3393,Z6973,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R (R u3 Z113 3) u4 4) u19 19),Z3827,(R Z7120 u89 89),(R (R (R u3 Z113 3) u4 4) u19 19)⟩,⟨(R u83 Z1193 83),Z5021,(R Z7659 u61 61),(R u83 Z1193 83)⟩,⟨Z1992,Z5547,Z1992,Z1992⟩,⟨(R u113 Z2724 113),(R Z6254 u75 75),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z347 u67 67),Z4212,(R (R Z7247 u61 61) u89 89),(R Z347 u67 67)⟩,⟨(R u32 Z1431 32),Z5129,Z7784,(R u32 Z1431 32)⟩,⟨Z2136,Z5652,Z2136,Z2136⟩,⟨Z2973,Z6462,Z2973,Z2973⟩⟩,⟨⟨Z621,Z4740,(R Z7355 u75 75),Z621⟩,⟨(R u96 Z1606 96),Z5256,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2261 48),Z5776,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3156,Z6617,Z3156,Z3156⟩⟩,⟨⟨Z989,Z4922,(R Z7472 u77 77),Z989⟩,⟨Z1830,Z5407,Z1830,Z1830⟩,⟨(R u112 Z2432 112),Z6066,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3458,Z7005,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3877,Z7146,(R u65 Z221 65)⟩,⟨(R u96 Z1236 96),Z5049,(R Z7690 u89 89),(R u96 Z1236 96)⟩,⟨Z2020,Z5579,Z2020,Z2020⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z6293 u77 77),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨(R u68 Z391 68),Z4384,Z7269,(R u68 Z391 68)⟩,⟨(R Z1489 u61 61),Z5151,Z7830,(R Z1489 u61 61)⟩,⟨Z2176,Z5678,Z2176,Z2176⟩,⟨Z3009,(R Z6504 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z714,Z4763,(R Z7381 u75 75),Z714⟩,⟨(R u32 Z1642 32),Z5287,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2326,Z5816,Z2326,Z2326⟩,⟨(R u118 Z3204 118),(R Z6672 u61 61),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),Z4951,Z7509,(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨Z1858,Z5442,Z1858,Z1858⟩,⟨(R u48 Z2467 48),Z6122,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3534,Z7045,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z281,Z4012,(R Z7176 u75 75),Z281⟩,⟨Z1327,Z5069,(R Z7716 u89 89),Z1327⟩,⟨(R u48 Z2044 48),Z5602,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2833,(R (R Z6348 u61 61) u77 77),Z2833,Z2833⟩⟩,⟨⟨Z492,Z4536,(R (R Z7303 u75 75) u77 77),Z492⟩,⟨(R u32 Z1532 32),Z5184,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2201,Z5704,Z2201,Z2201⟩,⟨(R Z3049 u115 115),Z6548,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z749,Z4818,(R Z7409 u77 77),Z749⟩,⟨(R u96 Z1658 96),Z5332,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2352 48),Z5845,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3264,(R Z6900 u61 61),Z3264,Z3264⟩⟩,⟨⟨(R Z1117 u54 54),Z4979,Z7532,(R Z1117 u54 54)⟩,⟨Z1919,Z5471,Z1919,Z1919⟩,⟨(R u112 Z2484 112),Z6158,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3619,(R (R Z7067 u61 61) u75 75),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3733,(R Z7107 u89 89),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1170 u19 19),Z5005,(R Z7641 u89 89),(R Z1170 u19 19)⟩,⟨Z1959,Z5505,Z1959,Z1959⟩,⟨(R (R Z2675 u114 114) u115 115),Z6222,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z310,Z4152,Z7212,Z310⟩,⟨(R u83 Z1395 83),Z5116,(R Z7758 u61 61),(R u83 Z1395 83)⟩,⟨Z2110,Z5632,Z2110,Z2110⟩,⟨(R u113 Z2924 113),(R Z6398 u61 61),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u3 Z530 3),Z4688,(R Z7339 u75 75),(R u3 Z530 3)⟩,⟨(R u32 Z1578 32),Z5230,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2240 u75 75),Z5744,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3132,Z6590,Z3132,Z3132⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z4910,(R Z7455 u77 77),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u3 Z1774 3),Z5384,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2404 48),(R Z6037 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3399,(R Z6982 u89 89),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3831,(R (R Z7127 u61 61) u89 89),(R u68 Z181 68)⟩,⟨(R u32 Z1206 32),Z5028,Z7665,(R u32 Z1206 32)⟩,⟨Z1998,Z5558,Z1998,Z1998⟩,⟨(R u118 Z2763 118),(R Z6261 u75 75),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R Z352 u67 67),Z4232,Z7254,(R Z352 u67 67)⟩,⟨(R u96 Z1445 96),Z5136,Z7794,(R u96 Z1445 96)⟩,⟨Z2146,Z5657,Z2146,Z2146⟩,⟨Z2984,Z6472,Z2984,Z2984⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4746,(R Z7363 u75 75),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1628 32),Z5260,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2275 112),Z5785,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3181 u61 61),(R Z6626 u61 61),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R u83 Z1016 83),Z4927,(R (R Z7478 u61 61) u77 77),(R u83 Z1016 83)⟩,⟨(R Z1844 u4 4),Z5423,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2436 112),Z6092,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3464,Z7016,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3881,(R Z7151 u61 61),(R u65 Z233 65)⟩,⟨(R u96 Z1244 96),Z5057,(R Z7697 u89 89),(R u96 Z1244 96)⟩,⟨Z2024,Z5585,Z2024,Z2024⟩,⟨Z2796,(R Z6310 u77 77),Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u89 89),Z4436,(R Z7277 u61 61),(R (R (R Z455 u75 75) u77 77) u89 89)⟩,⟨(R Z1514 u89 89),Z5159,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2180,Z5684,Z2180,Z2180⟩,⟨Z3026,(R Z6524 u89 89),Z3026,Z3026⟩⟩,⟨⟨(R Z719 u77 77),Z4769,(R (R Z7394 u61 61) u75 75),(R Z719 u77 77)⟩,⟨(R u96 Z1646 96),Z5296,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2335,Z5825,Z2335,Z2335⟩,⟨(R Z3234 u61 61),(R Z6700 u61 61),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z1070,Z4957,(R Z7513 u89 89),Z1070⟩,⟨(R u68 Z1864 68),Z5449,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u112 Z2472 112),Z6130,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3564,Z7051,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z287,Z4044,(R Z7180 u75 75),Z287⟩,⟨Z1333,Z5077,(R (R Z7731 u61 61) u89 89),Z1333⟩,⟨(R u48 Z2050 48),Z5610,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2838 u115 115),(R Z6359 u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z499,Z4568,(R Z7308 u75 75),Z499⟩,⟨(R u96 Z1546 96),Z5192,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2209,Z5711,Z2209,Z2209⟩,⟨Z3055,Z6560,Z3055,Z3055⟩⟩,⟨⟨(R Z774 u77 77),Z4837,(R (R Z7433 u61 61) u77 77),(R Z774 u77 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5343,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2362 48),Z5855,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6917 u75 75) u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1124,Z4984,Z7537,Z1124⟩,⟨Z1924,Z5476,Z1924,Z1924⟩,⟨(R u113 Z2516 113),(R Z6166 u61 61),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3656,(R Z7072 u77 77),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3758,Z7111,(R u65 Z67 65)⟩,⟨Z1177,Z5010,Z7645,Z1177⟩,⟨(R u118 Z1967 118),Z5515,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R Z2679 u115 115),(R Z6237 u75 75),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z330,Z4168,Z7235,Z330⟩,⟨(R u32 Z1414 32),Z5120,Z7770,(R u32 Z1414 32)⟩,⟨Z2122,Z5638,Z2122,Z2122⟩,⟨(R u113 Z2936 113),(R Z6452 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z581,Z4720,(R (R Z7343 u75 75) u89 89),Z581⟩,⟨(R u32 Z1582 32),Z5238,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2247 48),Z5760,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3139,Z6596,Z3139,Z3139⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4914,(R (R Z7460 u61 61) u77 77),(R (R Z932 u81 81) u114 114)⟩,⟨(R Z1812 u115 115),Z5393,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2408 48),Z6046,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3436,(R Z6989 u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3861,(R Z7136 u61 61),(R u68 Z185 68)⟩,⟨(R u32 Z1215 32),Z5035,Z7671,(R u32 Z1215 32)⟩,⟨Z2007,Z5564,Z2007,Z2007⟩,⟨(R u118 Z2770 118),(R Z6268 u75 75),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R Z374 u4 4),Z4280,Z7258,(R Z374 u4 4)⟩,⟨(R u96 Z1452 96),Z5140,Z7800,(R u96 Z1452 96)⟩,⟨Z2159,Z5665,Z2159,Z2159⟩,⟨(R Z2993 u114 114),Z6484,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z677,Z4751,(R (R Z7369 u61 61) u75 75),Z677⟩,⟨(R u32 Z1632 32),Z5264,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2285 112),Z5797,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3190,Z6644,Z3190,Z3190⟩⟩,⟨⟨(R u83 (R u68 Z1021 68) 83),Z4931,(R Z7486 u77 77),(R u83 (R u68 Z1021 68) 83)⟩,⟨(R u68 Z1848 68),Z5434,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u48 Z2458 48),Z6102,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3510,(R Z7033 u61 61),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z262,Z3885,(R Z7157 u61 61),Z262⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5061,(R (R Z7704 u61 61) u89 89),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2028,Z5590,Z2028,Z2028⟩,⟨Z2815,(R Z6319 u77 77),Z2815,Z2815⟩⟩,⟨⟨Z475,Z4464,(R Z7292 u61 61),Z475⟩,⟨(R (R Z1518 u77 77) u89 89),Z5167,(R (R Z1518 u77 77) u89 89),(R (R Z1518 u77 77) u89 89)⟩,⟨Z2184,Z5691,Z2184,Z2184⟩,⟨Z3032,Z6534,Z3032,Z3032⟩⟩,⟨⟨Z735,Z4774,(R Z7399 u77 77),Z735⟩,⟨(R u96 Z1650 96),Z5304,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2344 u77 77),Z5833,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3249,(R Z6710 u61 61),Z3249,Z3249⟩⟩,⟨⟨Z1084,Z4964,(R (R Z7521 u61 61) u89 89),Z1084⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z5458,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2476 112),Z6136,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3575,(R Z7056 u75 75),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z292,Z4068,(R (R Z7187 u61 61) u75 75),Z292⟩,⟨Z1353,Z5091,Z7737,Z1353⟩,⟨(R u112 Z2065 112),Z5616,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2847,Z6366,Z2847,Z2847⟩⟩,⟨⟨Z506,Z4600,(R Z7312 u75 75),Z506⟩,⟨(R u96 Z1556 96),Z5203,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2214,Z5719,Z2214,Z2214⟩,⟨Z3080,(R Z6568 u61 61),Z3080,Z3080⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4854,(R (R Z7437 u77 77) u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5353,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2376 112),Z5865,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6924 u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u118 Z1128 118),Z4990,(R Z7545 u61 61),(R u118 Z1128 118)⟩,⟨Z1937,Z5487,Z1937,Z1937⟩,⟨Z2645,Z6178,Z2645,Z2645⟩,⟨Z3675,(R Z7080 u77 77),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3688,Z7086,(R u65 Z21 65)⟩,⟨(R u118 Z1137 118),Z4995,Z7561,(R u118 Z1137 118)⟩,⟨Z1951,Z5493,Z1951,Z1951⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z6198,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z297,Z4100,(R Z7199 u77 77),Z297⟩,⟨(R Z1358 u89 89),Z5097,Z7746,(R Z1358 u89 89)⟩,⟨(R u112 Z2074 112),Z5624,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u118 Z2867 118),Z6376,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z511,Z4628,(R Z7318 u75 75),Z511⟩,⟨(R u96 Z1561 96),Z5213,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2227,Z5732,Z2227,Z2227⟩,⟨Z3093,Z6576,Z3093,Z3093⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4900,(R Z7444 u77 77),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1760,Z5374,Z1760,Z1760⟩,⟨(R u112 Z2387 112),(R Z5895 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3339,(R (R Z6945 u61 61) u77 77),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3763,(R Z7117 u61 61),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1190,Z5016,Z7654,Z1190⟩,⟨Z1980,Z5534,Z1980,Z1980⟩,⟨(R u113 Z2718 113),(R Z6248 u75 75),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z341,Z4192,(R Z7241 u89 89),Z341⟩,⟨(R u32 Z1425 32),Z5126,Z7780,(R u32 Z1425 32)⟩,⟨Z2133,Z5647,Z2133,Z2133⟩,⟨Z2962,Z6458,Z2962,Z2962⟩⟩,⟨⟨(R u68 Z605 68),Z4736,(R (R (R Z7352 u61 61) u75 75) u89 89),(R u68 Z605 68)⟩,⟨(R u96 Z1603 96),Z5249,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2255 48),Z5772,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3152,Z6608,Z3152,Z3152⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z4919,(R (R Z7467 u61 61) u77 77),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1820,Z5403,Z1820,Z1820⟩,⟨(R u112 Z2429 112),Z6062,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3454,(R Z7000 u61 61),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z3874,Z7143,(R u68 (R Z190 u67 67) 68)⟩,⟨(R u96 Z1229 96),Z5042,(R Z7687 u61 61),(R u96 Z1229 96)⟩,⟨Z2017,Z5570,Z2017,Z2017⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6288 u75 75),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨(R u68 Z380 68),Z4336,(R Z7264 u61 61),(R u68 Z380 68)⟩,⟨Z1477,Z5146,Z7820,Z1477⟩,⟨Z2170,Z5672,Z2170,Z2170⟩,⟨Z2999,(R Z6496 u89 89),Z2999,Z2999⟩⟩,⟨⟨Z694,Z4760,(R (R Z7376 u61 61) u75 75),Z694⟩,⟨(R u32 Z1638 32),Z5272,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2313,Z5810,Z2313,Z2313⟩,⟨(R u118 Z3201 118),Z6660,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R u68 Z1031 68),Z4936,Z7504,(R u68 Z1031 68)⟩,⟨(R u68 Z1854 68),Z5439,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u48 Z2463 48),Z6113,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3530,(R Z7042 u89 89),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z275,Z3992,(R Z7172 u61 61),Z275⟩,⟨Z1316,Z5066,(R Z7712 u89 89),Z1316⟩,⟨(R u48 Z2038 48),Z5598,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2827,(R Z6342 u77 77),Z2827,Z2827⟩⟩,⟨⟨Z488,Z4512,(R (R Z7298 u75 75) u77 77),Z488⟩,⟨(R u32 Z1523 32),Z5178,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2189,Z5697,Z2189,Z2189⟩,⟨Z3044,Z6542,Z3044,Z3044⟩⟩,⟨⟨Z740,Z4800,(R Z7404 u77 77),Z740⟩,⟨(R u96 Z1655 96),Z5314,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2349 48),Z5840,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3260,Z6894,Z3260,Z3260⟩⟩,⟨⟨(R Z1094 u81 81),Z4973,Z7528,(R Z1094 u81 81)⟩,⟨Z1901,Z5466,Z1901,Z1901⟩,⟨(R u112 Z2481 112),Z6148,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3616,(R Z7061 u75 75),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3716,Z7092,(R u65 Z32 65)⟩,⟨Z1142,Z5001,(R Z7634 u89 89),Z1142⟩,⟨(R u118 Z1956 118),Z5499,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2672,Z6212,Z2672,Z2672⟩⟩,⟨⟨(R u3 Z307 3),Z4140,Z7206,(R u3 Z307 3)⟩,⟨(R Z1382 u19 19),Z5104,Z7751,(R Z1382 u19 19)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z5629,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u118 Z2879 118),Z6389,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u3 Z520 3),Z4668,(R Z7334 u75 75),(R u3 Z520 3)⟩,⟨(R u32 Z1574 32),Z5220,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2237 u75 75),Z5738,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3101,Z6585,Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z4907,(R (R Z7452 u61 61) u77 77),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨Z1765,Z5381,Z1765,Z1765⟩,⟨Z2401,Z6029,Z2401,Z2401⟩,⟨Z3394,Z6975,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3828,(R Z7121 u89 89),(R u68 Z178 68)⟩,⟨Z1194,Z5022,Z7660,Z1194⟩,⟨Z1993,Z5548,Z1993,Z1993⟩,⟨(R u113 Z2725 113),(R Z6257 u75 75),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z348 u67 67),Z4216,Z7248,(R Z348 u67 67)⟩,⟨(R u32 Z1432 32),Z5131,Z7785,(R u32 Z1432 32)⟩,⟨Z2138,Z5653,Z2138,Z2138⟩,⟨Z2975,Z6464,Z2975,Z2975⟩⟩,⟨⟨Z622,Z4742,(R Z7359 u75 75),Z622⟩,⟨(R u96 Z1607 96),Z5257,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2269 112),Z5777,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3157,Z6620,Z3157,Z3157⟩⟩,⟨⟨(R (R Z1010 u4 4) u19 19),Z4923,(R (R Z7473 u61 61) u77 77),(R (R Z1010 u4 4) u19 19)⟩,⟨Z1839,Z5411,Z1839,Z1839⟩,⟨(R u112 Z2433 112),Z6070,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3460,Z7006,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3878,Z7148,(R u65 Z226 65)⟩,⟨(R u96 Z1238 96),Z5050,(R Z7693 u89 89),(R u96 Z1238 96)⟩,⟨Z2021,Z5581,Z2021,Z2021⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z6294 u77 77),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨(R u68 Z392 68),Z4404,Z7272,(R u68 Z392 68)⟩,⟨Z1501,Z5155,(R Z7851 u61 61),Z1501⟩,⟨Z2177,Z5679,Z2177,Z2177⟩,⟨Z3018,(R Z6505 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z715,Z4765,(R (R Z7382 u61 61) u75 75),Z715⟩,⟨(R u96 Z1643 96),Z5292,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2327,Z5817,Z2327,Z2327⟩,⟨Z3207,Z6692,Z3207,Z3207⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z4953,Z7510,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u68 Z1859 68),Z5444,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u48 Z2468 48),Z6124,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3536,Z7046,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z282,Z4024,(R (R Z7177 u75 75) u89 89),Z282⟩,⟨Z1328,Z5070,(R (R Z7717 u61 61) u89 89),Z1328⟩,⟨(R u48 Z2045 48),Z5603,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2834 u115 115),Z6353,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z495,Z4548,(R (R Z7304 u75 75) u77 77),Z495⟩,⟨(R u32 Z1533 32),Z5185,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2203,Z5706,Z2203,Z2203⟩,⟨(R Z3051 u115 115),Z6556,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z4828,(R (R Z7410 u61 61) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5336,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2359 48),Z5846,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6907,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1119 u54 54),Z4980,Z7533,(R Z1119 u54 54)⟩,⟨Z1920,Z5472,Z1920,Z1920⟩,⟨(R u112 Z2485 112),Z6160,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3620,(R Z7068 u77 77),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3735,Z7108,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1172,Z5006,(R (R Z7642 u61 61) u89 89),Z1172⟩,⟨(R u118 Z1960 118),Z5506,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2676 u114 114) u115 115),Z6224,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z320,Z4156,Z7228,Z320⟩,⟨(R u83 Z1404 83),Z5117,Z7763,(R u83 Z1404 83)⟩,⟨Z2113,Z5633,Z2113,Z2113⟩,⟨(R u113 Z2927 113),(R Z6400 u61 61),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z531,Z4692,(R Z7340 u75 75),Z531⟩,⟨(R u32 Z1579 32),Z5233,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2241 u75 75),Z5745,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3134,Z6591,Z3134,Z3134⟩⟩,⟨⟨Z920,Z4911,(R Z7457 u77 77),Z920⟩,⟨(R u3 Z1783 3),Z5385,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2405 48),(R Z6038 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3432,(R Z6983 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3832,Z7128,(R u68 Z182 68)⟩,⟨(R u32 Z1209 32),Z5029,(R Z7666 u61 61),(R u32 Z1209 32)⟩,⟨Z2002,Z5560,Z2002,Z2002⟩,⟨(R u118 Z2764 118),(R Z6262 u75 75),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z353,Z4236,Z7255,Z353⟩,⟨(R u96 Z1446 96),Z5137,(R Z7795 u61 61),(R u96 Z1446 96)⟩,⟨Z2156,Z5658,Z2156,Z2156⟩,⟨Z2985,Z6480,Z2985,Z2985⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4747,(R Z7366 u75 75),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1629 32),Z5261,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2279 112),Z5788,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3182 u54 54) u61 61),(R Z6628 u61 61),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨(R u83 Z1017 83),Z4928,(R Z7483 u77 77),(R u83 Z1017 83)⟩,⟨Z1845,Z5431,Z1845,Z1845⟩,⟨(R u112 Z2437 112),(R Z6097 u61 61),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3465,Z7018,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3882,Z7152,(R u65 Z239 65)⟩,⟨(R u96 Z1245 96),Z5058,(R Z7698 u89 89),(R u96 Z1245 96)⟩,⟨Z2025,Z5587,Z2025,Z2025⟩,⟨Z2797,(R Z6314 u77 77),Z2797,Z2797⟩⟩,⟨⟨Z459,Z4440,Z7280,Z459⟩,⟨(R (R Z1515 u77 77) u89 89),Z5160,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2181,Z5685,Z2181,Z2181⟩,⟨Z3028,(R Z6525 u89 89),Z3028,Z3028⟩⟩,⟨⟨(R Z720 u77 77),Z4770,(R Z7395 u75 75),(R Z720 u77 77)⟩,⟨(R u96 Z1647 96),Z5298,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2338,Z5826,Z2338,Z2338⟩,⟨(R Z3235 u61 61),Z6701,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z1071,Z4959,(R Z7514 u89 89),Z1071⟩,⟨Z1865,Z5453,Z1865,Z1865⟩,⟨(R u112 Z2473 112),Z6132,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3566,(R Z7052 u61 61),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z288,Z4048,(R Z7181 u75 75),Z288⟩,⟨Z1347,Z5083,(R (R Z7732 u61 61) u89 89),Z1347⟩,⟨(R u112 Z2058 112),Z5611,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2839 u115 115),Z6361,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z500,Z4584,(R (R Z7309 u75 75) u89 89),Z500⟩,⟨(R u96 Z1547 96),Z5194,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2210,Z5712,Z2210,Z2210⟩,⟨Z3075,Z6561,Z3075,Z3075⟩⟩,⟨⟨(R Z775 u75 75),Z4840,(R (R Z7434 u77 77) u89 89),(R Z775 u75 75)⟩,⟨Z1712,Z5347,Z1712,Z1712⟩,⟨(R u48 Z2363 48),Z5857,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6918 u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u118 Z1125 118),Z4985,(R Z7538 u61 61),(R u118 Z1125 118)⟩,⟨Z1925,Z5480,Z1925,Z1925⟩,⟨(R u113 Z2518 113),(R Z6168 u61 61),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3658,(R Z7073 u77 77),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3759,Z7112,(R u65 Z68 65)⟩,⟨(R u83 Z1180 83),Z5011,Z7649,(R u83 Z1180 83)⟩,⟨(R u118 Z1969 118),Z5516,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6238 u75 75),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z334,Z4172,Z7236,Z334⟩,⟨(R u32 Z1418 32),Z5121,Z7773,(R u32 Z1418 32)⟩,⟨Z2125,Z5641,Z2125,Z2125⟩,⟨(R Z2942 u89 89),Z6453,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z586 u4 4),Z4732,(R (R Z7344 u75 75) u89 89),(R Z586 u4 4)⟩,⟨(R u96 Z1599 96),Z5240,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2248 48),Z5764,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3141,(R Z6597 u61 61),Z3141,Z3141⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4915,(R Z7461 u77 77),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5394,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2409 48),Z6048,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3437,(R Z6990 u89 89),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3862,Z7137,(R u68 Z186 68)⟩,⟨(R u32 Z1216 32),Z5036,(R Z7672 u61 61),(R u32 Z1216 32)⟩,⟨Z2010,Z5565,Z2010,Z2010⟩,⟨(R u118 Z2774 118),(R Z6272 u75 75),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z375 u4 4),Z4288,Z7259,(R Z375 u4 4)⟩,⟨(R u96 Z1456 96),Z5141,Z7804,(R u96 Z1456 96)⟩,⟨Z2162,Z5666,Z2162,Z2162⟩,⟨(R Z2994 u114 114),Z6488,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z678,Z4752,(R Z7370 u75 75),Z678⟩,⟨(R u32 Z1633 32),Z5265,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2286 112),Z5800,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3191,Z6648,Z3191,Z3191⟩⟩,⟨⟨(R u83 Z1022 83),Z4932,(R (R Z7487 u61 61) u77 77),(R u83 Z1022 83)⟩,⟨Z1850,Z5435,Z1850,Z1850⟩,⟨(R u48 Z2459 48),(R Z6106 u75 75),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3512,(R Z7037 u75 75),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z263,Z3886,Z7159,Z263⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5062,(R Z7705 u89 89),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2029,Z5591,Z2029,Z2029⟩,⟨Z2816,(R Z6322 u77 77),Z2816,Z2816⟩⟩,⟨⟨Z478,Z4468,(R (R Z7293 u75 75) u77 77),Z478⟩,⟨Z1519,Z5172,Z1519,Z1519⟩,⟨Z2185,Z5692,Z2185,Z2185⟩,⟨Z3035,Z6535,Z3035,Z3035⟩⟩,⟨⟨Z736,Z4775,(R (R Z7400 u77 77) u89 89),Z736⟩,⟨(R u96 Z1651 96),Z5305,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2345 u77 77),Z5834,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3251,(R Z6712 u61 61),Z3251,Z3251⟩⟩,⟨⟨(R Z1089 u81 81),Z4966,Z7522,(R Z1089 u81 81)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z5459,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2477 112),Z6138,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3579,(R (R Z7057 u75 75) u89 89),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z293,Z4080,(R Z7188 u77 77),Z293⟩,⟨(R Z1354 u89 89),Z5092,Z7738,(R Z1354 u89 89)⟩,⟨(R u112 Z2067 112),Z5618,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2861 u54 54),Z6367,(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z507,Z4604,(R Z7313 u75 75),Z507⟩,⟨(R u96 Z1557 96),Z5208,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2217,Z5720,Z2217,Z2217⟩,⟨Z3081,Z6570,Z3081,Z3081⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4861,(R (R Z7438 u77 77) u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5357,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2377 112),Z5868,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3331,(R Z6925 u75 75),Z3331,Z3331⟩⟩,⟨⟨Z1129,Z4991,Z7548,Z1129⟩,⟨Z1942,Z5488,Z1942,Z1942⟩,⟨Z2646,Z6185,Z2646,Z2646⟩,⟨Z3677,(R (R Z7081 u61 61) u77 77),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3708,Z7087,(R u65 Z23 65)⟩,⟨(R u118 Z1139 118),Z4996,Z7562,(R u118 Z1139 118)⟩,⟨(R u118 Z1953 118),Z5494,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6199,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z299,Z4120,(R Z7200 u77 77),Z299⟩,⟨Z1359,Z5099,(R Z7747 u61 61),Z1359⟩,⟨(R u112 Z2076 112),Z5625,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u118 Z2869 118),Z6377,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u3 Z517 3),Z4632,(R (R Z7319 u61 61) u75 75),(R u3 Z517 3)⟩,⟨Z1570,Z5214,Z1570,Z1570⟩,⟨Z2229,Z5733,Z2229,Z2229⟩,⟨Z3094,Z6577,Z3094,Z3094⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4904,(R Z7445 u77 77),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1761 u114 114),Z5375,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2388 112),Z5942,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3343,Z6949,Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3764,(R Z7118 u89 89),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u83 Z1191 83),Z5019,Z7657,(R u83 Z1191 83)⟩,⟨Z1989,Z5537,Z1989,Z1989⟩,⟨(R u113 Z2719 113),(R (R Z6250 u75 75) u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z342,Z4196,(R Z7245 u89 89),Z342⟩,⟨(R u32 Z1426 32),Z5127,(R Z7781 u61 61),(R u32 Z1426 32)⟩,⟨Z2134,Z5649,Z2134,Z2134⟩,⟨Z2965,Z6460,Z2965,Z2965⟩⟩,⟨⟨(R u68 Z606 68),Z4737,(R Z7353 u75 75),(R u68 Z606 68)⟩,⟨(R u96 Z1604 96),Z5251,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2259 48),Z5773,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3153,Z6613,Z3153,Z3153⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z4920,(R Z7470 u77 77),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1821,Z5404,Z1821,Z1821⟩,⟨(R u112 Z2430 112),Z6063,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3455,Z7001,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z3875,(R Z7144 u61 61),(R u68 (R Z191 u67 67) 68)⟩,⟨(R u96 Z1232 96),Z5045,(R Z7688 u89 89),(R u96 Z1232 96)⟩,⟨Z2018,Z5571,Z2018,Z2018⟩,⟨(R u118 (R Z2782 u114 114) 118),(R (R Z6290 u61 61) u75 75),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨(R u68 Z385 68),Z4344,Z7265,(R u68 Z385 68)⟩,⟨Z1480,Z5147,(R Z7822 u61 61),Z1480⟩,⟨Z2171,Z5673,Z2171,Z2171⟩,⟨Z3005,(R Z6498 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z695,Z4761,(R Z7379 u75 75),Z695⟩,⟨(R u32 Z1639 32),Z5278,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R Z2318 u61 61),Z5813,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u118 Z3202 118),Z6661,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z1042,Z4940,Z7505,Z1042⟩,⟨Z1856,Z5440,Z1856,Z1856⟩,⟨(R u48 Z2464 48),Z6114,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3531,Z7043,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z276,Z4000,(R (R Z7173 u75 75) u77 77),Z276⟩,⟨Z1317,Z5067,(R Z7714 u89 89),Z1317⟩,⟨(R u48 Z2039 48),Z5599,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2828,(R Z6344 u77 77),Z2828,Z2828⟩⟩,⟨⟨Z489,Z4516,(R (R Z7299 u75 75) u77 77),Z489⟩,⟨(R u32 Z1530 32),Z5181,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2192,Z5700,Z2192,Z2192⟩,⟨(R Z3046 u115 115),Z6543,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z747,Z4808,(R Z7405 u77 77),Z747⟩,⟨(R u96 Z1656 96),Z5330,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2350 48),Z5841,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3261,Z6898,Z3261,Z3261⟩⟩,⟨⟨Z1095,Z4974,(R Z7530 u61 61),Z1095⟩,⟨Z1906,Z5467,Z1906,Z1906⟩,⟨(R u112 Z2482 112),Z6153,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3617,(R Z7065 u75 75),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3719,Z7093,(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1148,Z5003,(R Z7635 u89 89),Z1148⟩,⟨Z1957,Z5501,Z1957,Z1957⟩,⟨Z2673,Z6220,Z2673,Z2673⟩⟩,⟨⟨Z308,Z4144,Z7207,Z308⟩,⟨Z1383,Z5110,Z7752,Z1383⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z5630,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2891,Z6392,Z2891,Z2891⟩⟩,⟨⟨Z522,Z4672,(R Z7335 u75 75),Z522⟩,⟨(R u32 Z1575 32),Z5222,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2238 u75 75),Z5742,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3103,Z6588,Z3103,Z3103⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z4908,(R Z7453 u77 77),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1770,Z5382,Z1770,Z1770⟩,⟨(R u48 Z2402 48),Z6030,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3395,Z6979,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3829,(R Z7125 u89 89),(R u68 Z179 68)⟩,⟨Z1198,Z5024,Z7661,Z1198⟩,⟨Z1996,Z5550,Z1996,Z1996⟩,⟨(R u113 Z2726 113),(R Z6258 u75 75),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z349 u67 67),Z4220,Z7249,(R Z349 u67 67)⟩,⟨(R u96 Z1440 96),Z5132,Z7791,(R u96 Z1440 96)⟩,⟨Z2144,Z5654,Z2144,Z2144⟩,⟨Z2978,Z6465,Z2978,Z2978⟩⟩,⟨⟨Z628,Z4743,(R (R Z7361 u61 61) u75 75),Z628⟩,⟨(R u96 Z1608 96),Z5258,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2273 112),Z5781,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3179 u54 54) u61 61),Z6624,(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z1014 u4 4) u19 19),Z4924,(R Z7476 u77 77),(R (R Z1014 u4 4) u19 19)⟩,⟨(R Z1840 u4 4),Z5414,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u112 Z2434 112),Z6088,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3462,(R Z7008 u61 61),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3879,Z7149,(R u65 Z227 65)⟩,⟨(R u96 Z1241 96),Z5053,(R Z7694 u89 89),(R u96 Z1241 96)⟩,⟨Z2022,Z5583,Z2022,Z2022⟩,⟨Z2787,(R Z6301 u77 77),Z2787,Z2787⟩⟩,⟨⟨Z403,Z4416,Z7275,Z403⟩,⟨Z1507,Z5156,Z1507,Z1507⟩,⟨Z2178,Z5680,Z2178,Z2178⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z6508 u89 89),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z716,Z4767,(R (R Z7387 u61 61) u75 75),Z716⟩,⟨(R u96 Z1644 96),Z5293,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2329,Z5822,Z2329,Z2329⟩,⟨Z3228,Z6696,Z3228,Z3228⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z4954,(R Z7511 u61 61),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u68 Z1860 68),Z5445,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u48 Z2469 48),(R Z6126 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3540,Z7047,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z283,Z4028,(R Z7178 u75 75),Z283⟩,⟨Z1329,Z5071,(R Z7727 u89 89),Z1329⟩,⟨(R u48 Z2047 48),Z5606,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2835 u115 115),Z6356,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z497,Z4556,(R (R Z7305 u75 75) u77 77),Z497⟩,⟨(R u32 Z1534 32),Z5186,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2204,Z5707,Z2204,Z2204⟩,⟨Z3052,Z6557,Z3052,Z3052⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z4831,(R Z7425 u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5337,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2360 48),Z5849,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6908,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z1121 u54 54),Z4981,Z7535,(R Z1121 u54 54)⟩,⟨Z1922,Z5474,Z1922,Z1922⟩,⟨(R u112 Z2487 112),Z6162,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3653,(R Z7070 u77 77),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3739,Z7109,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1173 u19 19),Z5007,Z7643,(R Z1173 u19 19)⟩,⟨(R u118 Z1962 118),Z5508,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6230 u61 61),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z328,Z4160,Z7229,Z328⟩,⟨(R (R Z1409 u75 75) u89 89),Z5118,(R Z7768 u61 61),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2115,Z5636,Z2115,Z2115⟩,⟨(R u113 Z2930 113),(R Z6449 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u3 Z532 3),Z4708,(R Z7341 u75 75),(R u3 Z532 3)⟩,⟨(R u32 Z1580 32),Z5235,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2242,Z5746,Z2242,Z2242⟩,⟨Z3137,Z6592,Z3137,Z3137⟩⟩,⟨⟨(R Z930 u81 81),Z4912,(R Z7458 u77 77),(R Z930 u81 81)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5389,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2406 48),(R Z6041 u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3433,(R Z6984 u89 89),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3859,Z7130,(R u68 Z183 68)⟩,⟨(R u32 Z1210 32),Z5030,Z7669,(R u32 Z1210 32)⟩,⟨Z2004,Z5562,Z2004,Z2004⟩,⟨(R u118 Z2768 118),(R Z6264 u75 75),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z356,Z4248,(R Z7256 u61 61),Z356⟩,⟨(R u96 Z1450 96),Z5138,(R Z7796 u61 61),(R u96 Z1450 96)⟩,⟨Z2157,Z5662,Z2157,Z2157⟩,⟨Z2988,Z6481,Z2988,Z2988⟩⟩,⟨⟨Z671,Z4748,(R Z7367 u75 75),Z671⟩,⟨(R u32 Z1630 32),Z5262,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2280 112),Z5795,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3184 u54 54),Z6640,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u83 (R u68 Z1018 68) 83),Z4929,(R Z7484 u77 77),(R u83 (R u68 Z1018 68) 83)⟩,⟨Z1846,Z5432,Z1846,Z1846⟩,⟨(R u48 Z2456 48),(R Z6098 u61 61),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3467,Z7019,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z247,Z3883,Z7155,Z247⟩,⟨(R u96 Z1247 96),Z5059,(R Z7702 u89 89),(R u96 Z1247 96)⟩,⟨Z2026,Z5588,Z2026,Z2026⟩,⟨Z2807,(R Z6315 u77 77),Z2807,Z2807⟩⟩,⟨⟨Z471,Z4444,(R Z7282 u61 61),Z471⟩,⟨(R Z1516 u77 77),Z5163,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨Z2182,Z5686,Z2182,Z2182⟩,⟨Z3029,(R (R Z6530 u61 61) u89 89),Z3029,Z3029⟩⟩,⟨⟨(R Z721 u77 77),Z4771,(R (R Z7396 u61 61) u75 75),(R Z721 u77 77)⟩,⟨(R u96 Z1648 96),Z5301,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2342,Z5827,Z2342,Z2342⟩,⟨Z3236,Z6704,Z3236,Z3236⟩⟩,⟨⟨Z1077,Z4960,(R Z7515 u89 89),Z1077⟩,⟨Z1871,Z5454,Z1871,Z1871⟩,⟨(R u112 Z2474 112),Z6133,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3569,(R (R Z7053 u75 75) u77 77),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z289,Z4056,(R Z7185 u75 75),Z289⟩,⟨Z1350,Z5089,Z7733,Z1350⟩,⟨(R u112 Z2061 112),Z5612,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2840,Z6364,Z2840,Z2840⟩⟩,⟨⟨Z501,Z4588,(R Z7310 u75 75),Z501⟩,⟨(R u96 Z1548 96),Z5197,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2211,Z5716,Z2211,Z2211⟩,⟨Z3077,Z6564,Z3077,Z3077⟩⟩,⟨⟨Z777,Z4843,(R (R Z7435 u77 77) u89 89),Z777⟩,⟨Z1723,Z5351,Z1723,Z1723⟩,⟨(R u48 Z2364 48),Z5859,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6920 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1126,Z4986,Z7539,Z1126⟩,⟨Z1929,Z5483,Z1929,Z1929⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R Z6170 u75 75),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,⟨Z3660,(R Z7075 u77 77),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3760,Z7114,(R u65 Z69 65)⟩,⟨(R u83 Z1185 83),Z5012,(R Z7651 u61 61),(R u83 Z1185 83)⟩,⟨(R u118 Z1970 118),Z5518,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6240 u75 75),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z335,Z4176,(R Z7237 u61 61),Z335⟩,⟨(R u32 Z1419 32),Z5122,Z7774,(R u32 Z1419 32)⟩,⟨Z2128,Z5642,Z2128,Z2128⟩,⟨Z2946,Z6454,Z2946,Z2946⟩⟩,⟨⟨Z588,Z4733,(R (R Z7345 u75 75) u89 89),Z588⟩,⟨(R u96 Z1600 96),Z5241,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2249 48),Z5765,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3143,(R Z6599 u61 61),Z3143,Z3143⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4916,(R Z7462 u77 77),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5397,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2410 48),Z6053,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3439,(R (R Z6991 u61 61) u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3863,Z7138,(R u68 Z187 68)⟩,⟨(R u32 Z1218 32),Z5037,(R Z7677 u61 61),(R u32 Z1218 32)⟩,⟨Z2014,Z5566,Z2014,Z2014⟩,⟨(R u118 Z2775 118),(R Z6282 u75 75),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z377,Z4296,Z7261,Z377⟩,⟨(R u96 Z1457 96),Z5143,Z7806,(R u96 Z1457 96)⟩,⟨Z2164,Z5667,Z2164,Z2164⟩,⟨(R Z2996 u114 114),(R Z6490 u61 61),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z679,Z4754,(R Z7373 u75 75),Z679⟩,⟨(R u32 Z1634 32),Z5266,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2287 112),Z5801,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u118 Z3192 118),(R Z6649 u61 61),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R u83 (R u68 Z1023 68) 83),Z4933,(R (R Z7488 u61 61) u77 77),(R u83 (R u68 Z1023 68) 83)⟩,⟨(R u68 Z1851 68),Z5436,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u48 Z2460 48),(R Z6108 u75 75),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3514,(R Z7038 u77 77),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z267,Z3980,(R Z7169 u61 61),Z267⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5063,(R Z7709 u89 89),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2030,Z5592,Z2030,Z2030⟩,⟨Z2821,(R Z6324 u77 77),Z2821,Z2821⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4476,(R (R Z7295 u75 75) u77 77),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1520 32),Z5173,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2186,Z5693,Z2186,Z2186⟩,⟨Z3037,Z6538,Z3037,Z3037⟩⟩,⟨⟨Z737,Z4777,(R Z7401 u77 77),Z737⟩,⟨(R u96 Z1652 96),Z5306,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2346 u77 77),Z5836,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3253,(R Z6886 u77 77),Z3253,Z3253⟩⟩,⟨⟨(R Z1090 u81 81),Z4968,Z7523,(R Z1090 u81 81)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z5460,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2478 112),Z6140,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3596,(R Z7058 u75 75),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z294,Z4084,(R Z7192 u77 77),Z294⟩,⟨(R Z1355 u89 89),Z5093,(R Z7740 u61 61),(R Z1355 u89 89)⟩,⟨(R u112 Z2070 112),Z5619,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2864 u54 54),Z6370,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z508,Z4616,(R Z7314 u75 75),Z508⟩,⟨(R u96 Z1558 96),Z5209,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2218,Z5723,Z2218,Z2218⟩,⟨Z3086,Z6572,Z3086,Z3086⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4875,(R (R Z7441 u77 77) u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5362,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2378 112),Z5870,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3333,(R (R Z6931 u61 61) u75 75),Z3333,Z3333⟩⟩,⟨⟨(R u118 Z1130 118),Z4992,Z7549,(R u118 Z1130 118)⟩,⟨Z1946,Z5489,Z1946,Z1946⟩,⟨Z2647,Z6193,Z2647,Z2647⟩,⟨Z3679,Z7083,Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3710,Z7088,(R u65 Z28 65)⟩,⟨(R u118 Z1140 118),Z4997,(R Z7563 u61 61),(R u118 Z1140 118)⟩,⟨Z1954,Z5497,Z1954,Z1954⟩,⟨(R (R Z2653 u51 51) u180 180),Z6205,(R (R Z2653 u51 51) u180 180),(R (R Z2653 u51 51) u180 180)⟩⟩,⟨⟨Z300,Z4124,(R (R Z7201 u61 61) u77 77),Z300⟩,⟨Z1360,Z5100,Z7748,Z1360⟩,⟨Z2083,Z5626,Z2083,Z2083⟩,⟨(R u118 Z2870 118),Z6380,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z518,Z4652,(R (R Z7332 u75 75) u89 89),Z518⟩,⟨Z1572,Z5215,Z1572,Z1572⟩,⟨Z2232,Z5736,Z2232,Z2232⟩,⟨Z3099,Z6578,Z3099,Z3099⟩⟩,⟨⟨Z883,Z4905,(R Z7446 u77 77),Z883⟩,⟨(R Z1762 u114 114),Z5376,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2389 112),Z5943,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3392,Z6950,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3826,(R Z7119 u89 89),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u83 Z1192 83),Z5020,Z7658,(R u83 Z1192 83)⟩,⟨Z1990,Z5543,Z1990,Z1990⟩,⟨(R u113 Z2720 113),(R Z6253 u75 75),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z346,Z4204,(R Z7246 u89 89),Z346⟩,⟨(R u32 Z1430 32),Z5128,Z7783,(R u32 Z1430 32)⟩,⟨Z2135,Z5651,Z2135,Z2135⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z6461,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z614 u75 75),Z4738,(R Z7354 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1605 96),Z5253,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2260 48),Z5775,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3155,Z6616,Z3155,Z3155⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z4921,(R Z7471 u77 77),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1824,Z5405,Z1824,Z1824⟩,⟨(R u112 Z2431 112),Z6065,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3456,Z7002,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3876,Z7145,(R u68 (R Z192 u67 67) 68)⟩,⟨(R u96 Z1235 96),Z5046,(R Z7689 u89 89),(R u96 Z1235 96)⟩,⟨Z2019,Z5575,Z2019,Z2019⟩,⟨(R u118 (R Z2783 u114 114) 118),(R (R Z6292 u61 61) u75 75),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨(R u68 Z386 68),Z4352,Z7266,(R u68 Z386 68)⟩,⟨Z1483,Z5150,Z7827,Z1483⟩,⟨Z2172,Z5674,Z2172,Z2172⟩,⟨Z3006,(R Z6500 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z697,Z4762,(R Z7380 u75 75),Z697⟩,⟨(R u32 Z1640 32),Z5280,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R Z2319 u61 61),Z5815,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3203,Z6664,Z3203,Z3203⟩⟩,⟨⟨Z1044,Z4946,Z7508,Z1044⟩,⟨(R u68 Z1857 68),Z5441,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u48 Z2466 48),Z6121,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3533,Z7044,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z277,Z4008,(R Z7174 u75 75),Z277⟩,⟨Z1324,Z5068,(R Z7715 u89 89),Z1324⟩,⟨(R u48 Z2041 48),Z5601,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2829,(R (R Z6346 u61 61) u77 77),Z2829,Z2829⟩⟩,⟨⟨Z491,Z4520,(R (R Z7300 u75 75) u77 77),Z491⟩,⟨(R u32 Z1531 32),Z5183,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2199,Z5701,Z2199,Z2199⟩,⟨(R Z3047 u115 115),Z6545,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z748,Z4811,(R Z7408 u77 77),Z748⟩,⟨(R u96 Z1657 96),Z5331,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2351 48),Z5842,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3262,Z6899,Z3262,Z3262⟩⟩,⟨⟨Z1101,Z4977,Z7531,Z1101⟩,⟨Z1918,Z5468,Z1918,Z1918⟩,⟨(R u112 Z2483 112),Z6156,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3618,(R Z7066 u75 75),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3721,(R Z7094 u61 61),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1164,Z5004,(R Z7636 u89 89),Z1164⟩,⟨(R u118 Z1958 118),Z5502,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2674,Z6221,Z2674,Z2674⟩⟩,⟨⟨Z309,Z4148,Z7208,Z309⟩,⟨(R Z1385 u19 19),Z5115,(R Z7753 u61 61),(R Z1385 u19 19)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z5631,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2921 113),Z6393,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u3 Z529 3),Z4676,(R Z7336 u75 75),(R u3 Z529 3)⟩,⟨(R u32 Z1576 32),Z5224,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2239 u75 75),Z5743,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3104,Z6589,Z3104,Z3104⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z4909,(R Z7454 u77 77),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u3 Z1772 3),Z5383,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u48 Z2403 48),Z6034,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3397,(R Z6981 u61 61),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3830,(R Z7126 u89 89),(R u68 Z180 68)⟩,⟨(R u32 Z1203 32),Z5027,Z7664,(R u32 Z1203 32)⟩,⟨Z1997,Z5554,Z1997,Z1997⟩,⟨(R u118 Z2762 118),(R Z6260 u75 75),(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R Z351 u67 67),Z4228,Z7250,(R Z351 u67 67)⟩,⟨(R u96 Z1444 96),Z5133,(R Z7793 u61 61),(R u96 Z1444 96)⟩,⟨Z2145,Z5656,Z2145,Z2145⟩,⟨Z2982,Z6468,Z2982,Z2982⟩⟩,⟨⟨Z634,Z4744,(R Z7362 u75 75),Z634⟩,⟨(R u32 Z1627 32),Z5259,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2274 112),Z5782,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3180 u54 54) u61 61),(R Z6625 u61 61),(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨(R Z1015 u4 4),Z4926,(R Z7477 u77 77),(R Z1015 u4 4)⟩,⟨(R Z1843 u4 4),Z5418,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2435 112),Z6090,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3463,(R Z7015 u61 61),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3880,Z7150,(R u65 Z232 65)⟩,⟨(R u96 Z1242 96),Z5056,(R (R Z7696 u61 61) u89 89),(R u96 Z1242 96)⟩,⟨Z2023,Z5584,Z2023,Z2023⟩,⟨Z2795,(R (R Z6306 u77 77) u89 89),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z441 65),Z4432,Z7276,(R u65 Z441 65)⟩,⟨(R (R Z1513 u77 77) u89 89),Z5158,(R (R Z1513 u77 77) u89 89),(R (R Z1513 u77 77) u89 89)⟩,⟨Z2179,Z5681,Z2179,Z2179⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z6512 u89 89),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z718 u77 77),Z4768,(R Z7392 u75 75),(R Z718 u77 77)⟩,⟨(R u96 Z1645 96),Z5295,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2332,Z5824,Z2332,Z2332⟩,⟨(R Z3233 u61 61),(R Z6697 u61 61),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z4956,(R Z7512 u89 89),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u68 Z1863 68),Z5447,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u48 Z2471 48),Z6129,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3543,Z7050,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z286,Z4032,(R Z7179 u75 75),Z286⟩,⟨Z1330,Z5072,(R (R Z7729 u61 61) u89 89),Z1330⟩,⟨(R u48 Z2048 48),Z5607,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2836 u115 115),(R Z6357 u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z498,Z4564,(R (R (R Z7306 u61 61) u75 75) u77 77),Z498⟩,⟨(R u32 Z1535 32),Z5189,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2205,Z5710,Z2205,Z2205⟩,⟨Z3054,Z6558,Z3054,Z3054⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z4833,(R Z7431 u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5342,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2361 48),Z5852,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6914,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1122,Z4982,Z7536,Z1122⟩,⟨Z1923,Z5475,Z1923,Z1923⟩,⟨(R u113 Z2515 113),Z6164,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3654,(R (R Z7071 u77 77) u89 89),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3741,Z7110,(R u65 Z66 65)⟩,⟨(R u83 Z1175 83),Z5008,Z7644,(R u83 Z1175 83)⟩,⟨(R u118 Z1966 118),Z5513,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z6234 u75 75) u77 77),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z329,Z4164,Z7231,Z329⟩,⟨Z1413,Z5119,Z7769,Z1413⟩,⟨Z2121,Z5637,Z2121,Z2121⟩,⟨(R u113 Z2933 113),(R Z6450 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z535 u9 9) u139 139),Z4716,(R (R Z7342 u61 61) u75 75),(R (R Z535 u9 9) u139 139)⟩,⟨(R u32 Z1581 32),Z5236,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2243 48),Z5749,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3138,Z6594,Z3138,Z3138⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4913,(R Z7459 u77 77),(R (R Z931 u81 81) u114 114)⟩,⟨Z1796,Z5391,Z1796,Z1796⟩,⟨(R u48 Z2407 48),(R Z6042 u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3434,(R Z6985 u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3860,Z7134,(R u68 Z184 68)⟩,⟨(R u32 Z1212 32),Z5034,Z7670,(R u32 Z1212 32)⟩,⟨Z2006,Z5563,Z2006,Z2006⟩,⟨(R u118 Z2769 118),(R Z6266 u75 75),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z357,Z4276,Z7257,Z357⟩,⟨(R u96 Z1451 96),Z5139,Z7797,(R u96 Z1451 96)⟩,⟨Z2158,Z5663,Z2158,Z2158⟩,⟨Z2991,Z6482,Z2991,Z2991⟩⟩,⟨⟨Z676,Z4749,(R Z7368 u75 75),Z676⟩,⟨(R u32 Z1631 32),Z5263,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2281 112),Z5796,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u118 Z3189 118),Z6641,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u83 Z1019 83),Z4930,(R (R Z7485 u61 61) u77 77),(R u83 Z1019 83)⟩,⟨Z1847,Z5433,Z1847,Z1847⟩,⟨(R u48 Z2457 48),(R Z6100 u61 61),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3509,Z7020,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z261,Z3884,Z7156,Z261⟩,⟨Z1255,Z5060,(R Z7703 u89 89),Z1255⟩,⟨Z2027,Z5589,Z2027,Z2027⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z6318 u77 77),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z472,Z4452,(R Z7291 u61 61),Z472⟩,⟨(R (R Z1517 u77 77) u89 89),Z5164,(R (R Z1517 u77 77) u89 89),(R (R Z1517 u77 77) u89 89)⟩,⟨Z2183,Z5687,Z2183,Z2183⟩,⟨Z3031,(R (R Z6532 u61 61) u89 89),Z3031,Z3031⟩⟩,⟨⟨Z723,Z4773,(R (R Z7397 u61 61) u75 75),Z723⟩,⟨(R u96 Z1649 96),Z5303,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2343 u77 77),Z5832,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3248,(R Z6708 u61 61),Z3248,Z3248⟩⟩,⟨⟨Z1083,Z4961,(R Z7519 u89 89),Z1083⟩,⟨Z1873,Z5455,Z1873,Z1873⟩,⟨(R u112 Z2475 112),Z6134,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3572,(R Z7054 u75 75),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z290,Z4064,(R Z7186 u75 75),Z290⟩,⟨Z1352,Z5090,Z7734,Z1352⟩,⟨(R u112 Z2064 112),Z5615,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2846,Z6365,Z2846,Z2846⟩⟩,⟨⟨Z504,Z4596,(R Z7311 u75 75),Z504⟩,⟨(R u96 Z1549 96),Z5201,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2212,Z5718,Z2212,Z2212⟩,⟨Z3078,(R Z6565 u61 61),Z3078,Z3078⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4848,(R (R Z7436 u77 77) u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5352,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2375 112),Z5862,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6921 u75 75) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1127,Z4989,Z7544,Z1127⟩,⟨Z1931,Z5484,Z1931,Z1931⟩,⟨Z2628,(R Z6174 u77 77),Z2628,Z2628⟩,⟨Z3672,(R Z7079 u77 77),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3761,Z7115,(R u65 Z70 65)⟩,⟨(R u83 Z1186 83),Z5014,Z7652,(R u83 Z1186 83)⟩,⟨Z1972,Z5519,Z1972,Z1972⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6245 u75 75),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z336,Z4184,(R Z7238 u89 89),Z336⟩,⟨(R u32 Z1420 32),Z5124,(R Z7775 u61 61),(R u32 Z1420 32)⟩,⟨Z2130,Z5645,Z2130,Z2130⟩,⟨Z2958,Z6456,Z2958,Z2958⟩⟩,⟨⟨(R Z590 u4 4),Z4734,(R (R Z7346 u75 75) u89 89),(R Z590 u4 4)⟩,⟨(R u96 Z1601 96),Z5242,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2253 48),Z5767,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3150,(R Z6600 u61 61),Z3150,Z3150⟩⟩,⟨⟨(R u83 Z967 83),Z4917,(R Z7465 u77 77),(R u83 Z967 83)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5398,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2411 48),Z6054,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3451,Z6992,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z3864,Z7139,(R u68 (R Z188 u67 67) 68)⟩,⟨(R u32 Z1219 32),Z5040,(R Z7684 u61 61),(R u32 Z1219 32)⟩,⟨Z2015,Z5567,Z2015,Z2015⟩,⟨(R u118 Z2776 118),(R Z6284 u75 75),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z378 u4 4),Z4320,Z7262,(R Z378 u4 4)⟩,⟨(R u96 Z1458 96),Z5144,(R Z7814 u61 61),(R u96 Z1458 96)⟩,⟨Z2167,Z5670,Z2167,Z2167⟩,⟨(R Z2997 u114 114),(R Z6492 u61 61),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z680,Z4757,(R Z7374 u75 75),Z680⟩,⟨(R u32 Z1636 32),Z5267,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2295,Z5805,Z2295,Z2295⟩,⟨(R u118 Z3193 118),(R Z6650 u61 61),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u83 Z1024 83),Z4934,Z7502,(R u83 Z1024 83)⟩,⟨Z1852,Z5437,Z1852,Z1852⟩,⟨(R u48 Z2461 48),(R Z6110 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3515,Z7039,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z3984,Z7170,(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1307,Z5064,(R Z7710 u89 89),Z1307⟩,⟨(R u48 Z2032 48),Z5596,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2822,(R Z6338 u77 77),Z2822,Z2822⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4496,(R (R (R Z7296 u75 75) u77 77) u89 89),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1521 32),Z5176,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2187,Z5695,Z2187,Z2187⟩,⟨Z3038,Z6540,Z3038,Z3038⟩⟩,⟨⟨Z738,Z4779,(R Z7402 u77 77),Z738⟩,⟨(R u96 Z1653 96),Z5309,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2347 u77 77),Z5837,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3254,Z6892,Z3254,Z3254⟩⟩,⟨⟨(R Z1091 u81 81),Z4969,Z7524,(R Z1091 u81 81)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z5462,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2479 112),Z6142,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3614,(R Z7059 u75 75),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z295,Z4088,(R Z7193 u77 77),Z295⟩,⟨(R Z1356 u89 89),Z5095,Z7741,(R Z1356 u89 89)⟩,⟨(R u112 Z2071 112),Z5620,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2865,Z6372,Z2865,Z2865⟩⟩,⟨⟨Z509,Z4620,(R Z7316 u75 75),Z509⟩,⟨(R u96 Z1559 96),Z5211,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2223,Z5724,Z2223,Z2223⟩,⟨Z3088,Z6573,Z3088,Z3088⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4883,(R (R Z7442 u77 77) u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,Z5363,Z1749,Z1749⟩,⟨(R u112 Z2385 112),Z5871,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3335,(R Z6937 u77 77),Z3335,Z3335⟩⟩,⟨⟨(R u118 Z1131 118),Z4993,Z7550,(R u118 Z1131 118)⟩,⟨(R Z1948 u54 54),Z5491,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2648,Z6194,Z2648,Z2648⟩,⟨Z3680,(R Z7084 u89 89),Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34421 ok34421)
