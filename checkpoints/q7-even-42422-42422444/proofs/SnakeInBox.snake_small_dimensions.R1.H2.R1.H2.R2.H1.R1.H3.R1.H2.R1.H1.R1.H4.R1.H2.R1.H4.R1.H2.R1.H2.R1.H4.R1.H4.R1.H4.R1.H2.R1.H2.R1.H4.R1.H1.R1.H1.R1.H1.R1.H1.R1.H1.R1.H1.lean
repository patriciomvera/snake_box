import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35866 : Store4 := (node (node (node (node (node (node (lf 1589410) (lf 963877533915988008) (lf 1589410) (lf 1589410)) (node (lf 64324987412501) (lf 7822338313941447966760) (lf 64324987412501) (lf 64324987412501)) (node (lf 1089990970954113218) (lf 7305604284502109274124) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1056895) (lf 1099008059235991588) (lf 1056895) (lf 1056895))) (node (node (lf 7674638256168252833928) (lf 1080971125167358006) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1126004373065261210) (lf 882794047583322132) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8389369941) (lf 9224065669270903930894) (lf 8389369941) (lf 8389369941)) (node (lf 3391803) (lf 1126010965704917034) (lf 3391803) (lf 3391803))) (node (node (lf 51129237069837) (lf 1117012565295038554) (lf 51129237069837) (lf 51129237069837)) (node (lf 1450145) (lf 108862456528966) (lf 1450145) (lf 1450145)) (node (lf 139104127393965) (lf 9076870019049658892302) (lf 139104127393965) (lf 139104127393965)) (node (lf 3187075) (lf 1071967769371410506) (lf 3187075) (lf 3187075))) (node (node (lf 1417261) (lf 8855274910680699322396) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 945830694041731080) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905775308983) (lf 882790193923768346) (lf 136905775308983) (lf 136905775308983)) (lf 1144003925751349272))) (node (node (node (lf 42334217707533) (lf 954857689941966892) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638307680295) (lf 8043618185729653817398) (lf 34638307680295) (lf 34638307680295)) (node (lf 134154714382484) (lf 909804095509151756) (lf 134154714382484) (lf 134154714382484)) (node (lf 3244301) (lf 137447141163046) (lf 3244301) (lf 3244301))) (node (node (lf 117110136316053) (lf 918844288233209928) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685107357) (lf 1107974029354909722) (lf 12685107357) (lf 12685107357)) (node (lf 778329) (lf 78072305205262) (lf 778329) (lf 778329)) (node (lf 3457353) (lf 1062957271447273522) (lf 3457353) (lf 3457353))) (node (node (lf 52231030431771) (lf 6862891436130552741904) (lf 52231030431771) (lf 52231030431771)) (node (lf 1026937276964839618) (lf 7453115184498247565320) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 139654084812974) (lf 1071938082556919828) (lf 139654084812974) (lf 139654084812974)) (lf 734170311808974864)) (node (node (lf 129754989961356) (lf 7600815249972386922526) (lf 129754989961356) (lf 129754989961356)) (node (lf 43435743043599) (lf 945830694041829384) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153058410315284664) (lf 9224317877447106904090) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 954852741669879836))) (node (node (node (lf 43432789811215) (lf 954870335063883822) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825541145) (lf 74769206878216) (lf 3825541145) (lf 3825541145)) (node (lf 5973385289) (lf 1098955282677383180) (lf 5973385289) (lf 5973385289)) (node (lf 3522841) (lf 1126010965704917030) (lf 3522841) (lf 3522841))) (node (node (lf 1253401) (lf 963882481382768716) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 2818883617) (lf 8523341879) (lf 8523341879)) (node (lf 133056209371298) (lf 1125977980355821582) (lf 133056209371298) (lf 133056209371298)) (node (lf 3359067) (lf 137447141605426) (lf 3359067) (lf 3359067))) (node (node (lf 1319069) (lf 8043555114444149587984) (lf 1319069) (lf 1319069)) (node (lf 57730333745221) (lf 9002650693891923230728) (lf 57730333745221) (lf 57730333745221)) (node (lf 1153054011597390000) (lf 9002902902068126203924) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 927831143100301328)) (node (node (lf 1450033) (lf 7896017198347805163550) (lf 1450033) (lf 1450033)) (node (lf 936862535504150670) (lf 9002956938666584981512) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1135045111048782010) (lf 108856349114404) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 819744752982736926))) (node (node (node (lf 82209907356971112272592904) (lf 954862087988478004) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 67624059232283) (lf 725164211931660302) (lf 67624059232283) (lf 67624059232283)) (node (lf 104576584825608357357961242) (lf 9224434963340837355532) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326245) (lf 111055640870954) (lf 3326245) (lf 3326245))) (node (node (lf 3959676955) (lf 963886879429279828) (lf 3959676955) (lf 3959676955)) (node (lf 516145) (lf 6979665953) (lf 516145) (lf 516145)) (node (lf 7047028777) (lf 8781541969884674048014) (lf 7047028777) (lf 7047028777)) (node (lf 3342701) (lf 909835983359918150) (lf 3342701) (lf 3342701))) (node (node (lf 57727649128487) (lf 8043618169236979400728) (lf 57727649128487) (lf 57727649128487)) (node (lf 181425459019851) (lf 74769609555976) (lf 181425459019851) (lf 181425459019851)) (node (lf 139104664461525) (lf 1098962979258662938) (lf 139104664461525) (lf 139104664461525)) (lf 878296495538143256)) (node (node (lf 11879686289) (lf 8855364983772758523934) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 639588119879991308) (lf 14027448521) (lf 14027448521)) (node (lf 1153060609204256956) (lf 1098986069003108388) (lf 1153060609204256956) (lf 1153060609204256956)) (lf 1134996726899245086)))) (node (node (node (node (lf 40134926016521) (lf 1080971124227833896) (lf 40134926016521) (lf 40134926016521)) (node (lf 93091568025198314593337380) (lf 7822230229749414133804) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 46734814781461) (lf 76969169682444) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105599) (lf 3355787302) (lf 2105599) (lf 2105599))) (node (node (lf 417819) (lf 900822190994817082) (lf 417819) (lf 417819)) (node (lf 4094124085) (lf 88521021095962) (lf 4094124085) (lf 4094124085)) (node (lf 8389369885) (lf 882783596853886990) (lf 8389369885) (lf 8389369885)) (node (lf 3375425) (lf 129749620686890) (lf 3375425) (lf 3375425))) (node (node (lf 85837127663781805736230924) (lf 1135039058432458864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630403) (lf 1071967769371164705) (lf 1630403) (lf 1630403)) (node (lf 1135039063399170220) (lf 81366679322644) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3416479) (lf 9076870052035007725642) (lf 3416479) (lf 3416479))) (node (node (lf 59926403964965) (lf 7822338307344378200092) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871693) (lf 1098953083654029320) (lf 130305886871693) (lf 130305886871693)) (node (lf 1117028513516011702) (lf 84669375070234) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 774708756574732316))) (node (node (node (lf 1207006484530167821) (lf 1116987276527599660) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 11437512784544570728486) (lf 9150566947541339553850) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 65427317907527) (lf 1107962482066243596) (lf 65427317907527) (lf 65427317907527)) (node (lf 3293455) (lf 1071964470836232230) (lf 3293455) (lf 3293455))) (node (node (lf 954862087519273109) (lf 954873085252239432) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16980091061) (lf 2818867233) (lf 16980091061) (lf 16980091061)) (node (lf 761945) (lf 1107963581577871374) (lf 761945) (lf 761945)) (node (lf 3342667) (lf 1062958370958917682) (lf 3342667) (lf 3342667))) (node (node (lf 86441664369572614550798350) (lf 6420178585559972954128) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 118211393167559) (lf 9076428662987640897544) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129856946281) (lf 945837291111530516) (lf 62129856946281) (lf 62129856946281)) (lf 878288798419763216)) (node (node (lf 26941189316623) (lf 7527046288075924013086) (lf 26941189316623) (lf 26941189316623)) (node (lf 61029271330831) (lf 1125974681821003784) (lf 61029271330831) (lf 61029271330831)) (node (lf 69827377979483) (lf 9224434971037418749978) (lf 69827377979483) (lf 69827377979483)) (lf 1080953531236483100))) (node (node (node (lf 1216014783430770703) (lf 981891932828155950) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416639145) (lf 88519813251080) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 8707754992490189996044) (lf 5973286937) (lf 5973286937)) (node (lf 3490077) (lf 1126015363751493670) (lf 3490077) (lf 3490077))) (node (node (lf 84628054252200188107194376) (lf 1135019267223158860) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325111) (lf 111061479538726) (lf 12819325111) (lf 12819325111)) (node (lf 909417) (lf 1062927584633176078) (lf 909417) (lf 909417)) (node (lf 3539291) (lf 1108016358136594482) (lf 3539291) (lf 3539291))) (node (node (lf 160531650773029) (lf 5829873772398985314328) (lf 160531650773029) (lf 160531650773029)) (node (lf 114912455614661) (lf 666607514191822856) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577880275) (lf 9002956945263654748180) (lf 16577880275) (lf 16577880275)) (lf 981874338628845584)) (node (node (lf 7583703087) (lf 8043600158137004769310) (lf 7583703087) (lf 7583703087)) (node (lf 1712209) (lf 1107960283043528712) (lf 1712209) (lf 1712209)) (node (lf 68727732084797) (lf 134148203560996) (lf 68727732084797) (lf 68727732084797)) (lf 900827138461597726))) (node (node (node (lf 79724190736521) (lf 1116991674574110772) (lf 79724190736521) (lf 79724190736521)) (node (lf 67624193450011) (lf 88520215805966) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003407855771) (lf 7305577264003856629774) (lf 138003407855771) (lf 138003407855771)) (node (lf 3195179) (lf 135247849472042) (lf 3195179) (lf 3195179))) (node (node (lf 102815008792731) (lf 1117009266760155220) (lf 102815008792731) (lf 102815008792731)) (node (lf 401441) (lf 137449758998570) (lf 401441) (lf 401441)) (node (lf 66527500509225) (lf 909805197034340366) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457393) (lf 9224281872839343685702) (lf 3457393) (lf 3457393))) (node (node (lf 89464347826477860678582308) (lf 7822131141761518780444) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 119860593516738) (lf 909801896485879816) (lf 119860593516738) (lf 119860593516738)) (node (lf 9298276040563618513076) (lf 945840589646381082) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 819744752580083736)) (node (node (lf 16174686353) (lf 8043744273325080887326) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 666609713080860684) (lf 16174948557) (lf 16174948557)) (node (lf 115457138711704186634747966) (lf 945866977925742628) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 783718705078321192)))) (node (node (node (node (lf 110512261243017) (lf 1144006675268616232) (lf 110512261243017) (lf 110512261243017)) (node (lf 134702859460757) (lf 8043618180232095678508) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726248130400518164) (lf 945832893064970252) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3187075) (lf 115454224187430) (lf 3187075) (lf 3187075))) (node (node (lf 1946361877) (lf 963872585778118714) (lf 1946361877) (lf 1946361877)) (node (lf 4094074925) (lf 891797397272313882) (lf 4094074925) (lf 4094074925)) (node (lf 6376087583) (lf 1062927584633061390) (lf 6376087583) (lf 6376087583)) (node (lf 3506497) (lf 137447141605418) (lf 3506497) (lf 3506497))) (node (node (lf 6936696433977169445004) (lf 1144050655733727352) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 46734412161093) (lf 135247849914401) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826572574767) (lf 945837291111481364) (lf 69826572574767) (lf 69826572574767)) (node (lf 3539325) (lf 9224480037820018114642) (lf 3539325) (lf 3539325))) (node (node (lf 90673421238059478307651596) (lf 9298113862040845713436) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 891787497708011528) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528440393833) (lf 7453376403172240179226) (lf 66528440393833) (lf 66528440393833)) (lf 819744752848519196))) (node (node (node (lf 112711552966797) (lf 819750800632234030) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515577) (lf 9298077857433082495048) (lf 1515577) (lf 1515577)) (node (lf 14430134471) (lf 909804095509184524) (lf 14430134471) (lf 14430134471)) (node (lf 3457297) (lf 945864778902454310) (lf 3457297) (lf 3457297))) (node (node (lf 14429708441) (lf 1080973872671359048) (lf 14429708441) (lf 14429708441)) (node (lf 9298010295745849426076) (lf 108856349065249) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 663585) (lf 891790796242894862) (lf 663585) (lf 663585)) (node (lf 3490125) (lf 1062960569982206002) (lf 3490125) (lf 3490125))) (node (node (lf 12819095695) (lf 8043492064049366286352) (lf 12819095695) (lf 12819095695)) (node (lf 117661570228418) (lf 639585916695986184) (lf 117661570228418) (lf 117661570228418)) (node (lf 111225898279994892218925104) (lf 945837291111596052) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 783715955024183312)) (node (node (lf 61026049777679) (lf 6862972508620426952734) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858300615) (lf 8781532959386884407304) (lf 114912858300615) (lf 114912858300615)) (node (lf 140204713140467) (lf 107756703236132) (lf 140204713140467) (lf 140204713140467)) (lf 1144021518205829148))) (node (node (node (lf 113811198828687) (lf 1135002774548742190) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622745) (lf 1071945231127920648) (lf 12416622745) (lf 12416622745)) (node (lf 67626206978123) (lf 8781596011980690964492) (lf 67626206978123) (lf 67626206978123)) (node (lf 3440927) (lf 135247849914406) (lf 3440927) (lf 3440927))) (node (node (lf 828750302635262088) (lf 963883580894396494) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12819292335) (lf 17247830054) (lf 12819292335) (lf 12819292335)) (node (lf 974959) (lf 7305793436785970806798) (lf 974959) (lf 974959)) (node (lf 3440993) (lf 8707755023276515573828) (lf 3440993) (lf 3440993))) (node (node (lf 3154452519) (lf 6420178589958019465240) (lf 3154452519) (lf 3154452519)) (node (lf 114362699792580) (lf 7305577260705321746440) (lf 114362699792580) (lf 114362699792580)) (node (lf 68727597867061) (lf 9003074038853966594068) (lf 68727597867061) (lf 68727597867061)) (lf 1134996725959720976)) (node (node (lf 3288670225) (lf 8043618172535514284062) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 9224443968341068857352) (lf 5436465169) (lf 5436465169)) (node (lf 114852675792889672121417788) (lf 6979731492) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 954852741804097566))) (node (node (node (lf 114910844559503) (lf 900819991971561526) (lf 114910844559503) (lf 114910844559503)) (node (lf 67623924883483) (lf 78073983025166) (lf 67623924883483) (lf 67623924883483)) (node (lf 137453652033690) (lf 693632410490978318) (lf 137453652033690) (lf 137453652033690)) (node (lf 3457325) (lf 1071964470836232234) (lf 3457325) (lf 3457325))) (node (node (lf 102265185861787) (lf 981902377450422358) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564849) (lf 115459526115378) (lf 1564849) (lf 1564849)) (node (lf 62129722466349) (lf 1062927584633618446) (lf 62129722466349) (lf 62129722466349)) (node (lf 3252619) (lf 9224317901636362715206) (lf 3252619) (lf 3252619))) (node (node (lf 11812544648) (lf 9297870667660967264284) (lf 11812544648) (lf 11812544648)) (node (lf 42336231399437) (lf 1071931485487136776) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298276040562678857908) (lf 882790193923702810) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 918823944382414872)) (node (node (lf 3959857203) (lf 9371927861033094037534) (lf 3959857203) (lf 3959857203)) (node (lf 16174948497) (lf 7231790286609372577804) (lf 16174948497) (lf 16174948497)) (node (lf 140204578889967) (lf 1071972167417741348) (lf 140204578889967) (lf 140204578889967)) (lf 837761900606865448)))) (node (node (node (node (lf 109962438312073) (lf 837764099630121004) (lf 109962438312073) (lf 109962438312073)) (node (lf 134152768102548) (lf 9298113870836938735660) (lf 134152768102548) (lf 134152768102548)) (node (lf 134704470204565) (lf 1098955282677268492) (lf 134704470204565) (lf 134704470204565)) (node (lf 3514795) (lf 111055640870950) (lf 3514795) (lf 3514795))) (node (node (lf 46732801155093) (lf 1116994973108994106) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107757) (lf 88521021653018) (lf 8389107757) (lf 8389107757)) (node (lf 8523604047) (lf 882783596853903374) (lf 8523604047) (lf 8523604047)) (node (lf 3227973) (lf 1108016358136594474) (lf 3227973) (lf 3227973))) (node (node (lf 846764701413179532) (lf 6346364587667236257808) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 117111747322053) (lf 630578717441228808) (lf 117111747322053) (lf 117111747322053)) (node (lf 140203907735727) (lf 1098959680723779604) (lf 140203907735727) (lf 140203907735727)) (node (lf 3441023) (lf 1099009158747635816) (lf 3441023) (lf 3441023))) (node (node (lf 103365905588364) (lf 9371927859933582409756) (lf 103365905588364) (lf 103365905588364)) (node (lf 1062962225558880396) (lf 1107960283043020808) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 113643749955257345633878072) (lf 8781559990880253329434) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 918823944650850332))) (node (node (node (lf 112161730035853) (lf 918829992434565166) (lf 112161730035853) (lf 112161730035853)) (node (lf 8120639543) (lf 88521021857818) (lf 8120639543) (lf 8120639543)) (node (lf 5973401685) (lf 1125976880844193804) (lf 5973401685) (lf 5973401685)) (node (lf 3408153) (lf 1107994367903711270) (lf 3408153) (lf 3408153))) (node (node (lf 14362591384) (lf 1135017070347386952) (lf 14362591384) (lf 14362591384)) (node (lf 4228341791) (lf 129749620129825) (lf 4228341791) (lf 4228341791)) (node (lf 1990885) (lf 1062927584633110542) (lf 1990885) (lf 1990885)) (node (lf 3424597) (lf 129749620686898) (lf 3424597) (lf 3424597))) (node (node (lf 270365) (lf 6641602564839673528336) (lf 270365) (lf 270365)) (node (lf 40136939708425) (lf 7453124191697502322696) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153054011731837136) (lf 1125981278890770452) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 837759150552727568)) (node (node (lf 104465417232526) (lf 9150368773764572102686) (lf 104465417232526) (lf 104465417232526)) (node (lf 114912858267791) (lf 909801898499457032) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204578660539) (lf 130849265991716) (lf 140204578660539) (lf 140204578660539)) (lf 878296495940796446))) (node (node (node (lf 927837191354318991) (lf 837768497676632116) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622809) (lf 88520081621004) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694859) (lf 1107962482066784268) (lf 67626072694859) (lf 67626072694859)) (node (lf 3178789) (lf 1108016358136594470) (lf 3178789) (lf 3178789))) (node (node (lf 50029859676187) (lf 1117005968225271886) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325167) (lf 3355787297) (lf 17114325167) (lf 17114325167)) (node (lf 974887) (lf 9076680867865308987406) (lf 974887) (lf 974887)) (node (lf 3539297) (lf 1107993268392362052) (lf 3539297) (lf 3539297))) (node (node (lf 26940786663461) (lf 8855148807692109463576) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 9076464691784659927048) (lf 1663051) (lf 1663051)) (node (lf 139104664576181) (lf 84665751076890) (lf 139104664576181) (lf 139104664576181)) (lf 734173610880778264)) (node (node (lf 11879702697) (lf 9371783745845017919518) (lf 11879702697) (lf 11879702697)) (node (lf 7583965257) (lf 639588115450806284) (lf 7583965257) (lf 7583965257)) (node (lf 139105067180221) (lf 945863679390810148) (lf 139105067180221) (lf 139105067180221)) (lf 981891931754414110))) (node (node (node (lf 114910844559497) (lf 954863187500105782) (lf 114910844559497) (lf 114910844559497)) (node (lf 138001394393243) (lf 1098956383061966862) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241869901) (lf 7453178238191565750286) (lf 6241869901) (lf 6241869901)) (node (lf 3391797) (lf 945866977925742634) (lf 3391797) (lf 3391797))) (node (node (lf 119859250970779) (lf 1135024764781297750) (lf 119859250970779) (lf 119859250970779)) (node (lf 1548465) (lf 137449758998578) (lf 1548465) (lf 1548465)) (node (lf 139104396091597) (lf 8781713106670514438158) (lf 139104396091597) (lf 139104396091597)) (node (lf 3449251) (lf 8781713137456840015942) (lf 3449251) (lf 3449251))) (node (node (lf 1342104577880981547) (lf 9297933718055750565916) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 59928551661581) (lf 74770146443272) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528440148023) (lf 84669375004698) (lf 66528440148023) (lf 66528440148023)) (lf 981874339165716504)) (node (node (lf 33538661834773) (lf 9372080983420424912926) (lf 33538661834773) (lf 33538661834773)) (node (lf 120410953392339) (lf 9002677717688710758412) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153061709118619886) (lf 130849266532388) (lf 1153061709118619886) (lf 1153061709118619886)) (lf 927848736896958504))))) (node (node (node (node (node (lf 1122313) (lf 981877088682983464) (lf 1122313) (lf 1122313)) (node (lf 33538661720085) (lf 8043699242826365239336) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 8707556834106585333772) (lf 1744981) (lf 1744981)) (node (lf 1056893) (lf 1126029657402867748) (lf 1056893) (lf 1056893))) (node (node (lf 221205) (lf 1116992774085738550) (lf 221205) (lf 221205)) (node (lf 137451571470490) (lf 81370840047636) (lf 137451571470490) (lf 137451571470490)) (node (lf 6241820701) (lf 78067876003854) (lf 6241820701) (lf 6241820701)) (node (lf 3506491) (lf 1071972167417741354) (lf 3506491) (lf 3506491))) (node (node (lf 85835946946058649289785356) (lf 1135026963804553306) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105521) (lf 141300532576326) (lf 2105521) (lf 2105521)) (node (lf 1135039063399366860) (lf 9224443971639603740686) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3219847) (lf 1107996566927245386) (lf 3219847) (lf 3219847))) (node (node (lf 26941055131685) (lf 9150422815860589019164) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323595) (lf 74773770321928) (lf 130306155323595) (lf 130306155323595)) (node (lf 140204310192311) (lf 891797393312727066) (lf 140204310192311) (lf 140204310192311)) (lf 734173611149213724))) (node (node (node (lf 42334217805837) (lf 963864889196724268) (lf 42334217805837) (lf 42334217805837)) (node (lf 65425170161715) (lf 8043699252721969889338) (lf 65425170161715) (lf 65425170161715)) (node (lf 1761367) (lf 76972793577484) (lf 1761367) (lf 1761367)) (node (lf 3293453) (lf 909834881834975270) (lf 3293453) (lf 3293453))) (node (node (lf 117110136348821) (lf 927851485340483656) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091067) (lf 1125988427864424474) (lf 16980091067) (lf 16980091067)) (node (lf 778321) (lf 1062927584633077774) (lf 778321) (lf 778321)) (node (lf 3539273) (lf 1126007667169984562) (lf 3539273) (lf 3539273))) (node (node (lf 10551816850933027127310) (lf 8043483056850111528976) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1630279) (lf 630578721601978376) (lf 1630279) (lf 1630279)) (node (lf 131957436039342) (lf 1098959680723795988) (lf 131957436039342) (lf 131957436039342)) (lf 878285499884830736)) (node (node (lf 1433647) (lf 7895963155152276619294) (lf 1433647) (lf 1433647)) (node (lf 52232104534031) (lf 74773770420232) (lf 52232104534031) (lf 52232104534031)) (node (lf 140754200477880) (lf 1071941381092343834) (lf 140754200477880) (lf 140754200477880)) (lf 954870333855924252))) (node (node (node (lf 43433863553039) (lf 963865988708352046) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639529) (lf 74769341095944) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 1107962482066341900) (lf 8120901717) (lf 8120901717)) (node (lf 3375389) (lf 115455700910118) (lf 3375389) (lf 3375389))) (node (node (lf 10330428900450345582600) (lf 981896879892283468) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4228243487) (lf 10804871206) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 891790796242960398) (lf 16443613413) (lf 16443613413)) (node (lf 3391835) (lf 1099008059235991602) (lf 3391835) (lf 3391835))) (node (node (lf 1319065) (lf 9297933711458680799248) (lf 1319065) (lf 1319065)) (node (lf 57729259970569) (lf 9076437670186895654920) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846332147) (lf 7748542319452104507412) (lf 16846332147) (lf 16846332147)) (lf 927848735286345744)) (node (node (lf 3288719405) (lf 8043591150937750011934) (lf 3288719405) (lf 3288719405)) (node (lf 1071971074416656526) (lf 1062924286098735112) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1144052310303523002) (lf 115454224187428) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 837759151492251678))) (node (node (node (lf 82209907429036952849072140) (lf 963869287243235380) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 34638576115739) (lf 693632416597884942) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825608357357895706) (lf 9076870017950147264524) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211559) (lf 6979731498) (lf 3211559) (lf 3211559))) (node (node (lf 6107160603) (lf 981901277938794580) (lf 6107160603) (lf 6107160603)) (node (lf 516129) (lf 10805379114) (lf 516129) (lf 516129)) (node (lf 66528037642313) (lf 9002902898769591320590) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375473) (lf 8707773038774536716358) (lf 3375473) (lf 3375473))) (node (node (lf 57727112241161) (lf 6346391615862070296604) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416455883) (lf 74770146426888) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104664461493) (lf 1125984577425539098) (lf 139104664461493) (lf 139104664461493)) (lf 783715955561054232)) (node (node (lf 16174686381) (lf 9150512888952648220702) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 8707502790911056789516) (lf 16174948559) (lf 16174948559)) (node (lf 2089087) (lf 108858631045156) (lf 2089087) (lf 2089087)) (lf 1135014319085289502)))) (node (node (node (node (lf 40134926082057) (lf 1116985077504344104) (lf 40134926082057) (lf 40134926082057)) (node (lf 93091568025198314593337364) (lf 9150395803058917769260) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158293) (lf 882782497342259212) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105597) (lf 107756703268902) (lf 2105597) (lf 2105597))) (node (node (lf 679963) (lf 918836589504331834) (lf 679963) (lf 679963)) (node (lf 4094124077) (lf 88521021112346) (lf 4094124077) (lf 4094124077)) (node (lf 6376087639) (lf 891790796242845710) (lf 6376087639) (lf 6376087639)) (node (lf 3408193) (lf 130849266532394) (lf 3408193) (lf 3408193))) (node (node (lf 86322065875085) (lf 1135039060579942512) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 115459526295634) (lf 1663171) (lf 1663171)) (node (lf 1135037413527748780) (lf 81367216193556) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3441021) (lf 9224480033421971603530) (lf 3441021) (lf 3441021))) (node (node (lf 59926403964941) (lf 8043699236229295472668) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323589) (lf 1107960283042988040) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144050661371592886) (lf 1062934181702942746) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 783715955829489692))) (node (node (node (lf 95118293082253) (lf 1135001675037114412) (lf 95118293082253) (lf 95118293082253)) (node (lf 16577405111) (lf 9298140900131284402234) (lf 16577405111) (lf 16577405111)) (node (lf 12618104422856315822162) (lf 76969169731596) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3375377) (lf 1098986069003108390) (lf 3375377) (lf 3375377))) (node (node (lf 116560313385109) (lf 963880282359513160) (lf 116560313385109) (lf 116560313385109)) (node (lf 12684992669) (lf 10804871204) (lf 12684992669) (lf 12684992669)) (node (lf 761889) (lf 1125977980355788814) (lf 761889) (lf 761889)) (node (lf 3375437) (lf 1071965570347876402) (lf 3375437) (lf 3375437))) (node (node (lf 10551960982613844549646) (lf 6641539514444890226704) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 963883583378350274) (lf 5682236760618164142088) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 111225898279995991999184976) (lf 1062930883167993876) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 756694357259911184)) (node (node (lf 25841409253391) (lf 7600833264370896437278) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465414) (lf 7305793433487435923464) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69827377979451) (lf 9076870025646728658970) (lf 69827377979451) (lf 69827377979451)) (lf 1116982328255512604))) (node (node (node (lf 96217938927759) (lf 1080959579020197934) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639129) (lf 909815644542287880) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 8781541968785162420236) (lf 8120901657) (lf 8120901657)) (node (lf 3522845) (lf 129749620686886) (lf 3522845) (lf 3522845))) (node (node (lf 10268876937) (lf 1135019269370642508) (lf 10268876937) (lf 10268876937)) (node (lf 12819325103) (lf 115459526115366) (lf 12819325103) (lf 12819325103)) (node (lf 974953) (lf 1071934784022134798) (lf 974953) (lf 974953)) (node (lf 3318163) (lf 1126030756914511922) (lf 3318163) (lf 3318163))) (node (node (lf 160532187643941) (lf 6862891440528599253016) (lf 160532187643941) (lf 160532187643941)) (node (lf 110514274869385) (lf 666607514460258312) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846315731) (lf 9076743921558627172372) (lf 16846315731) (lf 16846315731)) (lf 1080953530431176720)) (node (node (lf 3288703017) (lf 8855256897381701435422) (lf 3288703017) (lf 3288703017)) (node (lf 5436465229) (lf 1125974681821446152) (lf 5436465229) (lf 5436465229)) (node (lf 114852675792889672658419804) (lf 137447141097508) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 918823944785068062))) (node (node (node (lf 97316511015053) (lf 1135006073083625524) (lf 97316511015053) (lf 97316511015053)) (node (lf 32439015923739) (lf 88520215838734) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407790235) (lf 8781316789903305113614) (lf 138003407790235) (lf 138003407790235)) (node (lf 3309867) (lf 137447141163050) (lf 3309867) (lf 3309867))) (node (node (lf 120407194837147) (lf 1135023665269669972) (lf 120407194837147) (lf 120407194837147)) (node (lf 96718788214909369626001440) (lf 107762944606258) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1941613) (lf 8707773007988211138574) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 945864780378947654) (lf 3482023) (lf 3482023))) (node (node (lf 89464347826477860678582280) (lf 8043492070646436053020) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1679437) (lf 945830694041714696) (lf 1679437) (lf 1679437)) (node (lf 9298276040563618382004) (lf 1071941381091803162) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 837759151089598488)) (node (node (lf 8855234388183685070992) (lf 8855419026968287068190) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027432081) (lf 666609713215078412) (lf 14027432081) (lf 14027432081)) (node (lf 115457138711704186634616894) (lf 1062960569982205988) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 878297596123529256)))) (node (node (node (node (lf 92369178460297) (lf 783720904101576748) (lf 92369178460297) (lf 92369178460297)) (node (lf 103366442524820) (lf 7527172396562072010796) (lf 103366442524820) (lf 103366442524820)) (node (lf 134704470319301) (lf 76972793561100) (lf 134704470319301) (lf 134704470319301)) (node (lf 3350935) (lf 6979665958) (lf 3350935) (lf 3350935))) (node (node (lf 3556974613) (lf 981886984287633466) (lf 3556974613) (lf 3556974613)) (node (lf 4094074909) (lf 909815645750247450) (lf 4094074909) (lf 4094074909)) (node (lf 6376054863) (lf 1071934784022020110) (lf 6376054863) (lf 6376054863)) (node (lf 3522881) (lf 1071986461069115434) (lf 3522881) (lf 3522881))) (node (node (lf 720662262378037388) (lf 1144052854756982908) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 178125984563269) (lf 5460866824533992112136) (lf 178125984563269) (lf 178125984563269)) (node (lf 62129856700463) (lf 81370840072212) (lf 62129856700463) (lf 62129856700463)) (node (lf 3359103) (lf 1071986461069115496) (lf 3359103) (lf 3359103))) (node (node (lf 90673421238059478307602444) (lf 8855419025868775440412) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062963875027697860) (lf 909801896485928968) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 66528306077785) (lf 7748524308352129875994) (lf 66528306077785) (lf 66528306077785)) (lf 837759151358033948))) (node (node (node (lf 94568470151309) (lf 837765199141748782) (lf 94568470151309) (lf 94568470151309)) (node (lf 3825655861) (lf 8043735291414593568844) (lf 3825655861) (lf 3825655861)) (node (lf 16577650899) (lf 945832893065019404) (lf 16577650899) (lf 16577650899)) (node (lf 3490065) (lf 108858631045158) (lf 3490065) (lf 3490065))) (node (node (lf 14429905049) (lf 1080973874818842696) (lf 14429905049) (lf 14429905049)) (node (lf 1564735) (lf 111061479538724) (lf 1564735) (lf 1564735)) (node (lf 106390194915959185433296928) (lf 909805195020812302) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359055) (lf 1071967769371164722) (lf 3359055) (lf 3359055))) (node (node (lf 855771900802187406) (lf 8855148803294062952464) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1646665) (lf 639585917232857096) (lf 1646665) (lf 1646665)) (node (lf 132507192107217) (lf 81370840186900) (lf 132507192107217) (lf 132507192107217)) (lf 878297594512916496)) (node (node (lf 91277957943850287122169870) (lf 7600842271570151194654) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967755) (lf 9076680864566774104072) (lf 131405666967755) (lf 131405666967755)) (node (lf 140204713140443) (lf 115454224154660) (lf 140204713140443) (lf 140204713140443)) (lf 756694358199435294))) (node (node (node (lf 95668115996815) (lf 1135014320159031342) (lf 95668115996815) (lf 95668115996815)) (node (lf 16711622837) (lf 666609719321985036) (lf 16711622837) (lf 16711622837)) (node (lf 51133398212635) (lf 1062926485121990668) (lf 51133398212635) (lf 51133398212635)) (node (lf 3473695) (lf 1071986461069115430) (lf 3473695) (lf 3473695))) (node (node (lf 1269787) (lf 981897979403911246) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 129749620146209) (lf 12819292319) (lf 12819292319)) (node (lf 909383) (lf 7453367389375915655182) (lf 909383) (lf 909383)) (node (lf 3473761) (lf 8781541999571487998020) (lf 3473761) (lf 3473761))) (node (node (lf 3691372583) (lf 6862900447727854010392) (lf 3691372583) (lf 3691372583)) (node (lf 936859236700815496) (lf 666607518621007880) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66528305913909) (lf 9003083046053221351444) (lf 66528305913909) (lf 66528305913909)) (lf 1144003925214478352)) (node (node (lf 7583703081) (lf 8855274911780210950174) (lf 7583703081) (lf 7583703081)) (node (lf 5436448841) (lf 5460875833932270125068) (lf 5436448841) (lf 5436448841)) (node (lf 114852675792886373586534460) (lf 129749620244516) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 954870333990141982))) (node (node (node (lf 97316510998665) (lf 918834390481076278) (lf 97316510998665) (lf 97316510998665)) (node (lf 94905178124558541550665770) (lf 1062927584633036814) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 137453651968154) (lf 693632410759413774) (lf 137453651968154) (lf 137453651968154)) (node (lf 3506477) (lf 1098986069003108394) (lf 3506477) (lf 3506477))) (node (node (lf 119857371906203) (lf 1080981569252753494) (lf 119857371906203) (lf 119857371906203)) (node (lf 1564833) (lf 6979731489) (lf 1564833) (lf 1564833)) (node (lf 68726792233005) (lf 1071934784022577166) (lf 68726792233005) (lf 68726792233005)) (node (lf 3375481) (lf 1062958370959196230) (lf 3375481) (lf 3375481))) (node (node (lf 12349415560) (lf 9371657643955939688476) (lf 12349415560) (lf 12349415560)) (node (lf 59928551710733) (lf 1098953083654012936) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023543) (lf 891797393312661530) (lf 2023543) (lf 2023543)) (lf 927831143637172248)) (node (node (lf 1482805) (lf 9150666011339979096094) (lf 1482805) (lf 1482805)) (node (lf 8855378520966094717072) (lf 7453151215494289850380) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204578889919) (lf 1098993765584617508) (lf 140204578889919) (lf 140204578889919)) (lf 900812295390167080)))) (node (node (node (node (lf 1155085) (lf 900814494413422636) (lf 1155085) (lf 1155085)) (node (lf 134153036538004) (lf 9298276000423524368428) (lf 134153036538004) (lf 134153036538004)) (node (lf 134154714497220) (lf 1107962482066227212) (lf 134154714497220) (lf 134154714497220)) (node (lf 3547567) (lf 6979731494) (lf 3547567) (lf 3547567))) (node (node (lf 46732801187861) (lf 1135009371618508858) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107741) (lf 1062938033081122842) (lf 8389107741) (lf 8389107741)) (node (lf 6375989279) (lf 891790796242862094) (lf 6375989279) (lf 6375989279)) (node (lf 3293509) (lf 1126030756914511914) (lf 3293509) (lf 3293509))) (node (node (lf 1302559) (lf 6420151563962208682000) (lf 1302559) (lf 1302559)) (node (lf 954875284611965122) (lf 630578717978099720) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 132507191861423) (lf 882786895388786708) (lf 132507191861423) (lf 132507191861423)) (node (lf 3473791) (lf 1108016358136594536) (lf 3473791) (lf 3473791))) (node (node (lf 129754989985965) (lf 6420223629252828135454) (lf 129754989985965) (lf 129754989985965)) (node (lf 1062963875027648652) (lf 1125974681820938248) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136905775554745) (lf 9076707896060143026202) (lf 136905775554745) (lf 136905775554745)) (lf 918841536836894748))) (node (node (node (lf 918828892453732493) (lf 927837191689322542) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825639465) (lf 630578723279699976) (lf 3825639465) (lf 3825639465)) (node (lf 5973401673) (lf 891789696731332620) (lf 5973401673) (lf 5973401673)) (node (lf 3424537) (lf 945866977925742630) (lf 3424537) (lf 3424537))) (node (node (lf 117659959279768) (lf 1144024267454660680) (lf 117659959279768) (lf 117659959279768)) (node (lf 8523341883) (lf 130852689133604) (lf 8523341883) (lf 8523341883)) (node (lf 1876131) (lf 1071934784022069262) (lf 1876131) (lf 1876131)) (node (lf 3359063) (lf 130849266532402) (lf 3359063) (lf 3359063))) (node (node (lf 270361) (lf 6862963493724590800912) (lf 270361) (lf 270361)) (node (lf 57730333745223) (lf 639585920856735752) (lf 57730333745223) (lf 57730333745223)) (node (lf 1153054011731837104) (lf 8781532965983954173972) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 900809545336029200)) (node (node (lf 130854635831471) (lf 6862999530218191224862) (lf 130854635831471) (lf 130854635831471)) (node (lf 131405666967695) (lf 8781559980984648679432) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144052860663513306) (lf 134148203528228) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 783715955963707422))) (node (node (node (lf 113261375897743) (lf 900818892459933748) (lf 113261375897743) (lf 113261375897743)) (node (lf 9150418326558640242840) (lf 88520081686540) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 50033349713947) (lf 8781713105571002810380) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195173) (lf 1126030756914511910) (lf 3195173) (lf 3195173))) (node (node (lf 3959660571) (lf 1135020366734786638) (lf 3959660571) (lf 3959660571)) (node (lf 17114325151) (lf 10804936746) (lf 17114325151) (lf 17114325151)) (node (lf 581671) (lf 7748524301755060109326) (lf 581671) (lf 581671)) (node (lf 3178861) (lf 9003074065242245660740) (lf 3178861) (lf 3178861))) (node (node (lf 31338833174565) (lf 9297870665461944008728) (lf 31338833174565) (lf 31338833174565)) (node (lf 50033081294923) (lf 7305604282303086018568) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104933028053) (lf 909811792090529818) (lf 139104933028053) (lf 139104933028053)) (lf 878288798956634136)) (node (node (lf 11879702673) (lf 8043681222930297585694) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 639588115719241740) (lf 5436416017) (lf 5436416017)) (node (lf 1153060609606975724) (lf 107759119400996) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 1080953531370700830))) (node (node (node (lf 6493974569610265067656) (lf 963870386754863158) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 138001528610971) (lf 725164212334313492) (lf 138001528610971) (lf 138001528610971)) (node (lf 8389369947) (lf 693632414920163342) (lf 8389369947) (lf 8389369947)) (node (lf 3424565) (lf 1062960569982205994) (lf 3424565) (lf 3424565))) (node (node (lf 1286173) (lf 1144031964036055126) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 945863684692525124) (lf 1548449) (lf 1548449)) (node (lf 139104396091565) (lf 9003074035555431710734) (lf 139104396091565) (lf 139104396091565)) (node (lf 3473785) (lf 9076870049835984470086) (lf 3473785) (lf 3473785))) (node (node (lf 163830319906859) (lf 6862972507520915324956) (lf 163830319906859) (lf 163830319906859)) (node (lf 100344237589254090412032012) (lf 882780298319020040) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826975031351) (lf 1062934181702877210) (lf 69826975031351) (lf 69826975031351)) (lf 1080953530968047640)) (node (node (lf 64325524299827) (lf 7600842277067709333544) (lf 64325524299827) (lf 64325524299827)) (node (lf 981902380739748034) (lf 693631310845132812) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1153061709118619838) (lf 134148204068900) (lf 1153061709118619838) (lf 1153061709118619838)) (lf 954855490918711336))))) (node (node (node (node (node (lf 22541666230281) (lf 981891932425502760) (lf 22541666230281) (lf 22541666230281)) (node (lf 64324987297813) (lf 8043735271623384268840) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995625029) (lf 9224065668171392303116) (lf 51132995625029) (lf 51132995625029)) (node (lf 1056889) (lf 1099009158747635748) (lf 1056889) (lf 1056889))) (node (node (lf 417813) (lf 1135007172595253302) (lf 417813) (lf 417813)) (node (lf 137451705688218) (lf 1107974028952256532) (lf 137451705688218) (lf 137451705688218)) (node (lf 8389369933) (lf 78068144439310) (lf 8389369933) (lf 8389369933)) (node (lf 3522875) (lf 1098993765584617514) (lf 3522875) (lf 3522875))) (node (node (lf 85837127663781805736280084) (lf 1144034163059310682) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9445588753034933305504) (lf 1107994370789785670) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1135039063399366828) (lf 9002704743684521541652) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3375485) (lf 8781713139655863271498) (lf 3375485) (lf 3375485))) (node (node (lf 33538124898341) (lf 9297996768450533867548) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724082829) (lf 1062924286098194440) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144050661371822294) (lf 909811792090644506) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 878288799225069596))) (node (node (node (lf 1206988891270283277) (lf 981879287706239020) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 65424633258023) (lf 8043735281518988918842) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106587207) (lf 1062926485121449996) (lf 48934106587207) (lf 48934106587207)) (node (lf 3326221) (lf 945863679390810150) (lf 3326221) (lf 3326221))) (node (node (lf 98966516727957) (lf 927851487487967304) (lf 98966516727957) (lf 98966516727957)) (node (lf 12685058221) (lf 2550431777) (lf 12685058221) (lf 12685058221)) (node (lf 1056863) (lf 1071934784022036494) (lf 1056863) (lf 1056863)) (node (lf 3162443) (lf 909835981346619442) (lf 3162443) (lf 3162443))) (node (node (lf 10551960966121102983182) (lf 6198817656675055681552) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 47834058006599) (lf 8707493781512778776584) (lf 47834058006599) (lf 47834058006599)) (node (lf 139654017433774) (lf 81367216242708) (lf 139654017433774) (lf 139654017433774)) (lf 734172510832263184)) (node (node (lf 26941189349415) (lf 8043537107742221467678) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197556239) (lf 1071931485487251464) (lf 61028197556239) (lf 61028197556239)) (node (lf 140754200461496) (lf 1125984577426096154) (lf 140754200461496) (lf 140754200461496)) (lf 963859940924637212))) (node (node (node (lf 43433863667727) (lf 963877534318641198) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639513) (lf 74775448043528) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 1125976880844259340) (lf 5973385241) (lf 5973385241)) (node (lf 3391773) (lf 1071972167417741350) (lf 3391773) (lf 3391773))) (node (node (lf 10330573028833030774804) (lf 1080976071694614604) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8523341871) (lf 17247322150) (lf 8523341871) (lf 8523341871)) (node (lf 15906676933) (lf 909805195020877838) (lf 15906676933) (lf 15906676933)) (node (lf 3440987) (lf 1126029657402867762) (lf 3440987) (lf 3440987))) (node (node (lf 1319057) (lf 8043618164838932889616) (lf 1319057) (lf 1319057)) (node (lf 99135164195684672269221896) (lf 5682263782215928414216) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443662547) (lf 8781559987581718446100) (lf 16443662547) (lf 16443662547)) (lf 954852740864573456)) (node (node (lf 3288719401) (lf 8855247890182446678046) (lf 3288719401) (lf 3288719401)) (node (lf 1071971074416623758) (lf 1071931485487693832) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2072701) (lf 6979665956) (lf 2072701) (lf 2072701)) (lf 878304192522305566))) (node (node (node (lf 82209907429036952849072136) (lf 981883685752750132) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 34638576050203) (lf 88520215789582) (lf 34638576050203) (lf 34638576050203)) (node (lf 138003407855819) (lf 9076897039547911536652) (lf 138003407855819) (lf 138003407855819)) (node (lf 3522857) (lf 129749620244522) (lf 3522857) (lf 3522857))) (node (node (lf 50031738740763) (lf 1080980469741125716) (lf 50031738740763) (lf 50031738740763)) (node (lf 1056831) (lf 130852689133610) (lf 1056831) (lf 1056831)) (node (lf 66528037642281) (lf 9076689875064563744782) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408241) (lf 8781560015069509140550) (lf 3408241) (lf 3408241))) (node (node (lf 26940786647049) (lf 6641539521041959993372) (lf 26940786647049) (lf 26940786647049)) (node (lf 113263389532354) (lf 882780298319003656) (lf 113263389532354) (lf 113263389532354)) (node (lf 139104664330421) (lf 84665751093274) (lf 139104664330421) (lf 139104664330421)) (lf 878297595049787416)) (node (node (lf 11879653521) (lf 8043735266125826129950) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 8781289767206029213708) (lf 14027448465) (lf 14027448465)) (node (lf 69827243729007) (lf 1062958370958917668) (lf 69827243729007) (lf 69827243729007)) (lf 1144003926154002462)))) (node (node (node (node (lf 92919001391241) (lf 1134999476013858856) (lf 92919001391241) (lf 92919001391241)) (node (lf 93091568025198314593222676) (lf 9297969755648862617644) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 891789696731217932) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105593) (lf 108856349114406) (lf 2105593) (lf 2105593))) (node (node (lf 679987) (lf 927843788759089210) (lf 679987) (lf 679987)) (node (lf 4094124061) (lf 88521021145114) (lf 4094124061) (lf 4094124061)) (node (lf 6376087631) (lf 909805195020763150) (lf 6376087631) (lf 6376087631)) (node (lf 3440961) (lf 134148204068906) (lf 3440961) (lf 3440961))) (node (node (lf 103914386186389) (lf 1144046257687216240) (lf 103914386186389) (lf 103914386186389)) (node (lf 1728707) (lf 1108000967859552338) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 882786895388770324) (lf 1957999) (lf 1957999)) (node (lf 3473789) (lf 1071972167417921618) (lf 3473789) (lf 3473789))) (node (node (lf 33538124849165) (lf 9298077833243826683932) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724033677) (lf 1125974681820905480) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144050111280234678) (lf 1107970178647736346) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 878297595318222876))) (node (node (node (lf 112710479126669) (lf 1144008874291871788) (lf 112710479126669) (lf 112710479126669)) (node (lf 16577454263) (lf 9371927876426256826426) (lf 16577454263) (lf 16577454263)) (node (lf 12618104422856315822150) (lf 882782497342308364) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 3408145) (lf 1107993268392067110) (lf 3408145) (lf 3408145))) (node (node (lf 116560313417877) (lf 963880284506996808) (lf 116560313417877) (lf 116560313417877)) (node (lf 16980091053) (lf 3355738145) (lf 16980091053) (lf 16980091053)) (node (lf 1056857) (lf 78068681359374) (lf 1056857) (lf 1056857)) (node (lf 3391821) (lf 1126008766681628722) (lf 3391821) (lf 3391821))) (node (node (lf 10671579279) (lf 6862900443329807499280) (lf 10671579279) (lf 10671579279)) (node (lf 113263121064130) (lf 639585916293333000) (lf 113263121064130) (lf 113263121064130)) (node (lf 111225898279995991998988336) (lf 1098959680723828756) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 878294295977984016)) (node (node (lf 61026049810471) (lf 8043555122140730982430) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465358) (lf 7453367386077380771848) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727731871803) (lf 9224443978236673507354) (lf 68727731871803) (lf 68727731871803)) (lf 1134996726765027356))) (node (node (node (lf 113810124972175) (lf 1080971124630487086) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622839) (lf 74773770280968) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 8707773006888699510796) (lf 1794139) (lf 1794139)) (node (lf 3359007) (lf 130849266532390) (lf 3359007) (lf 3359007))) (node (node (lf 12416393365) (lf 1144026466477916236) (lf 12416393365) (lf 12416393365)) (node (lf 12819325087) (lf 6979633185) (lf 12819325087) (lf 12819325087)) (node (lf 860231) (lf 1098956382189010958) (lf 860231) (lf 860231)) (node (lf 3375457) (lf 1126034055449444402) (lf 3375457) (lf 3375457))) (node (node (lf 160532187676709) (lf 8043483061248158040088) (lf 160532187676709) (lf 160532187676709)) (node (lf 114912455614601) (lf 666607514997129224) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007157) (lf 1098959680724336660) (lf 2007157) (lf 2007157)) (lf 1080971122617221136)) (node (node (lf 3288702993) (lf 9297978755151535980574) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 9003083039456151584776) (lf 5436465225) (lf 5436465225)) (node (lf 114852675792889672658419772) (lf 108856349179940) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 918841536971112478))) (node (node (node (lf 114908697059469) (lf 1144013272338382900) (lf 114908697059469) (lf 114908697059469)) (node (lf 67623924949035) (lf 78073982959630) (lf 67623924949035) (lf 67623924949035)) (node (lf 137453652033738) (lf 9002677718788222386190) (lf 137453652033738) (lf 137453652033738)) (node (lf 3326251) (lf 945863679390810154) (lf 3326251) (lf 3326251))) (node (node (lf 120409073885339) (lf 1135023667417153620) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564861) (lf 108862456250418) (lf 1564861) (lf 1564861)) (node (lf 68727060930637) (lf 8781559984283183562766) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506545) (lf 8707809067571555745862) (lf 3506545) (lf 3506545))) (node (node (lf 101166882300040) (lf 8855148809891132719132) (lf 101166882300040) (lf 101166882300040)) (node (lf 51132458688581) (lf 74773770305544) (lf 51132458688581) (lf 51132458688581)) (node (lf 9150688575524852891828) (lf 1107970178647638042) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 878304192119652376)) (node (node (lf 32439284441139) (lf 9150566932148176764958) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948553) (lf 666609713483513868) (lf 16174948553) (lf 16174948553)) (node (lf 115457138711704186097745982) (lf 1126010965704917028) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 810740302842593320)))) (node (node (node (node (lf 109961364504713) (lf 810742501865848876) (lf 109961364504713) (lf 109961364504713)) (node (lf 134153036562613) (lf 8043699245025388494892) (lf 134153036562613) (lf 134153036562613)) (node (lf 117112149942421) (lf 1062926485121433612) (lf 117112149942421) (lf 117112149942421)) (node (lf 3449251) (lf 135247849406502) (lf 3449251) (lf 3449251))) (node (node (lf 29139004497941) (lf 1080966176089964602) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107765) (lf 945844442769276954) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 1098956382188896270) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 1099008059235991594) (lf 3547567) (lf 3547567))) (node (node (lf 846764701413228692) (lf 1144052856904466556) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 178126521434181) (lf 630578717038575624) (lf 178126521434181) (lf 178126521434181)) (node (lf 69826438094895) (lf 1062930883167944724) (lf 69826438094895) (lf 69826438094895)) (node (lf 3383707) (lf 1099008059235991656) (lf 3383707) (lf 3383707))) (node (node (lf 130304007577741) (lf 9150566931048665137180) (lf 130304007577741) (lf 130304007577741)) (node (lf 936861435992506508) (lf 74773770354696) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 113643749955258445950812216) (lf 891797395594592282) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 900809546141335580))) (node (node (node (lf 112160656195725) (lf 900815593925050414) (lf 112160656195725) (lf 112160656195725)) (node (lf 3825655849) (lf 9298113888429124780108) (lf 3825655849) (lf 3825655849)) (node (lf 16577650887) (lf 1062926485121482764) (lf 16577650887) (lf 16577650887)) (node (lf 3522833) (lf 1062958370958917670) (lf 3522833) (lf 3522833))) (node (node (lf 14429905055) (lf 1117002669690388552) (lf 14429905055) (lf 14429905055)) (node (lf 4228341815) (lf 115454224138273) (lf 4228341815) (lf 4228341815)) (node (lf 1712289) (lf 945833992576647182) (lf 1712289) (lf 1712289)) (node (lf 3457359) (lf 1126010965704917042) (lf 3457359) (lf 3457359))) (node (node (lf 1318945) (lf 9150296708473952649232) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 7231763262812585050120) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507191877809) (lf 1062930883168059412) (lf 132507191877809) (lf 132507191877809)) (lf 810737552788455440)) (node (node (lf 131403519221903) (lf 8043564129339985739806) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300559) (lf 891787499989942280) (lf 114912858300559) (lf 114912858300559)) (node (lf 140204713140411) (lf 6979633188) (lf 140204713140411) (lf 140204713140411)) (lf 878294296917508126))) (node (node (node (lf 113260302041231) (lf 1144009973803499566) (lf 113260302041231) (lf 113260302041231)) (node (lf 12416524441) (lf 725164211797442572) (lf 12416524441) (lf 12416524441)) (node (lf 67626206978075) (lf 1071933684510949388) (lf 67626206978075) (lf 67626206978075)) (node (lf 3490079) (lf 1108015258624950310) (lf 3490079) (lf 3490079))) (node (node (lf 2080612379) (lf 1080977171206242382) (lf 2080612379) (lf 2080612379)) (node (lf 17114325175) (lf 130852689133606) (lf 17114325175) (lf 17114325175)) (node (lf 909351) (lf 8707745986390446866446) (lf 909351) (lf 909351)) (node (lf 3490145) (lf 1062957271447568452) (lf 3490145) (lf 3490145))) (node (node (lf 1324087980348211239) (lf 7600770210677578252312) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 110514207752328) (lf 8707529810309797806088) (lf 110514207752328) (lf 110514207752328)) (node (lf 68727329169461) (lf 9076870022348193775636) (lf 68727329169461) (lf 68727329169461)) (lf 734172511369134104)) (node (node (lf 7583703057) (lf 9150422816960100646942) (lf 7583703057) (lf 7583703057)) (node (lf 7583965261) (lf 5682236762817187397644) (lf 7583965261) (lf 7583965261)) (node (lf 139105067245805) (lf 135247849472036) (lf 139105067245805) (lf 139105067245805)) (lf 963859941058854942))) (node (node (node (lf 114908697043081) (lf 927841589735833654) (lf 114908697043081) (lf 114908697043081)) (node (lf 94905178124558541550665754) (lf 1071945231530573838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126020317460381850) (lf 693632411296284686) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3457327) (lf 1062958370958917674) (lf 3457327) (lf 3457327))) (node (node (lf 981886983952629915) (lf 1080981571400237142) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105535) (lf 129753177489458) (lf 2105535) (lf 2105535)) (node (lf 1639371844329504812) (lf 1098956382189453326) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3408249) (lf 1071965570348154950) (lf 3408249) (lf 3408249))) (node (node (lf 101166882300040) (lf 6862963500321660567580) (lf 101166882300040) (lf 101166882300040)) (node (lf 44535388872717) (lf 1107960283042971656) (lf 44535388872717) (lf 44535388872717)) (node (lf 69827109511255) (lf 909811792090578970) (lf 69827109511255) (lf 69827109511255)) (lf 954852741401444376)) (node (node (lf 31339638579237) (lf 9298239963929923944478) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 8707529812508821061644) (lf 1728595) (lf 1728595)) (node (lf 140204578824383) (lf 1126015363751493668) (lf 140204578824383) (lf 140204578824383)) (lf 918826693899681832)))) (node (node (node (node (lf 24740957921293) (lf 918828892922937388) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 8043618181331607306286) (lf 1499191) (lf 1499191)) (node (lf 117112082825364) (lf 1125976880844144652) (lf 117112082825364) (lf 117112082825364)) (node (lf 3383707) (lf 130849266090022) (lf 3383707) (lf 3383707))) (node (node (lf 99516339658901) (lf 1144016570873266234) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685107381) (lf 1071945232335880218) (lf 12685107381) (lf 12685107381)) (node (lf 8523603999) (lf 909805195020779534) (lf 8523603999) (lf 8523603999)) (node (lf 3342661) (lf 891820483057057842) (lf 3342661) (lf 3342661))) (node (node (lf 34636696870927) (lf 6862873421732043227152) (lf 34636696870927) (lf 34636696870927)) (node (lf 1026932878649893058) (lf 7231754255613330292744) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 140203773255855) (lf 945837291111497748) (lf 140203773255855) (lf 140203773255855)) (node (lf 3506559) (lf 9224480053213180903534) (lf 3506559) (lf 3506559))) (node (node (lf 129754184654988) (lf 6862945487022662680606) (lf 129754184654988) (lf 129754184654988)) (node (lf 1695823) (lf 882780298319118344) (lf 1695823) (lf 1695823)) (node (lf 140754200477940) (lf 9224281848650087874586) (lf 140754200477940) (lf 140754200477940)) (lf 927831143905607708))) (node (node (node (lf 1171471) (lf 927848737299611694) (lf 1171471) (lf 1171471)) (node (lf 3825639449) (lf 725157614459142152) (lf 3825639449) (lf 3825639449)) (node (lf 8120901719) (lf 1062926485121548300) (lf 8120901719) (lf 8120901719)) (node (lf 3473689) (lf 1062960569982205990) (lf 3473689) (lf 3473689))) (node (node (lf 14362787992) (lf 927853684363739212) (lf 14362787992) (lf 14362787992)) (node (lf 4228309039) (lf 134148203511841) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 1098956382188945422) (lf 1990819) (lf 1990819)) (node (lf 3424599) (lf 134148204068914) (lf 3424599) (lf 3424599))) (node (node (lf 270353) (lf 7527046280379342618640) (lf 270353) (lf 270353)) (node (lf 48933166964745) (lf 8707502788712033533960) (lf 48933166964745) (lf 48933166964745)) (node (lf 9445818464107209818288) (lf 9002893894868871446548) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 900827137522073616)) (node (node (lf 130853696299150) (lf 7379508364282998194206) (lf 130853696299150) (lf 130853696299150)) (node (lf 131405532717199) (lf 9002920909869565952008) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144052860663513274) (lf 3355787300) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 878297595452440606))) (node (node (node (lf 1187857) (lf 918833290969448500) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 891789696731193356) (lf 1531963) (lf 1531963)) (node (lf 67626072694811) (lf 9003074034455920082956) (lf 67626072694811) (lf 67626072694811)) (node (lf 3227941) (lf 107756703334442) (lf 3227941) (lf 3227941))) (node (node (lf 6107144219) (lf 1135020368882270286) (lf 6107144219) (lf 6107144219)) (node (lf 516157) (lf 108862456250410) (lf 516157) (lf 516157)) (node (lf 8121098345) (lf 891790798524825614) (lf 8121098345) (lf 8121098345)) (node (lf 3244397) (lf 9003083072441500418116) (lf 3244397) (lf 3244397))) (node (node (lf 22542605918217) (lf 7822176175558769311768) (lf 22542605918217) (lf 22542605918217)) (node (lf 181424653697099) (lf 693629116385280008) (lf 181424653697099) (lf 181424653697099)) (node (lf 139104933028021) (lf 945840589646364698) (lf 139104933028021) (lf 139104933028021)) (lf 756694357796782104)) (node (node (lf 16174686383) (lf 8043699237328807100446) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 639588116256112652) (lf 7583965201) (lf 7583965201)) (node (lf 1153060609606975676) (lf 1062957271447273508) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 1080971123556745246))) (node (node (node (lf 7674638256168252850316) (lf 981884785264377910) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 104466222637210) (lf 81366276644884) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241869853) (lf 8781343811501069385742) (lf 6241869853) (lf 6241869853)) (node (lf 3359031) (lf 1071967769371164714) (lf 3359031) (lf 3359031))) (node (node (lf 15944730714125) (lf 1080983768276009050) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515697) (lf 1062957271447273505) (lf 1515697) (lf 1515697)) (node (lf 132507057627309) (lf 9224434964440348983310) (lf 132507057627309) (lf 132507057627309)) (node (lf 3506553) (lf 8781596046065551425610) (lf 3506553) (lf 3506553))) (node (node (lf 163831125213227) (lf 7600896313666168111132) (lf 163831125213227) (lf 163831125213227)) (node (lf 100344827939109294114947084) (lf 891787497707978760) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140204444672215) (lf 1071941381091835930) (lf 140204444672215) (lf 140204444672215)) (lf 1116982327987077144)) (node (node (lf 29140480991253) (lf 8043618178033072422952) (lf 29140480991253) (lf 29140480991253)) (node (lf 1089988771796639938) (lf 693631311247785996) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1153061709118554302) (lf 135247849914404) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 954870334661230632))))) (node (node (node (node (node (lf 40133852274697) (lf 1080956280485314600) (lf 40133852274697) (lf 40133852274697)) (node (lf 93089501971846011145191444) (lf 6862999537914772619308) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135158341) (lf 76968364376076) (lf 64327135158341) (lf 64327135158341)) (node (lf 1056881) (lf 1108016358136594468) (lf 1056881) (lf 1056881))) (node (node (lf 679957) (lf 1144014371850010678) (lf 679957) (lf 679957)) (node (lf 1548349) (lf 84664811528218) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 78068681310222) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 1126015363751493674) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280076) (lf 1117024659922944112) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 111061479784522) (lf 1614019) (lf 1614019)) (node (lf 1080994217999302828) (lf 81366410887188) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3391869) (lf 9003074068540780544074) (lf 3391869) (lf 3391869))) (node (node (lf 24741897609229) (lf 9371783744745506291740) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 1071931485487153160) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144050661371822262) (lf 945840589646479386) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 756694358065217564))) (node (node (node (lf 1207006484530069517) (lf 1080958479508570156) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11437512784544570728498) (lf 8855419042361449857082) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 65426781003847) (lf 1071933684510408716) (lf 65426781003847) (lf 65426781003847)) (node (lf 3211535) (lf 107759119400998) (lf 3211535) (lf 3211535))) (node (node (lf 116558702772373) (lf 954873083104755784) (lf 116558702772373) (lf 116558702772373)) (node (lf 12685058205) (lf 10804838436) (lf 12685058205) (lf 12685058205)) (node (lf 778273) (lf 1098956382188912654) (lf 778273) (lf 778273)) (node (lf 3293515) (lf 108858631045170) (lf 3293515) (lf 3293515))) (node (node (lf 10551960982613844549658) (lf 6346391609265000529936) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 5839069255) (lf 8781280757807751200776) (lf 5839069255) (lf 5839069255)) (node (lf 1974385) (lf 882786895388819476) (lf 1974385) (lf 1974385)) (lf 734173610343907344)) (node (node (lf 26941189349391) (lf 6862963501421172195358) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028197523471) (lf 1098953083654127624) (lf 61028197523471) (lf 61028197523471)) (node (lf 2056315) (lf 9003074042152501477402) (lf 2056315) (lf 2056315)) (lf 981874339434151964))) (node (node (node (lf 1215997190170869775) (lf 981880387217866798) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12416639157) (lf 88519813185544) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 8707745985290935238668) (lf 8120901705) (lf 8120901705)) (node (lf 3473693) (lf 1098993765584617510) (lf 3473693) (lf 3473693))) (node (node (lf 10330573028833030774792) (lf 1117004868713644108) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8523341855) (lf 141300532297766) (lf 8523341855) (lf 8523341855)) (node (lf 16443547845) (lf 78072305303566) (lf 16443547845) (lf 16443547845)) (node (lf 3490139) (lf 1099009158747635762) (lf 3490139) (lf 3490139))) (node (node (lf 29140078370853) (lf 7822320286348798918672) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135754527527676485877768) (lf 666607514057605128) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846348531) (lf 8781596016378737475604) (lf 16846348531) (lf 16846348531)) (lf 963859940119330832)) (node (node (lf 3288719377) (lf 9297969747952281223198) (lf 3288719377) (lf 3288719377)) (node (lf 1071970524325265550) (lf 1098953083654569992) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 68727732084845) (lf 130849266024484) (lf 68727732084845) (lf 68727732084845)) (lf 900809546275553310))) (node (node (node (lf 82209907429036952849055752) (lf 1080962877555081268) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 67624193450027) (lf 78073982910478) (lf 67624193450027) (lf 67624193450027)) (node (lf 120410684874907) (lf 666610813532012558) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162411) (lf 130849266090026) (lf 3162411) (lf 3162411))) (node (node (lf 6107389979) (lf 1080980471888609364) (lf 6107389979) (lf 6107389979)) (node (lf 499745) (lf 134148203560993) (lf 499745) (lf 499745)) (node (lf 62129453998121) (lf 7748542316153569624078) (lf 62129453998121) (lf 62129453998121)) (node (lf 3441009) (lf 9076707920249398837318) (lf 3441009) (lf 3441009))) (node (node (lf 57727112224777) (lf 6862900449926877265948) (lf 57727112224777) (lf 57727112224777)) (node (lf 119860459299010) (lf 891787497707962376) (lf 119860459299010) (lf 119860459299010)) (node (lf 9298276040563618513108) (lf 909811792090546202) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 810737553325326360)) (node (node (lf 16174686377) (lf 9298113863140357341214) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 9076437672385918910476) (lf 14027432137) (lf 14027432137)) (node (lf 115457138711704186634747998) (lf 1098987168514752548) (lf 115457138711704186634747998) (lf 115457138711704186634747998)) (lf 774711505823563816)))) (node (node (node (node (lf 110511187435657) (lf 1135014319756378152) (lf 110511187435657) (lf 110511187435657)) (node (lf 134702591025301) (lf 7527109346167288709164) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632852) (lf 909804095509135372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105585) (lf 111055640805414) (lf 2105585) (lf 2105585))) (node (node (lf 1220629) (lf 954865386523361338) (lf 1220629) (lf 1220629)) (node (lf 8389107771) (lf 88521021210650) (lf 8389107771) (lf 8389107771)) (node (lf 8523604059) (lf 78072305188878) (lf 8523604059) (lf 8523604059)) (node (lf 3473729) (lf 135247849914410) (lf 3473729) (lf 3473729))) (node (node (lf 103914386186381) (lf 1135043456478969976) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 141303216980072) (lf 1613893) (lf 1613893)) (node (lf 69826572574799) (lf 891794094777729044) (lf 69826572574799) (lf 69826572574799)) (node (lf 3506557) (lf 1098993765584797778) (lf 3506557) (lf 3506557))) (node (node (lf 59926403915789) (lf 8043735265026314502172) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 74770146476040) (lf 130306155323533) (lf 130306155323533)) (node (lf 2039929) (lf 1125984577425653786) (lf 2039929) (lf 2039929)) (lf 810737553593761820))) (node (node (node (lf 112711552868493) (lf 810743601377476654) (lf 112711552868493) (lf 112711552868493)) (node (lf 135252682408119) (lf 8855355999663247949896) (lf 135252682408119) (lf 135252682408119)) (node (lf 135804116164807) (lf 891789696731267084) (lf 135804116164807) (lf 135804116164807)) (node (lf 3440913) (lf 909835981346619430) (lf 3440913) (lf 3440913))) (node (node (lf 12282224793) (lf 981894680869027912) (lf 12282224793) (lf 12282224793)) (node (lf 16980091037) (lf 10804936740) (lf 16980091037) (lf 16980091037)) (node (lf 729121) (lf 882783596853936142) (lf 729121) (lf 729121)) (node (lf 3457357) (lf 945866977925742642) (lf 3457357) (lf 3457357))) (node (node (lf 12819095707) (lf 7600770206279531741200) (lf 12819095707) (lf 12819095707)) (node (lf 117661167575234) (lf 639585916427550728) (lf 117661167575234) (lf 117661167575234)) (node (lf 111225898279995991730552880) (lf 882786895388885012) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 774708755769425936)) (node (node (lf 61026049810447) (lf 6641611579735509680158) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929432590) (lf 882780300735184904) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69827243499579) (lf 3355754532) (lf 69827243499579) (lf 69827243499579)) (lf 1144003926019784732))) (node (node (node (lf 113811198713999) (lf 1116988376039227438) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622761) (lf 74775448584200) (lf 12416622761) (lf 12416622761)) (node (lf 51133398278171) (lf 8707809035685718540300) (lf 51133398278171) (lf 51133398278171)) (node (lf 3408159) (lf 134148204068902) (lf 3408159) (lf 3408159))) (node (node (lf 12416393353) (lf 954876381639639118) (lf 12416393353) (lf 12416393353)) (node (lf 17114325179) (lf 10805379110) (lf 17114325179) (lf 17114325179)) (node (lf 860199) (lf 1125977980355887118) (lf 860199) (lf 860199)) (node (lf 3408225) (lf 891820485338775620) (lf 3408225) (lf 3408225))) (node (node (lf 30239724216359) (lf 6346391613663047041048) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455598217) (lf 7231790284410349322248) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727597867093) (lf 8781713109969049321492) (lf 68727597867093) (lf 68727597867093)) (lf 1116982327450206224)) (node (node (lf 7583703085) (lf 7600896314765679738910) (lf 7583703085) (lf 7583703085)) (node (lf 7583965263) (lf 9076870015751124008968) (lf 7583965263) (lf 7583965263)) (node (lf 114852675792889672658288700) (lf 115454224252964) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 927831144039825438))) (node (node (node (lf 114908697059465) (lf 837769597188259894) (lf 114908697059465) (lf 114908697059465)) (node (lf 67623924949019) (lf 88520215904270) (lf 67623924949019) (lf 67623924949019)) (node (lf 120410617757850) (lf 693632410356760590) (lf 120410617757850) (lf 120410617757850)) (node (lf 3391789) (lf 1062957271447273514) (lf 3391789) (lf 3391789))) (node (node (lf 120409073901723) (lf 1144030864524427348) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564857) (lf 111061479538738) (lf 1564857) (lf 1564857)) (node (lf 68727060930605) (lf 8781596013080202592270) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539313) (lf 8781596043866528170054) (lf 3539313) (lf 3539313))) (node (node (lf 12349472937) (lf 9150296715071022415900) (lf 12349472937) (lf 12349472937)) (node (lf 59928551710789) (lf 1062924286098178056) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298262528114529304756) (lf 1125984577425555482) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 900809545872900120)) (node (node (lf 3691421747) (lf 9298140884738121613342) (lf 3691421747) (lf 3691421747)) (node (lf 14027399313) (lf 666609714020384780) (lf 14027399313) (lf 14027399313)) (node (lf 115457138711701987074490430) (lf 115455700910116) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 819747502097350696)))) (node (node (node (node (lf 109962438246537) (lf 819749701120606252) (lf 109962438246537) (lf 109962438246537)) (node (lf 1098981675520925844) (lf 9150539918246993887276) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134704470319253) (lf 1071933684510392332) (lf 134704470319253) (lf 134704470319253)) (node (lf 3482023) (lf 108856349179942) (lf 3482023) (lf 3482023))) (node (node (lf 46731190542357) (lf 1080971125435793466) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009373) (lf 1157540563290570778) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 78068681326606) (lf 6376054815) (lf 6376054815)) (node (lf 3178821) (lf 1126029657402867754) (lf 3178821) (lf 3178821))) (node (node (lf 846764701413228684) (lf 5829855753602429288464) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 178126521466949) (lf 630578717172793352) (lf 178126521466949) (lf 178126521466949)) (node (lf 140203907735759) (lf 1071938082556903444) (lf 140203907735759) (lf 140203907735759)) (node (lf 3408255) (lf 1108015258624950376) (lf 3408255) (lf 3408255))) (node (node (lf 130304812884109) (lf 9298140883638609985564) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062963875027697804) (lf 1071931485487185928) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 113643749955258445145505848) (lf 9224263834251578359834) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 900827138327379996))) (node (node (node (lf 112161729937549) (lf 900827139535339566) (lf 112161729937549) (lf 112161729937549)) (node (lf 3825655833) (lf 88520082333708) (lf 3825655833) (lf 3825655833)) (node (lf 135254360342726) (lf 1071933684510441484) (lf 135254360342726) (lf 135254360342726)) (node (lf 3375385) (lf 1071965570347876390) (lf 3375385) (lf 3375385))) (node (node (lf 12215107736) (lf 1135017068199903304) (lf 12215107736) (lf 12215107736)) (node (lf 4228341807) (lf 6979616801) (lf 4228341807) (lf 4228341807)) (node (lf 17181573280) (lf 78072305238030) (lf 17181573280) (lf 17181573280)) (node (lf 3391829) (lf 1126015363751493682) (lf 3391829) (lf 3391829))) (node (node (lf 270367) (lf 9297870661063897497616) (lf 270367) (lf 270367)) (node (lf 57729259987013) (lf 7305550239107557474312) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057660081) (lf 1098959680723894292) (lf 132507057660081) (lf 132507057660081)) (lf 819744752043212816)) (node (node (lf 131404458745999) (lf 8855220868584682405918) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967751) (lf 8781541966586139164680) (lf 131405666967751) (lf 131405666967751)) (node (lf 139105067032763) (lf 129749620146212) (lf 139105067032763) (lf 139105067032763)) (lf 774708756708950046))) (node (node (node (lf 113261375783055) (lf 819754099167117364) (lf 113261375783055) (lf 113261375783055)) (node (lf 16711622825) (lf 76968230133772) (lf 16711622825) (lf 16711622825)) (node (lf 67626341195803) (lf 1098955282677825548) (lf 67626341195803) (lf 67626341195803)) (node (lf 3522847) (lf 1099009158747635750) (lf 3522847) (lf 3522847))) (node (node (lf 32437673631771) (lf 1080977173353726030) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819226783) (lf 141303216980006) (lf 12819226783) (lf 12819226783)) (node (lf 974919) (lf 8781532962685419290638) (lf 974919) (lf 974919)) (node (lf 3514795) (lf 1071964470836527172) (lf 3514795) (lf 3514795))) (node (node (lf 1384489) (lf 8043492068447412797464) (lf 1384489) (lf 1384489)) (node (lf 114362699776136) (lf 9002677715489687502856) (lf 114362699776136) (lf 114362699776136)) (node (lf 139104664576213) (lf 84665214205978) (lf 139104664576213) (lf 139104664576213)) (lf 878287699444989976)) (node (node (lf 11879702701) (lf 9297996769550045495326) (lf 11879702701) (lf 11879702701)) (node (lf 5436448785) (lf 639588115316588556) (lf 5436448785) (lf 5436448785)) (node (lf 139105067245757) (lf 137447141163044) (lf 139105067245757) (lf 139105067245757)) (lf 981874339568369694))) (node (node (node (lf 114910844559501) (lf 927848737836482614) (lf 114910844559501) (lf 114910844559501)) (node (lf 94905178124558541550600218) (lf 1071934785297694734) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869909) (lf 7305604285601620901902) (lf 6241869909) (lf 6241869909)) (node (lf 3375413) (lf 1126008766681628714) (lf 3375413) (lf 3375413))) (node (node (lf 119859250954395) (lf 1117010366271782998) (lf 119859250954395) (lf 119859250954395)) (node (lf 1548473) (lf 135250735710258) (lf 1548473) (lf 1548473)) (node (lf 1639378441399271468) (lf 1107963581578412046) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3424633) (lf 1107994367903989830) (lf 3424633) (lf 3424633))) (node (node (lf 32438747504683) (lf 7527046286976412385308) (lf 32438747504683) (lf 32438747504683)) (node (lf 59929625468997) (lf 1125974681820889096) (lf 59929625468997) (lf 59929625468997)) (node (lf 69827109511223) (lf 945840589646413850) (lf 69827109511223) (lf 69827109511223)) (lf 963859940656201752)) (node (node (lf 33538661834789) (lf 9298275992726942973982) (lf 33538661834789) (lf 33538661834789)) (node (lf 50033618231379) (lf 8781316788803793485836) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204310388927) (lf 129749620686884) (lf 140204310388927) (lf 140204310388927)) (lf 927833893154439208)))) (node (node (node (node (lf 42333143965709) (lf 927836092177694764) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772796967) (lf 8043618184630142189620) (lf 31339772796967) (lf 31339772796967)) (node (lf 134154714497172) (lf 882782497342275596) (lf 134154714497172) (lf 134154714497172)) (node (lf 3178765) (lf 135247849472038) (lf 3178765) (lf 3178765))) (node (node (lf 117108525703317) (lf 918844286085726280) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685107373) (lf 1098966830100152346) (lf 12685107373) (lf 12685107373)) (node (lf 778333) (lf 945833992576614414) (lf 778333) (lf 778333)) (node (lf 3424585) (lf 107759119401010) (lf 3424585) (lf 3424585))) (node (node (lf 52228882915343) (lf 6346382602065745772560) (lf 52228882915343) (lf 52228882915343)) (node (lf 1026937276696404162) (lf 7305541231908302716936) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 139654084813006) (lf 81370840088596) (lf 139654084813006) (lf 139654084813006)) (lf 3539327)) (node (node (lf 1062952877965025420) (lf 7379454321087469649950) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 61028197556295) (lf 891787497708077064) (lf 61028197556295) (lf 61028197556295)) (node (lf 1153058410315284664) (lf 9076743924857162055706) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 927848736091652124))) (node (node (node (lf 25840603766799) (lf 954858789453594670) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639541) (lf 666607520298729480) (lf 8120639541) (lf 8120639541)) (node (lf 5973401625) (lf 1071933684510507020) (lf 5973401625) (lf 5973401625)) (node (lf 3490073) (lf 1071967769371164710) (lf 3490073) (lf 3490073))) (node (node (lf 14362787998) (lf 954875282128011340) (lf 14362787998) (lf 14362787998)) (node (lf 4228309023) (lf 137447141048353) (lf 4228309023) (lf 4228309023)) (node (lf 1597603) (lf 1107963581577904142) (lf 1597603) (lf 1597603)) (node (lf 3473751) (lf 135247849914418) (lf 3473751) (lf 3473751))) (node (node (lf 1319071) (lf 7822194185559232315408) (lf 1319071) (lf 1319071)) (node (lf 57729259986953) (lf 8781289765007005958152) (lf 57729259986953) (lf 57729259986953)) (node (lf 1153054011731607728) (lf 7748524305053594992660) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 918823943845543952)) (node (node (lf 130854635823246) (lf 7600869293167915466782) (lf 130854635823246) (lf 130854635823246)) (node (lf 131405532684431) (lf 945830695518486536) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144052860663316666) (lf 107756703268900) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 810737553727979550))) (node (node (node (lf 9346855575561) (lf 927840490224205876) (lf 9346855575561) (lf 9346855575561)) (node (lf 33539064487979) (lf 1062926485121409036) (lf 33539064487979) (lf 33539064487979)) (node (lf 67626072629275) (lf 9076861010750892507148) (lf 67626072629275) (lf 67626072629275)) (node (lf 3309861) (lf 108856349179946) (lf 3309861) (lf 3309861))) (node (node (lf 50031738724379) (lf 1144027565989544014) (lf 50031738724379) (lf 50031738724379)) (node (lf 516153) (lf 115454224187425) (lf 516153) (lf 516153)) (node (lf 7584161833) (lf 8707754993589701623822) (lf 7584161833) (lf 7584161833)) (node (lf 3309933) (lf 7748542346939895201862) (lf 3309933) (lf 3309933))) (node (node (lf 57727112241189) (lf 7527046284777389129752) (lf 57727112241189) (lf 57727112241189)) (node (lf 181425459003467) (lf 74769341120520) (lf 181425459003467) (lf 181425459003467)) (node (lf 136905641074869) (lf 1062934181702828058) (lf 136905641074869) (lf 136905641074869)) (lf 774708756306296856)) (node (node (lf 11879686313) (lf 8043708244528061857822) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 7305550241306580729868) (lf 14027448525) (lf 14027448525)) (node (lf 1153060609606910140) (lf 1071964470836232228) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 1116982328389730334))) (node (node (node (lf 7674638256168252850312) (lf 1080963977066709046) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 137451705696443) (lf 81366679298068) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241820749) (lf 9076491716680959082510) (lf 6241820749) (lf 6241820749)) (node (lf 3359035) (lf 1107996566926999594) (lf 3359035) (lf 3359035))) (node (node (lf 51129237069845) (lf 1080983770423492698) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515681) (lf 945864784204152902) (lf 1515681) (lf 1515681)) (node (lf 139104127590605) (lf 9003083042754686468110) (lf 139104127590605) (lf 139104127590605)) (node (lf 3539321) (lf 9076743951245441122378) (lf 3539321) (lf 3539321))) (node (node (lf 163831125229611) (lf 8043618171436002656284) (lf 163831125229611) (lf 163831125229611)) (node (lf 100344827939109294114897932) (lf 909801896485896200) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140204444672183) (lf 1125984577425588250) (lf 140204444672183) (lf 140204444672183)) (lf 1134996726496591896)) (node (node (lf 64324987412517) (lf 9150485872852442087464) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089990970819895490) (lf 693631311784656908) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1153061708850118846) (lf 1071986461069115428) (lf 1153061708850118846) (lf 1153061708850118846)) (lf 963862690173468712))))))
set_option maxRecDepth 524288 in
private def p35866 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e408241038272040a084c139021117ae30085ea8bdb18042f645e78c02179a2f4c6010bd1018609e80608b2b18142ca45cd8c061732033c13d00cd018e09e80628a57181c29545318c0e14c2064c13b0191031609d80c4818704ec06145cf8c06173a2e9c6030ba5172e30185ca8ba3180c2e8452d8c0e14b2342c6950d09192e34a864a8d0f1b5c36346558dae1952312c6870c49188e36586228d6b1bac35a46af8dd61aba33ac6eb0ce919c637586708d7b1be435e46b98df21ae234fc6f90d3d1b0e38486c28d5b1c2435646818e121a02360c7150d811b4e37886dc8c431bc431044b38db212ca368c6d309651b3e36884b28d9b1b3c25946918d9a12ca175c69105d51a3e34782ea824b04dc0924127826e049a094c1370251048e09b812280cb04f4032412b826e04aa7d3c3d91f65182e3058fa69f5f182c7d74fab828a3eaa7d1c3071f453d5e14f8f569f2b0a547ca4f85827a3e127cec47d1f393dde3038f769f63093c4bc4f5587ce3d5278fc24f1e7502060a2808080f7051403d407f828a01fa08ac14102290c76183831c80fb051403e41138282044a088c1410221045e0a0811686cb0c2c1b2453f8c1e14fa29ec60f0a7914ee307853a8a73183c29c431b860e0c6a190c30706410ff618683fc8c1b181c78f432f86120cba196c30906590ffe18683fe86d30c2c1b440d1828603421b3c30b06cd178630585e08b4b18342d245ff8c1217fa2d1c60d0b45167e306859e8b3b18342ce4133827e04ca2fec6090bf917ee30485fa8bf318242fc45df8c16177a2eec60b0bb9176e30585da9e8b05147d846f785563d12349c2eb09661bdc34946898d120baa7e1c2eb0d2a1a4a7e0c12d00a906fe1df8330837b06f417881be9f7f100c18a4401861a10027dec3f90acd18a636586288d7f1ad437586be9f7706240be4fb9883a159a7dbc12d017d28c6096805a8e071c0c0be4a2f8082010c4da4a139462284c2778a2e9f6b04e404b82410191158600381cd003a3e2a2abc5570ac213027d9c60703a6139c2984fb187e207a403f4faf855e177a7a8c3df1ea13eb61f384b68a5f181c2974fab87de01f27d4c1c90a593e9e2b285dc8b43182c129855d0b4104660a081189f4b0a6c2e84fa3898a0c727d0c31107a60dfa7cfc13707960114318c4b30c6204aa1a2c44106220d127cec139051a037c0824f9b887e03127ccc13d003e121c0844f9782720a5c00e81089f2b180c24085550ba51a8e2a2830d082e0ffa31ac6350d2a1a8a322c097090619127c7c6ed0c671b5c3194f8583aa0f74031463f8dfa1b5c31f80c78276031a1bdc47906f53e062448f8112e6174a516c4310171266609d8245089603147c28598930f122414d85d3020a25ce38786498dae192232bc6571332261c07289728caf3e3c4ec80d91459186e30d86569f2713941218f919e5214c27c7c0df01ae27c21a5c34b00293e3614d84890b9e3dcc2ca46458276191231dc6f90c751a3634682ea9ecb3d941754f8b827603240338f6f8c761be4317461982761bf430c8f6e8cfb1c5433e4f899e92041a7c3c2450b2a03247c2c6fd1f071b5c31f4f81853604227bac5511ee918c632686cc8c2f185c3184f7f8dc6193638a864c9edb3db435c461d89661b3430e864d024d3df618384c506411916064864502113dee05185669edf18fc06246798aa20a5410585990cf21c2437a414b9ede052a791c61b0c6919be0e784ef0532064c2988f230cdd3de61068f410c711ba61108f2a8d430c4c7b781488c8b191438486388ae3185c374456b8df61bac35044b98ae212e42b546658c3619927bbc1d507ba14c27bac2950ba53dce37a87078e121c1a7b8c3170d3a19840a64f6f8cbe1a6e365869a9edb1be438546418c3619027b5c371030e017c49e4f6988620cc27b3c609096d25e60ef816c92eb25d4147828b12f125d64ba829913093d9630a868c86630c24198435387ce0d4a7b1cf4902113d0e2598f4308213d7e2598f5f0bd53d862598f2f1ebf1c4c3664f5d828212da7adc14105420b2418243fb87f611ba7acc2fd05de06e27abc1d7033d0d4e18c83528a83183c1f685409eab0c641ca4f538c1e15027a8c36307811a2e34582ea9e9f0f8425b43fb87f60ff42a58472863f0c1c18f4df59bea0baa7a6c30900013d2e2a385848def186c36c46158c2a1bda7a4c4b30c8a1c243674f339e66040a7a3c7090cdd081e15a82069e8b050401881169e871b3c35bc7090d6d1b5630c86d509651ac636b86b09e7f0bac7978df58d121c4e38a87129bdb37d422d8dec840f0a2411981ed05d63cfc1034f418e1219e279fc6790e121a2a72ec26f1cb93cf60ef82a5033119ee37c867a9e770a9410a4f39854a077c1824f3787ce3cd618c83569e67192417586190d212b165618ac506093cc6164827c8cff1c5433f437b86b60dea195c309065517be30084990bdd3cbe30085ee9e5b1c243224f2b8c0e14bc794c2eb0dd21bac3474f238e121b9235dc7150d751c0637186b38e2a1aca36dc7010db51c0e791835e8c23199c30886db09ed19b621180be8c27184c336436186c23c8c0bf46278e06189a330c6130cc13c9e0a68f258cce196638086588c3f1c0430f4f238cd61a9e36586a6961f133c58746978e021a5a790c0fd0051198e38186629e3f0f640e984e70a5d) (ReplayFast.packedGroup 6 0x12244f74957827e05040a1895701ae253287ac4b506023d4a875c13f028243ac32b50f38c2e1a3a875c2fb0b4e177c87690eb027e27440a080d512fd43c611b90ef9fbe04aa876c13f028216bc2d5906ea1d704fc0a085a9130b26144eb50e9952629541b98a9aa1cf439c68c84091bc1439e203840b1a19429e0c38148959b43748534a4d84a202840684a43959a29340af8a42959b05740b38acca1cb0abc04f8118a1c703ac08b50e18876124c25950df84a6157c2d2408183c2020286ec32f07c20cc286dc2a50425436615681d70331435e2a385c2a1ab0d9c1ef8368a1a7150c2ea85c0a1a30f8c29f50cf833a2072866c3df05093f7615c82771fba04a2865c145028200d2864c5f10a3d1a860ae86a0945b04fc0a18a2c95bb2b7419c8a46a0ab415408250c78c761a32862c29b0b9d430e04b8095029542861f290a0834304b408c80f0833b067417c81a0a183006400983ef050942fe0ea83dd0a5d42f616b85190bfd42ee122844b1edf031c7b78064a17300fc161812aa16f0f5c23f86cea16b09240ec8174a16709142ca50b1859a04ca844c2d52111182e154860aa15f15048098f52a15b425c29f90ab87e2005a854c3ef00fd429e1ab832e998b331485383a5074e3a92853ceb307423aaa852c2db0265428e1f28080998b332c661839f198942860ed804f00f9427e2dc85faa0770b6481d509d8b7e170c2a185e0a1370b542fd5099a092173a84bc3ed0a7d3a7e75383391d3d425621a80bca1270f7c1e15091801a0342847c5a50b0d423612a80b6a11711947fb50898b0617fa843c1df053e0a0a842c3e30a36077429f508387da14e2840c5f10b0941fe2328366a0fb0aac08a50098b024022838c4ef20e141ee219854907f941e612b85a482d319947e1822102d141de15a82330d153d1e24487071e5a3d1c2e8810704e2064283ac489004613cc08389730ba141ce11f85510b2941c60e7852ca01f0b542c185fa9f970e1c1b24fc7855a14042ef4fad84b203427d2c18b201e3e940bd45598ab2130254bc39106390bd617a8a969ebb0bd47e54f5b85ea3f1a7a7c2f51f592b5e17a8f4e8d2b0bd47ae44b785ea1a52182c2f51eb50a1617a84b685070bd4182421b85060bb4142421984360bdc10c42f585ea2b5a837c60f13dd261606c8984862b4104297414b82960c52563c80d100e13bc3f342f585ea2b1a7afc49d058e3d7a836c2c70bd941ae38985ec9447262c4ee80d7144541a623480f292c7258c4d680df134d419e1fc846ea0cb010401f8ad0a0c712f42dd80ef0b7941860838f8520bf185c323505d848a112c2cb905b8a5e27662b886fa8c6b14bc7c780648c530a3c349460f9456035c4cb417f8c6a0d1a024c17f0c520122304c5a913b10c0e0038f8a85eb183c304851f0c1e182418182f5077e06e42904f898536007c7c450598de61c4c2f55057820e41568288642a0a704e414b80231f11414632681269fcf05bc00b4b0387f211b2568cfe706b92b1e56884cf099a2b1a568cb0309b62b42826c43108012c3e185800095af41345878ad6a09f0fe420d504d89921354568504b900e204428887e89f3f2154287884a82fb3e7c0be4679847e19e2824c7070d99411e7bb8f8f1f09411621a8330a08710d419750418ae21c6a356c6ad06fd40fe1c48364a07b006c0cc503b8a3a17fa81cc24d0b4540de0898117054e02aa81ac2a1022d40ce16b8132a063004412a80d09fff152c7ff502f85a240b6125822ea0571c1c345502980860192813c2cd04f9368e0448da2a04b11a47fb50238a4a0f8c7a9500386de400a810c29d04f9407e1868000952f0a940eb8304952b2a5c54a83048e030ebc380852ea03b150c80dc5650b8140661f48f52a02f101c6914c1f86e60dbc60f501586722d72809c3e3065937d66fa85ec987f023461f50118a4607a402b4ff589b23fd2807c18b004d3f9e7f386a8a01b0edc7f2500b85521782804c24d0b3d40168028034a00f0ccc0ab86a0a00b0aac0cd500386be11341ff8403062d4006209831e9fff11a41ff4ffd898e104c1904f8d89b23e347fa4ff9833600ea7fac4d7099638ca7c6cff508623e347fc4ffb898e0c727fcc4d90996390a7fbc54b08013fd626c84cb06620cbc5688acf1e9d3fce03580329fe3062c6044fef87c614f27f6c2af0b8118a6314866a9fd70a2434946258c4a1a727c6c4d91f193fa60ed81ba9fcf184c0bd4fe586920cb27f1c15d02913f8626b84d11c6d3f7e32a82ea9fbb19543414fdb8d6a1b427eccf2502f53f5e06580189fab08bc12580b89fa706ac0bd4fd186862d6a7e7c143027e02e27e6c12d00a53f1e13c8fc69f97150c2e185c10bea175c1824fc987d601fa7e3c27b060916c62d884c09f8b0abc08c4fb58dea1c1c2e74fb380be009a7d4c0871a2d3e96311866a9f430ab42f04f9f9e4a05227cdc2c31f3d3e4e08580f69f1b02342658e1a9f0f042c0564f818a5a3dd62b886d09ec7003c03f4f3983a63e4a799c1391ec5266609c8f328ac30f6c2b049878c063e3238ac1391f0119e630186788e1318147c34645888a191237cc139130d19be301866e8de311147da46eb8c0e3ea236ec60513310d161e983448db304ec7cd46d788fe3e82365c6031f491b1e3028f748d2b093c79c45998c0a16622cbc6050b2d041e09c8106820b)) (q (ReplayFast.packedGroup 6 0x14f629e85f11f1a2a822b1c3a5035e2b422acca95011a2a3a2abc5c7024114f62b18a9a84cf099c2d685ab13e1099e30489d0824304fc0a080f501762a8c54d8121015213bc17d830104ce16b40cd89ac84cf04fc0a080f501762a6c09080a909de0bec180819b134d048609f814101ea02ec55182fb0bbe02a42ac8a3905e627bc4eb847d0b5e0a344fc85fd0a1a048429e8267151914f609f8145126e0f740ea814312b604d479582eb0c92041404b809513ce271c86f84dd13ed04860a1813f12b608dc12289cd130627da02cc1a3028a04fc1ce805881530c0425a813f05f602a42ef80bb028203d45518f5313a627ac2d689f4815304fc0a080f5017604842e380a912fa278428e85568153171c090813f015226cc29e89b68153171c0908559017604fc0a080f505f6050c307892f21ea25643ed87dd13ea02a42f0492f8be204fc0a080f514720bfc0a2813505f6050c2e28489053617042a1859f153e24cc28b89cf12aa24bc4f182b7038e09142a882eb126a26fa499c29b09120bfc0a2813f026a0bec0a1895913a624cc4f982b7038e09142a882eb138a24d632489488c1f02ec09f814101ea155e54e84c9153104862ac80bb027e050407a8935096a0c047a9812080b30164307412185f604fc4fa85e10fba1f6c0a18959028202a60908557138a02a404a8a7a926b0bcc2e285bf126a25162ff85470b8124d62e285bf073a169c05d813f028203d417f81450be22a842e08543151e167c49a8a6100b225f45458981044a272a49ac13f028203d405d8a9f0ab228e40a28945126a24b44e9804312fa26c24a2c145027e24c44f5897d145d24d614d848905fe04fc09a82fb0286123449a894507a225844be89511372112c2a886cd129a26ba4b0c29b09120bfc09f813505f6050c4ac89f30896154436689c5129b3cb44a4c217011e04124a2c145027e24a44be8932926b0a6c17f8145027e04d417d8143056e010c49a8917048a15444958217011e3e7432186490cfe0bac0d382768ab304fc0a084b5060215647a9896c8de3068c0294559827e050407a80bb153615642b1ca9d0a522a622acc141027e02ec07a85590ac625c2307c04314c1158e17d85e1028204fc3c2814312921e0c090855712ca25a4054809914f5156609f814112d6259c07a80bb05fe17142d68aa30b7e17c42e08aa10a86167c54f896f0b222a62090c5630ab102ee09080e7017514f625a83010a2e14f2090c0bb027e050409080dd12cd171e17d909c8243038c05dc5c7096a0c0405d8f22823f1274836411d9f6a166205dc1430b8e258405d8a2908960914863814112fe05144a2813f13a204d417d830103aa0f7408e811f052e066c508411d828625840a28945027e274408e82c3057e42ec50e8a210006001485a89fc823f047c1ee81d50d260bac07f8f830189047e0ea8121023e0bac3198f83129902ee86385c7028625840a08145128a04fc4e880bb132a1bc41208237047a27f45108a1f21ea260c513865707ba127483c814312c205044bf813f13a204d42a6855f0aba28943078483088a4262863c5c7096a0c043038f239ea6289a378c5c721f62654791814312c205044bf8145128a04fc4e880bb05fe04d4175868b1f061c1c87589fd000a1bc451290c70b4943ae2e390fb132a3c8c05d90eaa1f704fc4e88141058e0afc32b8983144126560a085c712fe04fc4e882fb05260a6c50f89950c1d43ae0a18961028225fc09f89d1026a0bac3458f830e0e41e48638a25088a025c062494b9f0618cc224894aa18f15342ad860f0912173a791c145128a075487a8a26945704fc120823d134a270c2af907892f70bfc09f871f0e2217ac2b9859f0a9a156c4bd49ed85fe27562be85a2932f04fc0a082b5057627244c18656924709040e8800505d624843198922932b15742f0498585fe168a4c1c2ff0afe168a4c0c2ff05e608ba4bec4b50602146429e497b8b9e27ba4a5c00707b60324491c0fd00cd171e06d85c6924300140e88641a18e03222e4c01b00cd171e09f814104c303844b542278d1219f411340bb827e0bcc0a185a721d617ec130857f0afa02ea22bc6cf08ab1af42154261a1d60bec2d385df027e0504130845501ca037c2d6897088ab169c17985fb0ae617f40a281411306171c22a892301b224841ee83d11302145c4be44558c82112c12282fb0b4e177c4bd860308ae11540a28135028212d418086d50dfa3d4c2ca85c90d26252c06c892103aa26024a5c145027e24b40ea89d28b8f0bec2d385df12f6190417985fd0a1a17ec2b9894b0b8d260e09f814113aa03644c1497b827e05044c2494b828a050449180d9058624844bd83dd0a322602491c145027e24b41ee83d113a6145c4e74641827e05040a1894b01b2254a2e3c2e105be0b9422b8455027e04d40a084b50602112c36a86fd0dda3d4c2ca85c70a5a274c06c898084c3169c17990eb0bfa14342fd857305f6177c0a2813f026a12d418081431ea6248c13089d1128a28ac4b08a29144e180c14d8245089607541ee90fb1e4619047e1811d129b3e1407e80c484c3051409f813504c209a44ab80d713da27bc49890fd13d5248e0a281350282050c4bf8997132a248c4a6899304c209a487ec603048a112c0ea83dd1f8643ee37f86ef0b2a171c29650f9932a035c4f650f781ae) (ReplayFast.packedGroup 6 0x65c0ca8282927b07fc1028c66927717c42c349398112332a49bcca509a6326a49ac935194924ce4998c82926b136c670493389aa324a232c46520fe43341b4414b82be0cdc0a54931811231c2497c1891e4e3eea491c33902ba052a490c47100b1247e0ee81b882d308d40b447dd827643c2342c6070d091b2609e86c8812304f4048453d827a14f23ecc1371ebd1c5624390528e13181479c4261856a098206ec13d01b91be61e690e08de304f485b46e1851241da36fc0591eb9158622485608db70a6c38a46cb82761c22194c3df065109a60ea8268832707240c9468b853241d2339c6030df10dee1e5837a81cf112c073419f87ba067a338c489218905ce2638419063d05c60b982fd02e1195e22590b28c23151c840460f89b23f82304c4890d9516fe16d85fa8b4309642d244ff898a2a5a1d4c2cf213d0ca61f0831d0636131c20f426987ba018c7c7819e84cf111c271859684cb075c0dc4261851208cc34741938a2614ba0c8ccdd19e60e7c674410183b203fe16881b881eb0bf417c821281cf09142cb40dd851607347e1405981ea0164073805901ea037407a8059027e0504071896680b3050402c897f01ea04fc130405981ea0164275813f0db6255c06b8101032603fc16f8269132e182422581910c1e43dc365870b0c76031c07a86db01ae04fc0a2893112ae04040c980ff056e26d415a83291391064607a86db12ae035c080819301fe265c304844b027e050415d8657056e26d415a89c904ca0514498828d00b213ac09a84b504ce18441ee819112c614044ee801f090e0ea437686330d621b54031837d074600f41ac89df0a3a0f0a1d4c145027e24c41ee830105e6067c28681ba83230f7400e81910ce618cc03383298006001485a89a484cf04fc0a28931028213e427d89dd0076007c52c4193828a04fc07a86db01ae24c402c81410c0e180c30889ef09f213ec4ee803b003e28da080c145027e03d436d80d7126201640a082f3039a071c0ea8963136a184427d81010a3225142fe4101828a04fc07a86db01ae24c40ea861100b205040e6896309f6183c2df826715d209ac57c40ff827e03d436d80d7051a255c09a814105f603fc25084a9087e111422589e913ca18244f68a2b0cae3f0c4bd85a721da156c2ee40ff827e03d436d80d712ae0164275814101fe08dc122823d139218244e189830cae040430790f721da1b2c3828713032612544f485811309064e2f585731309040617d85a10aba435c2ee40ff828a04fc07a86db01ae24c41468957026a050425a868f1f861a2c17586710d5e15c43888f2d1f06252c4ed86df124604040c98693090e03fc2418a23019227940018f34832703d436d80d7027e276c0a28931051a016427584b50602127c194852d0c2214fc0c9860f0ba2099c28b8519145e277a0c9c145027e03d436d80d712620a344ab805909d6050427d84f912c6277400e81931f2e430c1bf4329893e00f409f80f50db6035c3eb87d9028a24c402c84eb028212d4179850d0752277c1e183c506b20ca44f484950cae17f42ff85470b8213fc4ee801f06f9040609a86db051a1a2c36f8fc30e221a3c2b88617028a04fc07a80d712620164275814105e60404031849f003a007c4b18a230a0213f430786110ba2067c2d382670a1a17f236fc145027e03d436d80d712620a3402c84eb02820f5c1ee8a230c2213e427e860f12c600747a341018d1e1a4c30b810100c51b6e07a813f01aa2742364c1d507ba3e42353c47b0b951a161ee8f751eed184609f81411326035c4f5460981ea1824514460f81ea04fc0a0906e8c1304fc0a090f88b6309ac112886e89ff13fc2d844f58d0a1c421dec549085e100210bc3bd06d103d609f814101ea2a2c2678a98833f075429640bb92e6041a048c1d507ba3e0202cc13f028203d405d8a9b151a024417d830103360162054c13f028a014a02cc19f0036016405d81410152051449d8941123e0ae4248847d051a415a0cfc059017604fc0a080f5151a2a6c0a282fb096a0c0452a819f0316085c1cb90e91279085e09f814101ea02ec02c830105f6067c54d8a8d14aa062c0a2893b128213d42d3891f051a11f405484910286246417f835908c61b243258105011e025404b8939127e407410b44f5828a0bec2ef8aa30b5a250a02cc0bb027e050407a805909ea2a4c1b5836689eb0dac0a2814105f60c041ac8ff921d1048621a8fce80b304fc0a080f501762a6c5468059012306245444059817604fc0a080f501522a6c25a809102422a4c1cb801b151a41945308145027e01641af86a90c261bc40bd4059951a016483284910c1213d202cc6df0dc21a9c309835d00b205ea304cf850c561934092412186020bec0cd81208ab3417c0334121861615640908819000115664128b0e824302a424882b906b204fc0a080f501762a6c546812114c204a432786c30aae1564308817a8ab3051409f86f08aaf11ec2d68462824302ec09f814101ea2a340548a9b007e05ec33386db09ee16b409f814101ea2a8c17f82fb06020bcc2e281210b81024605d813f028203d454680a905f60c040a190cb033e25dc4af8a15141e11f424882b9051a02441b38a9281234194094864f1e5a0244082453d84822482090c54b0ab102a609f814101ea02ec05481210a7a155a2e3c1ab15a1))) (q (q (ReplayFast.packedGroup 6 0x254455c818714bd01a625580af027604f403980690e4501ce25582d3026a1d6c03987bd0506043c09947bd94fe12ac3ad807315be00ac169813b0eda1ef400081b90ec11ef67ac87658ebe05dc3b147618ec205dc3b2476d8ed61db4000475b827604f4391c7230e420002255c13702761d6c06584aa8f73077c0cc472985a22612255c7291f8a12ac394813702320aac3dc47b583c20662255c24b15ce295c007800d0e5202cc125891714fe04dc3da82a1095626f44e089bb02ee26bc85089bf06561ef23dac729023112ae09b84ab0fc21f8c00044ab854204dc255899d028e29f40428aac89570a84176895101a612ac17382e302ee1ed42e887050cfe09d43e2814714fa2ae455f8201157a08bc26185430ad215fc2de47c5826e267c4cd89a321420cac4d087bd864a29740c38ab08f6b04dc1368aad028e1ecc3da80008d0f1a1c2e7472994ae245c12587291256043c53f8135026e01cc182828305a2254c3e281770f79254e09b8a7f000224b40bb87ba8e5304f409b802b0e5124a615581e10056066248bc917125201a452b49299252254a52bc13d026e1ca24a9c13702761d6e3ad8759000125460c4818b14ad24a606581128cf71c2c33d820c924f0aac0cc4917922e032c48b892712a229fc08980731252092c1828137125605dc496c7c30f8a0002495c1370f731edc3dc80009253249c089891700e624ac1258135026e0a0c16889289257249c0898073026e0bb40dc89298f7a1eec0004927827a04dc4938ad91259249e4a8891714fe032c09b813d124e05dc4948101124a04541538a871255254609e813712a21ca639387290001253e56981ab14e5245e09d813d026e245c4a78951855600ac08b494f827a04dc09d891714fe253c56c895302ee25441688e2b83b606e2543c147150e09ac5564af3854209f2541cab7150607f45794e239ee616626f6c3f11d852b9e153821295530aac14181df15512b7e0748ad985423cc253fca7f15be023456c4aa983c2004a53fcad91c4629fc6f68ad9019602ac20b8ae703fe2aa253fcded15b20c3409d808514fe032c3b380009bdb2b646f68e23810a29fa6f6c30d027604e40658ded01461d540004ded8196091c09d813720f6407c70487589bd3032c0524d6b854e0462570c4cf15c135a6161812892cb091c4b24d5d822e02926adcd691ac6357422c8d5a9ad337b422f845d1bd1308671e8e2306f230826b3ce5b1ad6117c71f4a2b945639246b4845f1c7528ae515845d08b2359a515ca2b1add38961b184729a37391c7128e2b0816346a723ce47202e3472723c40d0812391a791c251016d3ba61448ee89e170fc429f4ee984761a22772c09d02293b0e0f4807c9ce30b440ee82829ccf034405b4e418a0e140c15685dc9c5f0f941964e158ace0aa41094ac395860c7a709c8c9219e384627788c49c1b042c01a4e0b87da140a704c2d3045d379e2b485670b120a9c12380a3042525062be8285128210da561cf4f064110be2178ac3050936be42d885f064a218a674c18f103510be7098e09099a132c7068e1521ba10bc0468e10999b39c40d88e0a98cf06ac0d78e4496ef212c40984ef10a127b620389ec961f06ac0d88e668fbb0afc3ee4af989363e6a342c13d0d09024630380908d93181c36447d98c021f6236dc6030db5277626689dc936713344d94193879e064a574c10b01e12a8e128821495430a7c13e4a9f8baa16ea4f0c4cf13c12a7622d8f0a953717542854a998baa141254bcf7901912a5622d8e8095273b9426a8e2e951b11747744a8b8baa140a544c3ef06ad29ee124822e94c30b6c2ff4a598032005452ac1e502dd28e62ea856e946f10742b746cb88961b2a517c26f1d2d1c0e1b881870e05248635d842c85030bcc17d8281124128ae22d8e40945307844b74a279eca1652268ca2709aa13446b64a279b5613646b54a2584da2dda511cf2f144304ac50fc61b0e3d287620e856c942b09b46b74a11859e17fa507c56f0ace27f612985a293f309ac1378dca93ef08046f349f5886a06fa4f9c2d90a3a17f24f8c3331f7d15ae2cb83478ad60d1a4f7c38f050927b62068d2893d70ee414249e985e2066a4f3c46b06cd279623785c093c733842948cdc93c33a2c26a8e1293bf06e429149dd8992133c71b49db84de39da4ebc46f0b85274e24984568c7f18fc07349d18d72103a312c6250051273e2f885c2939b057c85349cb840a3b0a4e4c0131f5600624dbc409136d1a1e343870e938f07f45fc49c58c1a270e0b586650ddd26e60ff81fd1a5926de2038d2c936b11ac1b449b389b6134c72649b180d2004a4d6c4cd1c35269e1468644934b0cdc5b649979ba2058c6d74995802a401c009499382be059c5c0498583b60a0a4c1c115006526061b78b3c92ff09444bec247017925ee0f181e9006d25de238836892e300cc7e4803892df0a940cd496d842a0a9c053496b828205140194969853a0852369c08d19dd13de0a684f70da61972497c26b125d259e076895e92cb0b241414963870a0a124b0c34d0029257e150811492b7435414249598be216ea4abcc7918fa0e7c63b4955806a0aac01b494d88420ff24a5c39f19d525160a189449293332c0ff8cfe928b0504052494383b601fa49ec93d18da07f4666494187be0cb201dc29f007524fe16c85fc832f) (ReplayFast.packedGroup 6 0x3a1a53acd7508b235da539c9730ce129be75083711d6129ae5348c4504d63012534c27104da2ffa532ca65031230b41b78c3094cb302c1b78c0e94bf27ec5fd4a4b987a09ac61a499f911623342d5899f1496063c0c58dca933f29244cf8e0294bb13cc3394a5189760c844458a51145a296e4d18c5c94af035c17586490209294644d84f31115292e60e8189187129266308c3d04da30d2523c9fb1abd28f601f878a8d4b1a946bb4a2d913622642a7888e94531e84188879893f727ec0c781871af527ee601818917f927be008816c93d700440b849d19042008c45f49cf917e025c3b849c1803a007c40e49bf901a1d4448488b7002e00242738bc2937b078c27e896e935f12ec4d7819c9377122c1fb843913a21b3a4d7c50303c606624d5c48d07960eba4d4c035145200e24d1c9a1030e39ec1b88e6e934337741b88dea933f061c74b499d989e023461e499b859a40824cac1710fce1d7c4148821097a12ec40a856d0156154c04c891d1a32059c6a6498597062f241128ba292d701a45218aa502c629024b2c24309ca165a4b1c1d500c9105620a84c492b743740bc41438172050c05f4959825a02e24a9c0f3054209fa4a8c0cb0171251678381ff1bd525061578114923b24745b18b7304022d1a48ec91d174e08145a6491d83fe07f45ab491b978e2db40ff8ba28a8f151c4e748a1863a1d861ef81788e5311cc20046a59b4209b46c346a181163ada34bc1ab009119a60b782fe8c3f187c331c76d0dba226230fc61f0ec205dc36e88288c3f1d8c36e884e8b8f21d443b80008ac70d34717896089c30f841f690c88997227c45084c0804f009c4a044c5804e2b0a25bc0270e5112d60138e7088cf009c4ad4465804e25921dfc02715510d7e01389ee86bb009c4f5434b804e1192180c02712c5065e013819685ff009c86042fb804e421a17ac02705e90bce0138f5a850b009c7a74283804e2b5a140c0271ecd05ee01384b682f3009c1424155804e0a0a0a8c1e3212d051630082c10d19020601780808287092c068414189862a6a06ac1ab1025009606a8024827f151c2c441218a8a0ff202cc18702ba05540bc4027804e0162054c0f304f9009e09f8143004e0bcc05c402786ba0a04180812101522bac577815115b6048455782ff028a050417d803314b6061c013836b06e62bd42628f7d0a16175410a8945083d009e2268121028a04fc1af86a50d52187c309802702f6068c029844d06be1aa4309817b0d4a187c0a2813f028629bc7d990651492010c4d4834b1ea226aa140c46708d60a02054c12101520d72179c121145a10cc1798aec815302a45778a5b15b6113409f814101e209743818aae86bb048454783bf06b902a60a2814112d602a401a43bf824228b4576813f028602e421982f389ae2bda090c143027e048405c82f3145a0efc2658b0085e7048402c813f0282050c05c843307f2029c25a405985f60164179827d027e050407944b5810a12d21c3c3871f4512d626b8a8482430484191808d09690e4e27286dc8243023457f812107250a06140813f02820bec179827f01e112d656584db15fd0efe516843316090e4e58684cb16150556334866302a90c0617d82f304fe11b402c415182a20c0417d90cb033105460a8830105f606640cd839115d60bfc0a082fb028602340428afb15022514053841704290d760458af08627151c4ac415181520c0417d8198815302a41b582fb0602066c1c4891a815312d41878359072613f40c0836b05e6158c05482650a460e740a88aa71556171c532415183020bfc17d830105e624740a88ac5148e1a841a18ae282a32b441ae86a50cb21a5c0a4831309c2054456740a9828a04fc02a836b0ac606041ce83bf0152068c5688aab123a25422b1c145027e0c0417981bb00a6060417f83010ac624740b689528ac72aac55d856314c9254e25a835907860c0417981bb05fe0bec4a98ae5148e2b1453583a5036205744fd495392a6158c5288ad51fc63c947e9495394ea28f453481ad1fb23f8a4a8c2ff05f60c041798a47158a2b74350491d83022472495c1ad073e2b4248dc1811566246c48ec1450286265248dca4b15662b243508343160d246664e8ca5073e326a48bc27104da35623e2c2ef05da084a3dec2d301791d6e24c860103aa143c79f47578b1217ea391c5b50b7d082e11981ed0415199620e8ffb083d05fe223800909d205fc03244b187be0e52255c4ab1b222a3476f44ab89563bc422f8d928957116c22c8d96875f0d6c23c86cd0d86118a171c325075d04d625882e905c6129c287852f022341042f64069822201a409b81390f061e140004111815e04e409d80690eaa1d5c00040698cca12ac1698a7f027604d40348247054e0a0c56f811103c2246a088c66509560a9c09d813d14fe2b7c1698135048e0a0c48c8aa90f7901a6332806909561f1408887c50cca04ec09e82a10e461d6c33284ab14fe04ec02587648f8b1d6c3328a7f02761f1417c82a101fe1d923e2c4ab122e1d6c332806905a629fc09d81350f8a0a0c48dc76d0ec2076c48cc1d90025245e332806909560bf417b8249139204460968d5d02211f1607490348ecb1db43b0c7610eca00023dec91b123205dc48e475b8cca01a425582d3026a0aac55482fd0331199605784aa82d705ac33286fe80e7)) (q (ReplayFast.packedGroup 6 0x1fb440687f5100e1f9c3c384ed13463a72049cba10fde1fb45ac809316992d6672d822516b22dd272dcb5f03fa2d225d0c41d1bba2e8475c8b8b16fa2d7c5a48b81086e07f4213886297433f940bc4b9f940e357c2cd84bb04ae094c1268b9f063e10647248ba110e21fcc5448e5b130a3ae40af8b6297432e840058ebd800e1caa5d0ce5b1d722d340438ba09d733a5c75c8b5903fa1fbc0af8b529d732d1c758c08716d53a5e42b87ed130a08940af8b749cb72de40428b48973f0cb45038d5f0b36095c129824d1cb61a1c74b8e7b0fde1cac00389a5130a2e740fe8b5916912e765ce8337173d2d660fe822516b13a5e42b87ed15123a1c4d28ea11d2e2e0a750c15f16f60cdc5be4e7b95123a1c4d281fd16a6391e0af8b48934b2d9c4d28b648d0f357c12b8253049a21c43f9885b15121a1c44481ed1bbb391c5b1468784a6216c12b87f31abe0bdc17e82ef04fa09fc343855b0baa229c0cd8ddc8d0f169c069885b0a9a12f425d856f116e107414a83f508d222bc23d868708c1396e2cd8253049a096470a4e239cb6081a5cdc26f04d62e6a70ac0ab082e38526b1c7f70fe60c943ff4a89800a002c39d4a079abe166c129824d04b2281c055841708322a2470a4a079abe166c12b824d04b2388c6ac8e49140e1dbc3b4875d1ac6156c73d81789d0f39c47398e469cf71dfc25d83f107d61dec3b8850309da139c78b8eb9044a392a6b1cd590ede1dd40bc83f107d61dec3b884e70622389c5d7815d1bb5281e7118d590a9a12f412b8253049a096411882f705fa0bbc503818103360664015903f003600bc743827f1cf6156c1ff847301a6269c6e58e9f018a18e47968f411d421e4c6b1828904153a8614981029d3f111422488a6934f1fb442d878f10c2002c4d34e7b897639ea74ec0950db53a1e25d85d51cf7140c512c3f102f1281e7118d5f1ab23924196859b097a095c129824d04b20bdc1778a25140e09f42348fff0ab616ec0bc85ff07e202dc0968f590a45281e17782f7049a094c12b859b1abe388c6ac832d1c92289425e8a0708d23ffc2ad85c0944b09fc73d88570fda216442d800b144a391c743815f1d2f08945e44e87885e09b45c64e7b9cda1fbc3f987f103da39cc5ce8b9f066e2e8a739ce9f067e0d0c74e4e7196c6373419f8dd09cdb39b440c886f1112051c0058b631cdf2dd41128b5e9cdb39b4717800b03da206c0a389969cdb28940a388171cb707b4723cb7902be2e8a512cb61144a2d8a503cd5f1ab2095c129824d05ee045450387950f1e1e1c3c887930f12002c0f6814716c5281e09d8d5f1c46356412b8253049a09641188a071c8e025404b88570fda217c42c885b102a21840e582b508920f342ad886b0c0612243494e479c922bc472387ed10b2216c0058b45169609ac5a64e4989764002723ce471c7a3d6402580b69c8f391c0a388171032206c0a781ed00162de2723c7ef0fce1fc40f681771a4938f63f48147102538ee1f581789c5f1fbc00588709c47166c12682591ab2385619684370179380e40f83251045377640d8099028e2bc26ecc7950f4a0c943ce4dcb813202543d04da1851a035c82a4d938d5e1c326c8c01b033204643af80230ea935de3ae814f0ec5269e3b389a710b1358e40b802b0f21357e12c825705fd35661f78178940f0a3414b8293140d31861248c609563079c5584a1f824e287c2f54d578c0e074c3444d51892e127447d4d4d8aa608fc2ca4d35813a084a699c0bf01720b24816495384360b2c4a94d27923e147a68cc42f099e3a3a3e2c0f50f8a06ea686c24b18c30b541174c2d86e2132a60ec1d90371302e2d9850297ff12ec0bc82850a66140c2d9851e97f70cb45e3c3b702f12e9e05c902f017d2c1e0018005160d18b61eb848500c61744383862c96af06ac0d68268961b12fc01a809f02160fea585c171001a09540b7817903be0f7c01b4b0782e21fb2582c09b01321d52580c38506ca2bfe1f2803495932b2440a4afb921e23ac2a9886a95ef12f425d821904a2385257ac89301b224b2578cd071a1a2d1c689834302c61fca577c35515da2bc45b28b67066e2bba578caed02c636c41a18aef916a13944584aed900e202c27187f295d700543be876f0eba13a45b680090e412b9e25e84bb15ce3ec42b44ae78ea2243c45b880d001213a45b64ae5802a12f425d896f0336029417b82ad02da1d4445b856910d62034004891c95c7236419288b495bf1ef40994add913a14544194adb886616fa56cc2011ba5291e5238bfa95af34540c58be8922f245c5694ad5a1ce37646f9840d1a212b4e6eb89f91ac52b0e0ce829f158525ce4b98104959f145c2fe4acb89d6063c1b990ce958b117c5624ac99042026c3c44ac584e2224a561c03503c2066a4f6c9ed1cda102c6934abf804630d24dbc9b71ce52af625d83210072311c62e840d17e92aee0ef8ab9853e0662559c00d02d92ac612a816e955f13f40ce4a8f951e07f41028ebc951f2a3c6a64aad888e1b1e11f86c70aa2388a555c2f905ee05ba554c2ad09f62a9e0f1819a954b0f5429849cb954a07f44e54aa59a6a07fc6a84a9b8976142c01c8c3c952b0f2c1ad83ac951f07fc6994a8d83ae06ea543c1ff10b12a1640686730f0d2a060d5815d0fd129fe40684ef100d291e00d8a4713f6062c6ab4a7d952a) (q (ReplayFast.packedGroup 6 0x156c7c580990ff508363fa88070e5612ec01b87e70a0e00842788b2482cb05942f180931abe166c25e84bb04ae094c126825904620bdc17e82ef041a05e41e483e507c20f8c1ef8357151202f405b84a1173e02ac052855b082e140c21b819b06ba00dc09990e301d216ec73644a19512377439b887110fe074422484e716da051c0fe8817207a3e2a1d4c1fd16d9083642b876702f20f941f083e31512216c1d4886682cb024c6af859b04ae094c126825904620bbc0b2817907ca0f841f18357041a2a2442d88670752215a106c2ef04620964126825304ae166c6af809302ca0f941f083e306ae2a241068bfb0bfe22ec48688870753139c4c2420d9abe0bbc1188259049a094c12b859b012605941f283e106ae2a246ee84bb07be0c741d181f7041a22ec4438ea113090e8e5ba8b5f134a0894438435781260f7c1f283c904b2155c3b8420d8b360bbc2ff850d012640ec25d83e107be0c741f183e51abe1534126823115120d5c106808f173e39ec43843578976024c1f083df063a0f942cd84a1087e112474f88ab0d0e105c21b420d9512032431c863d1e8215c4106835710e2183443f435795122614750815f0e7620d452282bd0a79059625d87ef0eba1fb4408813b050240ec2ff83e507c20edc1f183df0fd21cac3f98807063a0af40e38449000e26943038985173a07f40fb86408127357c2cd854d097a12ec12b8253049a096411882ef06ae127c250817902ca024c3f687f70932124c24688110ffe200c2fd83a90b66169c3f8856f101a0a241fc85cf086e1c2c7f2863b083a023c062409386ae05e425384a5093e166c2a684bd0976094c126823105de024c42b885f0932124c246886d10c621942fd83a90b66169c42c856f10d60ad414783f90b9e10dc388832d1f860fbc0e8873481270bbc1188259049a094c12b854d0b36357c1ab816502f20bdc50383a30932024a1d1cddd10ea07b45cf888d014a09f407680e911a612443e740939abe093412b859b06ae05e4177823104b2094c2a68165140e377425184a105ee0bf42468d0707de0f9c4cb809306ca07440478f8b0192006c31e81990c2e019401e83a300863d6471e8b689a0f0d5c2468493049a095c2cd817905de08c412c82530a9a357c0b28a07065a341c70a8b9e9a0f12f425d887d110e21ec2fd84370b6630861fc856e940f002c00283910c6e1264246899707de38bc45d88af03da0ea444449978e6e1d4c3a481ed07521ce231bc8a307de1d021cbc163044a37f21c8c99702ba059c70d4165894e129424f87690ece1d743b98499091a1e043bc85fb075216cc2d3876d0efe07b415a82891bba173c4cb871102ca3f0a1abcd5f0b36095c129824d04b20bdc17e8a07072e1da43b3875d0e421dcc1e885570ee218dc3af819b033200c41c8838f014a0d5c5cf8ba180121dba31bc259072e281c3b9872107a2155c3b882570eba094c3b3824d0ed2357c2cd84bd0976051c31b856f1e6e0cb43b780091cde39c231bc25704b20e5c3ae82530ece281c3b9872107a2155c3b8824d0ed2357c2cd855b015618dc5cfcb591bb918de00482850edd174e68381631a25155e12c872104ae1d741298767049a1da46af854d04620bdc17e82ef06d6155c2ad80ab0eea36442e9875f006e051c08c8b0517d1174e0cd8aa909d617543bd827f0eda07b415a82891bba1b240b389968aaf1c840e8813d04620bdc17e877f0c060a5424285410ebe066c0cc84eb0036174c38687110c2e3f0c03182bd007a3d643b1454186d612ec0c08147004213cc01b850b18290e5e5038d5f0b36153412b8253049a096417b82fd173e0e5c3f787ed0fee1cac1e8854103321f9c14882850fea008431b855b101a155c2798c25187a089462f46378fda02ac3fd8119088a026423f878714a63cca2a0c257072e1fdc503872b07a22e7c2a082850fe9150600d82570e56094c3f6824d0fde04ec6af854d04620bdc17e82ef06d600dc0cd85570ab6175455487fb04fe201c222847f0fe2181c0ea85408aaf13ac1b584bb0a062e8440643978aae2e7c5038d5f0a9a12ec129824d04620bdc17e82ef000a1cdc39a8741072e006c142873f006e0f2c0cd84eb0c6e156c3a8850317430a5424283ed0ba60d5c386830f0d5e0dfa31bc735027612f425d856f0e8a1754554844508fe09fc3a587390c0e074c2a0c2b51fd50e5e39a84bd097606643978147132e07b439c827d04fe26d42a0873f07ce3d5451c83968a831cbc1b581410a821d2c2788df702c636da2abcb9f140e357c2cd84bd0976095c129824d04b208c417b82fd05de024c04780ab014a10642ad835707ce0fb41b28503016e066c06180370c6e357487186c101a603a42e085fb0aae377460f899f174221d442f81ed1119267e40e899f11912e861ad8ba0983f21f443281ed11252e866108bb90b93057c5b445578fee20343fa88030fe20d6c2ab40939abe166c12b8253049a08c417b82fd0126156c2e487ef0fda1fec5ac8099169917266ee85c916b2396c43c809916a6057c5a345c99bba1cd442f8e9710c20f440e88b49088a025c063878f0c7a046430b85c88127153425e84bb0ade024c209817907ce0fb41b28503033600dc08c8ba11bba3a7474b885d16fe307c5c24e9d96b221cc39b88850f2221fc4e0809509da1b6a5d0c4bb0a06) (ReplayFast.packedGroup 6 0x1fc7c0c3eb0a0d39e622e845f1cf13dfe0eb819b207e0662336c11b0cd93df614481ed0dc21a0413a4f799a36057456a4f7583960a441754f338906007414b8f329ee703640824f6f839a12242ac4f35801e3cd2232c29d08c90f2e30183cb1f113d9e2d98f4a8cf715547ca809b0cf52ece7c68bb29ecb0bb417c81b8928703e407982a10231013e027894282eb07640dc82ef02e93d7e123822f05da08527aec1e500f53d6e25e8093045616227aacf55066e40527aacfd11b2925b64b680aa89ef0de40c784f69ea3136c5c14f4f899a371271ace35099e3bca7a3c4db1c952f0617c82fd04292dae5b581ff17813d0e20b8ffe9e7f40dc0534f3980de015279bd0dd05013cd60ed90a8948f12545234f2783ce09240aa45599f2e00742ac4f258be2148278cc0d7020908a611a814f04510b8e1e682e29de3154c72b416b89ca05ac4b249c39f4e002427389c29dbf12740228515144507be12a816c8327064c02282c303dd1c061e78700820f122414d81069d870afc24d812a9ac3001c11b8449018d301616c85fa97fb07f41008d6094d32ff45348c049d77140c86c85069d730b2417d4e9f8c0e180c4854e9da17e3e3c4b14e7b84ae055273ac545082e0ff2738c6010a220f547b04e6f8272122482486089cdb079c84b4e5b88820c447a1434789c60d1c1334e57847e1662717c1d509c63caa70dc3f90cc938562ad85a49a9b156c2d04a478aea17aa519c55b0b3d27ee4fd8a46931f00fc0e38064931728cc4c7898908ee262a4c7c47908fe263a519c483090e11f45194d3d88863532671c13707a201046684cdb87ee122c22b4cd1893618c2634c0d7092e1c5225cc1f30b1e100c2a984b90622026c69e46f18de21a7c1a2412198d23344204840d19b60484671408187d6020201dc2a10075379612c859e9b830f5429642e389260b8a6c8c13b08961b52689c325085930be2be859e92c70f744b14c0d981a344c73a818f185d30366f28c0d03163702689c189030e3122284c3db047a0c0a18dc36b09e60c44284831b188d1a5604f80d089430f7c34a4387836206b4660424d9f960a0c1c34165873e06b41b041458af6210a049c1450506094c126809310ae09643b4814502ca095c11882f705fa00640bc83c907ca0f8c2504093828a059404984bb04ae094c126825902f20f241f283e107c60f7c2ce8997063a2e84689873510ce3644273885a9b2307445c186351abf053c4174d13923a02ac20d84330179341e3b3877b0ede139c48d4ba195122e843904c2d985a057c78c81ff1d7530b672b81ff1c392f360e981cb104d2ef641d88d50a22237a5cfccc503da2b725b9c36911a6307c6624b6990ea053c41d4b079aee1da20a2c14502f1291614482951135290628c81ba83df3dfc095414582ca094c12c814503de1d9c583800b0e6a0fbc42d414584b2095c4cb8165012612ec129814510be2904196885b148a0fc41f5886706ca0c7442e84e7175e2ed45dc83111b5e0d6c430904f10c9291612c825304ae265c0a287671482216c224824d10ae0f240b282310e6a281c0e88f59007a3dba520c25904a6095c4cb8145049a215c0b2809305fa0bbc1f783ed140e06ec28f859d0afa02f2503c73510be20bc02b814f00862cba31ac2fd05de3d640dd803d0a1a18d24cbc01307de00620f7c259049a095c0b281fb03de0e424a4c00b151220d41f8851311611a1e3b9800b114519063b180050e61166e72681671b710d5e021891883f71da4717800507de1cda0b0cd77029e002c002883507de1cc20a2c24d04b202f40fd81650126093412c814502c107ee04981fa844f21fc823873683f715f42ce4161910e0bdc1778ddd06ae07b40a7889d10aa09f47ac812d016d0516049891d011e059425e84bb049a096411882f705fa0bbc48d8ddd06ae057c0b08a4116e62d840fd8145044e147c29983f107d20fb4857819b06ca0c7401b8b69134a2d946168b14828b14340dd81ad0ec620c40a2863b01850d5e5c481ff16bd059604981650b39089e5b88357174905960b2825304ae1fb412c875d012608c417b82fd044e05e41f283e107c60f7c1e480130e561fcc403820d123a11240ea8199011e006c7c5422784ae0964113859b1ab200622cdc22702ca094c12b87ed0126093412c80bd0afa05e4408891b0fee12ec1f883eb07de201c28f831d065a1fcc28789a5173a0d5e0ff8bcc844f095c3fb816504a61fb404984bb049a096417e82ef0026247448d80ab017a15f42cd817907d20fb41b287f5063a0cb43f9841b134a2e741fc81ff10060d6c5de416584ae09643ae813b04a61fb412687ef012608c417b82fd05de05e42ab87f702ca15cc1ab83ef07ce0fb439587f5100e0754303859b0afa1ffc21f86390fe207b415a8289044d18e613e827f0b72034c2d389ab1005166e403872b0fee204428f850f03761fa402b80431292324a1abc75d0aae1fdc09d87ef09760cb43f98449000e1cac1f883eb100e1fd418e86071ce607b43f8827d04fe034c2d389ab100603bc05b41658b3a024e12b8259012605943ae835702f2155e1f283e1094f1cac252c0070fe50d5e12b825902ca1d74049817907920f941ab83e108921fca1abc16504ae1cac12987ed04b21d740498d5f097608c417b82fd07c60f7c40381d5041a066c0cc85030036))))) (q (q (q (ReplayFast.packedGroup 6 0x19cc47588db10a21d4448484390906124c37c43078f5237643ca878b0f3a144c2738ef4804f34a40eb8f2503c2077c0ca82f10a86130c2ea85670ae6140c17a8a39054a094c275854d060e0c2408d84c10426023c13e839501a63ffc1ef83e70846160401380b71a6a1b6a211c11b00a623cc42188ab11a21d1c3ff851309ce103e01f8cf286130c1c26185d50a0634a40ca82f105ea28e41528543098617542b3825309d615342608213011e09f41ca80d31ffe0f9c1848673081e15f43ea80e90f49103e06985d509d6153454f8d4701da0c2a184c5d511f21f840138d46860f34a40f081df03ae150c26185d50ace140c17a8a39054a094c275854d0b4e108c1838213011e1cf42dc857f09823cdc0bc872d07be19b418488eb11b621443a88903121210e424984770df10c2606986730f0a10e424083090e161c3435c8571081e0fdc47e88af1f4e200a3c2c7d101d21e823a6c87d10f21d0e23b89ba8e7b28e469482a50a86130c2ea856704a6084c0478fff01a6075c17a85730a0613ac2a68a9f1a8e03b43b084c106161b6e186867311b6244c6a48850861b1ebc3c58d490f390c2e3f086730f050c2624085ca860f34a41788aa085eb150c26185d506160c24183830d05ea1cb436d89e48e5b0d441f38e0a8db734a417a86db059a2a8236dc5430baa28e426185671a521b6c3964733893a28842f4472d84a6436a36dc5d5147234a417a82a509d615342d3827d1e620bc4167819900360d7c0478733026e02dc04e87970db623b448a88cb0c0212746df46db8db61e8c396879a8e671f4c3f187cd0f921cb622083111a7d1b3630183d3090a1b3438385ca8d0b04f421d8a3485eb150c26185d50ace28e41298d29054a41f428182f50e5a0c1c185868505e20b3c16d8199006203c2396c307061617542a185bd04f61a160cb839485eb175426185430ace28e41298d29054a41f428180d3061a0c2c275854d07be0fac1c783e70d0a16f454f8d470a3e09ec0768f3d05ea436c00b808f0b46203c33985730f621e143c68d490f3d1a1628183e707d60f7c1e48e9f061a0a9412984eb004e41d40bd82f502aa005c29181c10b4615fc407872d21b6023c3428877107a1fe43a188d70d4f08d40a789c28d0b169c34285b90e9a1a9c422884110921cf4399474d91ce1d3447a88ff0e7b120409e89ba8d4f144c296903d0dca201438386a68e5b22b445488a5106e1cf4459849308722132342c685100220243fe87eb0e5a10ec249884d89021be628980908d0b0c1c1848ddb207a290c37c884510821ccc426843b0926120427386848df3144c44b888111ce23d414782b7046a12047e186f8901f22e448588dd10a6203c289903ca0eb094c83a507d8baa150c0f182f302aa41de2de90758be6168a7b6c0090ab1351e2ea85430b7a2a7c077846e9a87376c7508b829a7f12042088f6d0b9534a60a084c30baa34764ff850482cb34746948d471a7e05946a14c3b80162dee5b28baf02be2dea073c0e708961862600cbd7031632425f4cc01011230ea100c9c7040207fc5f4506f8afe426a2a4c549080137ce141831c938b139c4e24cb583b20b440dd458b821600ca09fc435027e17f42c544c7811a32d20a8c5d5098e0c740a081510a05347e0ae81671a3d373e6f982011b9d41b60b38a8ea0d71c6435e842c946b0f6c36643ab864a0f341d5499187b6263204dc555013619ca4c6c495205126264c889890902120c4c64989932226242448a34932311fc24284871321251e1e983d7128d419613c85bca0bf012c81950579456414e26d84aa8f2f1e5c36d88b8a09f04f436a50418ab6106a27dc4fb09f20abc7e285dd006e25ec2f88f0aa07b0c1c184902f9a62376a814c6011ec1405e154855ca02b229c7fc8820a00f04dc6df500190da217c3df8d49105d3fee71e81470f6e20b46a4881e9ff3051c6ed4feb9512391a76fc095012e2182742c1e702dd396e3db90b90e5d393e04985a28daf0f3430084990dad376e5b289a506860ce46f14db1838a00148144b6596ca376c0b18db09c8f2d4c7238b469beb2b7c05c4dc3962a2c8c0af8b169b7f0f4c23f8e5a9b7718046fa495d888211244ae459d8ab6167212cc2590b45095e12b816e84070f4c220847f1cb6080c34946d788fe110436886af0dad35261628ede9a6f05740af8b94971336ec5c481671c9d34c64f6859b170d27b60ae815f1789101e6e18dc9080e36fa4dbc9ed136e3a12697cd311a6e101c6974d119a2235240ff8d30980f051c48e8c1302c6301a620c14715a9271e60c89c71881303e6188a05989a06246074a038c020aec8358ee89403280423c847f14092806501847714013f860a382069fb3180424a857b1ec13f462db85de8abb094c2ae82149f9f0b1c2f54a7394e6041a7e5c28306c93e6e1c6817897332e643b08f9b09a62e5a7cdd0c913ff0fa40bc454b8a9641ec2188f9a8a97152c1fe45918b22057c2ce817113fd3f2626d842e9f7f0e040bc4b9197220c3c5b0842f172a05c41aa815f1f770cdc3f94a398a86130c51c4a9f8a862a7a7d9c10b014915660e685589f6330841f28364984300d483e80368a8b15142db8c209f3b03d42324f9b97322e427cac3e107de01525ccc4d717312b861da836495832b84560404f87ca013a7c8d0c90a4a077407f4f899e8a) (ReplayFast.packedGroup 6 0xe41e985a48b971fa441788130e62150442843d3897a16f42c682c90b7611a413e82f91e96024c05c817920f615cc2098e7502de3eb41e981bb0a86005c02982830cda172c3dd8731008220ea2e5c5cb007e010c3e7466d99f22f941bc8cd68b971c9c3a98d490c6d150e02e83e507de18dc3e388bb1a9220d21e9c4e1215619b21bbc5a71e9612f42de858d0592024c2dd855d060a0c2c25d850b06ee20242a6854307a609f417c866d1ea60f8c1f880551f210f4e25d80d301da05e427090dd063a0f4c33245438a9a0b2405c84bd09760c842b7829d1f3a34d413e895101a62b341e943779e96024c1bb85a509760c8418e8f4b017210647d6834f02f10dde2d38f4b097a16f42c682c9012616ec2ae8305061612ec407854d06ee09f406980ed02f243741e98f9d146d0f4e047895106aa206c45b8a5d0f290dde25d850b097a0a74150856f007210744a88acd06aa206c45b8795004613cc62d430b81261f2c40e88c91aa20a642e5854d20f225a41bb43059e9612f42c680930b7a0b242dd85730b4e0c14407854d061619bc1e987cb1aa2172a1e9c54d09761574285883704fa034c07680390a72150c1e9883d8f6e1f843458782906f1534199832f09760c7428584bd05f20a74150816f0ade00e429c86650a860f4c4a8902f0f6519be407830b097a153418284bb1e96024c2de85bb0b1a0b242ae850b0ae6169c234907b1cea05e413e855f12ce0f2417c8287007214ec0b783770a8614e41e987b70fc21ecc3c187bf0fb6008c0a384e70cdd203e7a5880981261692402c2f31fde0d942374305860a3d2c049830b0b49200640888ef105a310443646cd888210ec470466d9e4a43240dc8611877605e2185cf4b012612f42de85bb0b1a0b242ae80b90ae60c2a2aecaa1053e03b44d7819715850c2e2a68333065e12ec18e84bd0b7616f42d38141061635442e5855d087623e441184f31da20cec76a45cb919a2324163811f0e2e1c7438386550ce2049c3cc80d315e515761e9847f090a14e4475809f12cd0c2e25d8333063a1edc3f087d50fca1f2c279843b092a2bf436643059e9612f42c680930b7a0b242d2854d06660cbc2b985a7061605540b7830508ca0a1c14f814100720ddc29c854307a61edc3c187e1181a008c279833718a50f4e1e981371aa21f64416891309e61b322a1c333065e0cd421d8c0d104514e624284870f590dde3e588cd0fea217440e81371aa20b1c11d81cb1b750c2e7a584bd0b1a024c2de82c9017216942a684bb06660c742dd85a705f209f406989e701da05e41e485350a063c9456181db03b200dc00b8fad011e0c2c39f87f500121ff2185c333002e0ddc20289bf061619cc6a887250f4a1214301866d0b9510161bc8a651b860f5e004872e86ef20343f384f315090db62b9836d0be20f5c3088093017e0cbc25d8321004e169c2eb855d100214e479281d9002e10142db854309860ddc45f87cb0e7e2334461844107b611dc3ec45438fea1fec3c28a010ffe20441e98804880b14e479281d9038217c42b984bb0642169c2a1840509860f4c3fd87850ffe204423f880588822632400c5f102aa0b448118f248a8717c42b985a7038214e4792837703b2101229cc53502f110163e588c1119a222c3fa885d026e125c501436d8ae602fc19784bb0642150c1fe80270a9a169c400836d0afe15b42b382471ece175c2da8213017225440478d3502f2262c1e48405114e1cec45588b5115e04f430289ba880b03e47aa8a2907572bd406f80d70fad0db619783d7100a101447087d1117e251c477843b092e3f3c1bb87d90e3614e41f1836d0d6a0eac46744058622110420287cb11821cfc46681371321201678683371ddd0dde1e9831111c21d143e888e511de10ec09e84971f9e263438d83770ae2067a400c9b31da50f5e44f88a70e761f1c45588bb08fe04f41eb8497087240a23fec8c9103a3dbc3cc47f98e96138c3a747e38c0e181448347d389760c842618a29090e0f4c18888211eda1d12261cddb0986059c0ae8e26898713045d742538fe61fd43fd87b30e561ffc40587870fce0f4c24b86051e65009e013825305eb0f8c0bc4253804e28e469481e30a86130c2ea856704a60a940aa87d308ca0b3417a82cf0f9a149478546d783321e143fa87f70ff61fcc408801b0dad1f4e2ea854320ed1f3616c82cb0b790bd62a184c30baa159c51c82531a520a9401384fd05ea26bc01a8d35016d130675089a485eb130c2a182f509811f2624d81928f630b3407781328a63074c29847a38a26010c74e879f994a0574649479b8a26010c6354797829e144c652478d879e14c23c2c137027a249239ec2c9045d1cb65df808b16b91be616d805a8db70b0c67146b9964603f45ae46a7965e2cec0af8b2c8cdb1c1c34240278a86130c2ea85671472094c01385a284f703b437b40278baa130c2818a391a520a942a1856704a6108c01381550be616f454f827b20f611ba2e9c1d50d4d108e1c18178804f130c2ea8503004e0e561c5817886572cbc5c383a716f90c267238d1f0ba5009e69481d71e4a07840ef8543098617542b3850305ea28e4152825309d6153401385c10b7a1d842be857f07f60a1426082130656034c0478057061223cc42188ab11a21d1c3ff851309ce010c679430984a602f469a8a85060e)) (q (ReplayFast.packedGroup 6 0xc142b985a70b6e1d840bc83e306da11bc069830b0a8223ec44e890d08fe10e415c86070c390db61d983b5037907de7a5830503ee175c2d080b883ef354409a83051e96024c25e858d0ae6169c1e281f70d9a16dc164827d02aa034c07980b903820db4185890510aa20441618f2703ca049c48680530ea6193c32983c7007e0f74361861706b2018c231801b08ee439447746cd83ee3d2c1828135078a15cc25e84bb0b860a0c19781790ec20f8c1f2831d00a60f1c845846b20821e7c09a84bd02f20f8c1e487611e960a0c049858d0ae6169c05c822d02aa077c58581170d9a23ec44e890d105a233447787af0872181c63446cd86161b3444780d70f411b3642087d908721b344554841890611fc3cc479f9aa204dc3f888110ffe1fa43f987fb100e1fd415c843b08fe39c20fbc13506da0f140fb84b780a6128e1f28178878b0bd4792436d826a0a0c197436791de156c186c09f083d07de7a58305026a0bd40ab8d51026e405c04985730b4e0f1c0fb8367078a16dc7e583e5002e169470a83530c020b1c7e7836d0e3a1c4c32a830d217214443a5435389760c7446688bb11de0c6618884c283ef354409b81351e960c1480b84bd0b1a15cc2d383630b860b2413e80d301e60c2c4368855121a08ec1618607024e19547ba882d03eb1404018819c826b3d2c1829017012612f42c685730b4e0cc409a85c306d20a8c164827d01a605e425b852500b607d480081371aa20c2c46f8855198a0b0c02281270c9a195418c8811047607dc554882d1ff6299c7ba41f78476237c42a8045058614941e984a303ee324a18cc525059205540e08eb91e4e20b41e9829114ee0c6464941f580b61494164815506d20cc43eb87d50fca1f3c3df848b0f760d4c66282c50a2a1ecc75c8f2703ca1edc3ed8727052204f4021875b03ea324a25bc4b7096a015486481bc86a71f3c3f283c90382149402d87bb058a14542f5871b0c2e15c41a9872700861e7c032454382ba32921a9c1e90a8618343ed4135897a16341168134863307d4344430d905e1fa442281d30396212c5548812826b0c142db8f4b202e024c25e858d0ae6169c18c8135026e35441a988410c020b1c7e7871d0e261954095803d1f2206f41869001055e05540e088451a92223477487f6908b20cc77487e8908315cc44e88df10da1ebc40882b905120abc11d84a3155212d4416885500b63fec02281771909128e46f8137219224346ab864d025600f402281bd10a90d4e09a83051e96024c25e858d0b4e128c44e88df0f5e0abc0aa8f2703be076486483d3105a215402d804506a5128e6a884bd0b1a15cc18582c71f9e034c38e8655025600f4080830d128225440b841359e960c1480b8093097a16342b985a7125a1f543f287830f9e1efc15d8495055e17ac0aa8713026a1ecc79381df03b2079486487b700b60f4c3dd872700860d4e0bb8cba826b070430082bb1dd204f44b581350e4e07a43ed4319897a16347a580b9060a16dc80b85730b4e03ec18c84a3108212541a9884d125a0aec2f5871b0c2e211442480ac909b15cc2d382c71f9e035c38e888d0caa35240958833007a3e440de4849812638521a9c5a70ae6210424a831901720cc47a584bd0b1a0c2c496828d057617ac38b871b1e5a185c422808f12a2041424384830f960d4c3e848458f9e3eb48188003001e1ecc393805507a207447c881bd00ca010c3dd44a3860a3d2c04988fb0fca128c21c8e1511dd128e2db889d01ae0ae42d3828d11f6125c093864f0d0209d432886bd0ae60dde046842a86330c6447d87e5113a237c45d84970572035c192843b024e10b435e865086330ddc42083191112128c3e348418faa2244251c0d706150c6621d8319125a1f3c15d832520d617aa18cc43b06163f3c06b8719111a1af46894305897a16342b985a70b7a16ec16483050ec20c6433d828506ee210425188b711f21f8446d843b064a41ac7e748418f061e941bb8dd90f2a3f3c21d906a8cf703b45794377893e0dda251c319060a1d842b985a709120a1433d83778946125424c8377115519ee7a58093060a1d84142848902720c6430085730b4e0d447e787170e0e19c42a685a486a31f543e7883d0f8d0c6625e85bb1e96163404985bd059202e41828761066215cc47d87e51226237c24b81370c06210413e8aa105f20a1c14e82a1105a21b43d78489107a22ec1f389ef102208ec0a388450cf623bc18c8350908b13ac2779019121920f621d8325079a20f2420c6030ec2237c076828502f21ebc45d83c9091210ec192883d92421a42182c4bd0b1a3d2c04985bd059216ec2b985a70aba0c1417c827d01a603b42a0883d061620b43d7868b122515063e588cd061735441638a1e860b0c1428684bb1e96024c25e85bd0b761634164855d0a1611940dd8541100a0f4c0bc828321ba0f94185483789e213cc484480f9396345456c8e00861712ec18e816f002e19bc2e58511119a0c2c43645cb8b9620e2337c8071162209c7fc88668a8312f42c685bd05920c1428681bb1e96024c25d85bb0aba142c05c81790b4a05bc29d8e751f5a0f4c1f083e5002d0f4e5de8f9f0a2a144c486437791a21f3c46f843b0fb10c2e408882d122615043a9430589763d2c04984bd0b7a16ec2c682c90aba142c2d3830506160ddc234827d0542) (ReplayFast.packedGroup 6 0x13a4787413582f2038405f82d50172092c11785f1026a07c422ac42f02e21ffc12fcd3716c2058c6e241f18faa0b5411785730afe23dc0f8884305860f24302813708aa05540b682870ffe090c0d3868f1f86185c37f868311e6097c13386b71f2a22aa341cf0b212e1d1c4558009131d1156421845502e21ffc34186b789ea06ac0d7859a89eb13d40b1816719051a0e03880528a9306ac0d78e4c89eb323c0ae8ca088ab210c86e87d508aa07943a38053007e2cbc26d8b3688ab210c86e87d509761ffc12f853721060f8c1f488ab11a2016c18e84c1008a2cea12fc7ff11ee23cc2728bc5035a2e0a0f8c3c9037a32d40dd81db03ba00f47ca87ff03821d1c47988ab048605fc223800909b605aa09ac0e1017e0b5405c824b045e17c41cd8843026a1adc0d4c1a903e2115464b41f1835606bc70e41a98a9210ba09ac0e1017e0b5405c824b045e17c41cd884312a215fc47b87d5097a12ec2d3813504be22440d480d301ae1e944a088f903ee379c0f841a9885e0b0c0d4886304260a9c10c828705521e942a6827711f213d433841a98586181409b823f051209dc341867f0caa1a240d4812284bf23dc25e84bb0b6a3e7447c856903e3218c2a889b91b9104d63ea80e1017e0b5405c824b045e17c41cd8843058625442bf88f70b4e097c44885b50b723e7447c88f110c611ec14a8551092207c411f813484bf000c1e488f70c0a1f5409b825d057209ac12f81771046436c431823f0d8605540e080790d1e1d1c30b898e8d87218c47b84bd09760ab415588f90ad203c42a88bfd1a090e6e1cd81ba8d6f01bc0294549961e32b222ac1ad19950e6e03c81bd03b23e5400b41f7897a12ec15382131ef608520d3c1c503a6210c52088f281530a7469a80a8826b180c09b85cf0e0a1c443268fc30252070401e81a7026907c606980d904fa0a843d2413582aa3d9442140e181c207dc22a88fb058e0e6c6a88135097a169c5d380bf0172210c125873d0b7a22441358177024e208c32a8aa90e3a23cc28885ec81c307dc22a88fb058e03841cd8d51026a12f4217822510f602e4125873d0b7a22442a481f110c51526125822f05da1cf44488f5f1a6a084c2b287a5011e23842418da089b321542ba884e896f22742ba889888ab038422a84d9085d11560708135097a2e9c05f80b904961cf411785bd05da0bc425b85d50336096422a85490aea22740bb88548a9322640bb884e896f04d405f80b9049608bc17882b30e7a2e9c1cd80e103ee354409b8de51ebe152425b816d0d8618042ba8899109e202c13586b68d8704dc44e88551222204413586050d6f07148288ee8896f038409a80b91bca02fc7af8549049608bc17684bd0e7a16f42f0895b0736254425b85b7084e17ae2f581fd03fe35022f5c9f71a1d12de4a884b702f116de6888dcf03fa34422a4c86d0aea21a225bc4bd097625340a1834f08c30e2c18e439b81c2135c1cd4455905a15d441444118aea15e444343c5922215ec441439b8736038409a84bd174e02fc05c824b0e7a08bc2de82ed05e2256c72f8dcd078a21542ba884f1bca1754754819b0312204a1e2ce171cbe06b40d58eab19861844292439b826a2e9c0fb839b10860f14022803f11a2128c3a343c591f60b1c6a885a7195a325c0d68a21023d0e6e09a8ba706ef12dc02d4375849e25a2070c0e1017d0c2e1f8851e81c304d41ba8e691c3e07dc2d38ba70172092c39e822f05660c2c070839a861702e4125822f05da0acc39e8d511b1a0c2c09380f1113a193c69a868110da0a2413a4375826a34cc25e837507fa07dc09a85a7010a02240468d4b1b3e0c2c078889d017207c404e886c86eb02fc25e83750b7a07dc09a85a70172092c1178a33056602241bb439b913a20cc0d681ab0e650dde6a8830b024e23ec4888651087a1af41bb4375826a34ca1b3c09f01e50c16051821885770b2c7b2827c83ef07dc3e887e50faa125409a84bd0b4e2e9c05f80b90f76092c162873d0b7a24b451987df0aea10f452387190d7a10ac0468e1f1cd206b40bb8ec90f6e2aa429041f7826a12f415d81f71a66170a15dc135097a34cc2de41f78faa10e43f28601092a169c2db892d057607dc3ef8575148e1c5c38c871d1e5a1adc30a8d3d0f7e02e4154840315ee0944047809d042a1e0c2a685d502720a3424186d5021210441e4801b06ea0c3c1cd87ca83ef04d412c80b8826b12f42d385730b1a0c1409a81f70faa1f9424a860106ce1f4421c83c50b6e24b415d85eb0e3a1d840bc87cb07920f9423f904f0e4d0f1621c87e5092a12f42d385c30fae0a8c164827d08ee0fdc069846108aa1b121b3c1f70fca1f5424a8135060a3d2c25e858d0ae6156c1b385c30a920a8c164827d083e03cc04f80b886cf156c30090170f7e12ec2d385b70ec224b414181790f960c7415d828907c60f9421085eb0fb61c9c04787170e3e075409e8f2d1f863e6411e8783013e1d620fbc135060a3d2c2b984bf0b4e07dc36183c506ce05e41b6884911de0fec069830a86cf15cc25e858d1e960c140fb82d101721b0c1e285a70b861524151827d01a603cc18583668d870f240bc43c5897a16347a5809303ee0b4409b83050ae6169c1e285c3054609f425a80d3061623ec482890d0a8310e423b860719b50f1625e840307fa07dc6a88137026a))) (q (q (ReplayFast.packedGroup 6 0x1b3e09680a88d9b0eec02b83f10a451b1e1dd81b500e2015a362c671091225ca325c1d902da3ce40dc464383b206ea259c4850c0e13b482485d087370e6c3dd80430e4d113e1f3836487370114020873086af024c742435181260c36742819285bf144c17142dd82be324a129c7c10f76053c12983ef07c20f9c39387cf06ca0d5a129c7db085e1f1c27385491941064e1f883ed002d04d62fa81550a6a01e429183e1002d038602983e500b502a6362817921ba0f2409a80e1097a12ec2d380bf01720b54125822f0be215fc0c9840105ba170412980a90c0615a416f87d71202219409b8497087a41cc11f85510dfa261c36a87a709020c3447142df8792122c23d82df073610f421c861b06a23e541f78643037a1d3c32690b9109d0e6e09b847b0916180c25986cf19b6192c30a835120e6218420f808f013e1e3c14d8f7286a311ec4748869083e0a54047809f1ee61eaa16fc7df0f7e10f414a90730aa23ed216ed0d505aa0f2425d85a70b6a03e422782dd07c60f841f283c70fc6186c01e8053196a2a340dd839b006e141c17c85e1022e15341a8848b0c520b7c3e587c70e4e1edc3d9864f804218c60048dc28c5311f423c879885bf04dc36786310c2a0b7c15c859511310d463eb88931186209463487a685bb113c07c90d50792103402d82dd07e20fb4554803706a21f5c46988af0e92230c4128325008200845ef435180b61b341a887df0f961f1c3e787270c0a11e409e883c86a3186c1a8860511322b8c0728a9085bb1b3407c90d507920b741f78629087a24043ef8899109e2364463890701ca0d6c2898d988c531f8c02d80f90c521f5c46988fd0e92211c662851300821b4a314c05b06a21f2c3e787db0e4e1eec1ad861d8a26010c67642dd8fc6016c36680f90c3618a416e83510f961f1c3e787db0f7611e41ad8513161220f21a8c13706a2223445e80e5057211e430e4351826e0d44419883901ca0eba314c05b12021f7c427835111b1113e86a83c907be0f9c1f483eb081a113c30dc43d087622d2227c7e300b61b3407c861b12021f7c22788d88c37016c36680f905ba186c3e387cf0fb61c9c3dd84e3064a010c66e461b889e22343a0883b11aa228c072803f09c631ea227c35110661cc4072804112ad0d4609b82c3008a18c44ab8453089e339a16ec7d711a622bc47e82dd108d0a36183878684a70f2425e84bb0b82240c48780a90916181421e856904a60f7c1f383e9081a18a2129c7e1026e12ec464847919b623ac20d8df3081a236c57c88508327038405f82d50172092c117857f0be21b140bc83c9026a169c2d985b9051a193c388819304a603ec078846f06ca0db458083e307c20f94361819d0fc60d443f0889b119231a4415435181f626241a884970fa21f2c3e387270f6e007c18d4351827212cc737861b16ee396c2798e1083271c441e4828507be0fa41f5840d0d9a1f8c3148351026e1b6c0c988e90d8e23621a8c7d10e4e120409e8350832704dc36d819311ca1b1c46a46db914e20d4451873b09021b6a0c9c13709c6064c41f883b0d8f120441e4193826e0b0c0c988cf0e82120401f86308c531f8448788b711b6242442882dd89c6064a129c711017e02e412583c904a61f8447587ad121e232409b849708fe07dc30286cf10d6185469e42538e2202fc05c824b0d7a094c24b86cd0fbe1e0c3e583e307c207dc3ed87c70f7e13b427186c684a71af430184bd0976159c05f80b9049643741e482dd01a611bc1ac836506da0f8c1f083e50d860ed412987170e32023c4a881710e661f2c4638839118a222c42e8137058608fc0e486288e671af430187a1148a1ccc3cf84ed003617440ce870f0b961b544a78ac08f43180c43488610f7e216c2a790068f3f291439984ed0ba2364c1be47338c061f6c48388b111ca04dc2a88dbe8e333ec40894717815a1e643c787a909da203a129c4bd0976159c05f80b904962bdc0fb8bc11e76023c4a887990f2a07bc3e9825285bb12f425d856705ba07dc79d80f10a1600e44fd878885bb1af416e813705ce1f7c3e887bf20e6153c7da4711887a10e447446cd892e124c3e742dd8c061af425986cf0daa186c30a870f05ba1f7c83987be85bb049c16e82b9145a173a35ec481090a22fa327c4bd0976193c23780f1013e379c20f464f897a12ec25480a10ad2106c1c08df306c912a620e832907020d92146c0e10b7216cc05f82d50172092c117857f0be21b140bc81350b4e0fd4812908b20f60a34254864f0f061eb409b84970f5618141e4842b0d761bcc83986910f1e121452680a101ea1e6414283eb1fcd193e05c84bd0976027c6f381430226108403a838d184112a621e843b0f5622d404f83ef07ce3084089428da1ba0f24366828d0e22125c06b82b9024e193c32887070d7a10ac254843d0876415448788b5011e19c40a1854d069e1082388c13907921f7c3f08605087a122422b84930f9e0f7c1f183e107ca0f1c3e587db0f8e1c9c01e84ed09c6007c82346cd82721f0c44c889b092e181421e848908ad1b160708573017e343405c46c389760f7c1f185028d070ce43f9440d837606f40ed8054881306b469b41f1897612f42b6831f03e22b546ed88a683e30c2425d84bd0ada0c7c0f8885b20da24720f8c4bb097a15b474384c303fa2184434840d0812) (ReplayFast.packedGroup 6 0x14cc5538365006e0c7402b90a5204a166437088231182234442186fb8042010c5328be28dc31b8440d881f1026380c0218f8d19c91b8625d831d06ca12f4606842909960c9445e44298042299421445998e8e1cbc3a0873b0af30c9460640dd8a9a069c049823105ee0bf40548a610a1a0f243d285d5033603743a3874b0e9e1cbc21e81cf04e6139439582490ff909ce82d859881bb1e942ea85b301521c8c2a681a70152298416d897f0b4e143417b82fd033609cc09e84bd0802024c3f182310dc21f6421e87d501ba21fc44a882710ce15e414482b5039a289a06ec2730462024c3ec843d0fc60f240ea88410af2165437d86ff0ae214bc0cf84e3109a205406e8858909b075409e820910320a2415a8fc284130824278884591160f9c44448418fde1ff612a80bc8fb31f8c4418907113220a410488688fab1a0443f8895104e219c0f68579028e3752370c2f705fa066c124824b132e1b84403882710ce1dec0a380050fa91b86125824905ee0bf40cd8093046214340ea87d90d0221a444c88290512051c3704681887a139434085988fb3265c04982fd0792202c401875d087a122c3ec820d21760f7c01e89de8fb304f404987e30a1a0f243ec46e18492092c4cb813d01261f8c118850d07921b8440588030eba10f424587d50fb3155c00385230fee1fcc7ac83e7007a1c443fa47d59f1a2dd2370c6e10efa10fc0028eb1152d1b8621e84e51cae1a064ec90be84e704f404987e304620f2447b88f31122208c0ea828b0faa218c104887b0492092c3ff89970eee13940a3800516d9082614581d5027a0ad40f682610dc215c47a08681033e08240c482728fab024c47b8231048e093c43d87ff056a1f4e2728f2a8f4b069c04984bd097625fc2b447a1897614143a387370e961d443a087390e761cbc39a832509de07b4754479f8e4a29cc3a847338e6e1cd439c820b8512082a35dc873118a222c35d885c8e33209c412881d1042181c23c89ba8e2f0f94194804b0a4519de39185b301ed11fe25d850712121d44464847f105512be10582758f221b14442420b856a082c0f686770cfe09d2256c4ad095e076a38ac86b10ba2054345878e8db721d446a888d10be1aee30381db856a3df20d3c0a905b608bc53085a3034e429406980bd03b60f8c1f483f107da14cc29a8e85002e055417980d1021a03dc04780350b6606741588a4d13121aec47b874f11b2231c3d5890f0c3604f41e5c49307951aee00b90dd079218142b58447047e1aec3e9873e847f1ffc3fb87f50f0e08fc3f3456b9156186c2b546bb80121f4c3fe456b9146227c3ca881b047f124c38a41db81520b6c11781a7017a429481280d30b46298486e83c90b4e1f8c0ed8329047e21fc483874b047215e421e813d0d7640ec0dc826511aa07644138493100e15ac45883e7118a26ac38a88fd01d61ea22b5c43d064a0024274856a8d77168c483852310960f8445886bb100e053c2748e508d770f7c46283e109760c7448384bd02e205bc58580cb03be03d43328a1d104e219c47280210aa6271a11fc3290b4608bc286823f11061d3c35d8523109e0f7c1f08597116a10ac40586cf83be05ba215c1d5029e08d421546bb8e9e40ec0dc826503b2202c2cb83e7116a2b8c00b84e700122ed22cbc8290e9e12ec46380370a0e11fe01084f1181a10a662f8427189d0ca61f28e2b0a4508fe2d1822f097a12ec11f84e509c610a42bc847f15da05c40b781df0196076440d80f50a46216c1ef8329113e141c50e84f1101d11fe25d83e107ce148c0dc826503b21f9c01b85070e561fd401084f118bd10a63f789eb10e108fe2d187e3045e14341e484bb0d761cdc09e90bf0dce15c430a86cf0a460f7c1f0831d10e621c4214823f0486215c3f7817102de032c07a4429887a16642cb854d083621e423f83110da210a476746cf887a06e47b2826503b2205c3f7824312ca16642a6821510ae051c6f784271bc51aee21e82390af233dc7288e8f0b2e06ac37d8571217e14bc39881c10371076e3f180bd0a1a21ec47b88f30472076c3ff817102de077c0658011001a07040ec882301ea22ac3a3884310c6138c09e90bf057a0a4479441db847223cc28683c909ca074c29781db0a46210c1f083e5029e22ac3a3842b801227120edc6e50e0e1bbc05490a505b606e413281db10461d1c215889101bb0ad406e442b8152169c2da80e911f21e942778608834f168c05482db045e298428690dd079200f41dd86c702de055414386cd217a012c367842b10f623dc3ff88f30e8e08e40d384e50e3204f438b442b8fc61b6c2158883120e1d3c7fa86ba8e2f3cac74e822307211ba630b86b50ae2018c1d68373033d1aee38b86bb1c3e02246b646bb827a074c11a815f02c637544b184b3844243ca215c3c908ae10ac43a873311a9115e12187370e9615e427281d3162239443748ebe88570f2421583e708ae21c439988b088af0744192817e88570d9421588730e662312215c13d092610f41e485a70e221e7c2d9846f07ea10ac2bc887f09662212215c43d08ae10ac24286bb12121bcc4b2479f90fa23f4399c5790e33139438bce511bfa057474e46db8fc60f242d387ef10161fdc403872b087a15e4249813d0db60f9c3fa84b3101a1c442d988028e232a5423c8fda8db71fcc57683251ded)) (q (ReplayFast.packedGroup 6 0x32c368816e8dc3019c0ea81c710951b4600b809321ba12ec0e081df01ea169428280330f42153409e86db0796180c3578a73091219c400e870710461a1640d84930d091abe3c48dd9181913ee25d81bb037a2a340ec8ff30a0a069a257c4bd01ba162404985a7017a0344047817104e90f2e47c882b0af222da13ac0930f0e20342d2829b0a9a1b1204dc0dd0be202a416d90dd097a0f8c1f483f107da05fc02b90a501a6409423f8f5b02aa0bcc04d8589017a0d441ab80d1021a03dc2d982750ffe1cac3fa87f70fe61e1c406843b027a14e41e5427581520fc41f182db01ba17c40bf8057214a11fc7ad82f302aa12f486e9025013616241a880bd01a2043407b85b3089a0fa401a828701a612ec1f6831d06ca169c27d82a504e9026e1f883e305b617c40bf8057214a15fc057809a84eb3d6c86e84bd0b1202f42d280d10a9a023c13a87330d5e2224257885a8d5f074409e80090986376c7508dc3149e2ee45ca8a071c461c0a27dc0dd0be202a416d817f08fe0fc41f18057214a40941f484bb07da0c7435781410a16106c2d985b50bb203dc0aa86eb09f51abe06e85f101520b6c0bf847f0a75174625e84bb1036132c3ca868b116d11fe1f883e300ae0fa425d83ed063a0d9486e84bd12f6078c29b81e70b32064c0d382e91036132c45186fb10690ba600484c31bb63a846e18b911a622ed45e18b831772063c1bc892a85cf13a46ed8bc303122e520d3c7ff0fce1fdc2bc87f281370fc41f6801501a60fa425d831d097a05540b6853b09d6176428582a5055615a4052841b03e21fec406878701361fb20bfc1dd0375037605482db21ba29840d382f701261bfc06e83e307d20fb485e8533154e14ac02b8037032642942cc90250dc223dc46088ab0ffe208c35784e900422c8a06ec0a905b6298437f80dd034e024c17e90dd097605fc173803d214a06e4812852307be0f8418e852b0836005c40586eb043207c2173c1a7012605fc48382e705ee0bf40548a610a1a0ba4414819b033213ac00d826885d3069c049817f120e0b9c05482db14c21bfc2868457118e0ba41f390bf116a14ac3068aec88af0084278826882ff0b9c09e81a701261f8c05482db14c21bfc17b82fd079205fc37685710c6617441b586e5007a0eec1f9872308ae10f48128ff717fe16cc0cd8037022e14e43684457834e0b9c0bf86ed0c661744372803d0e4602a453086cd07760dac2b8813d01261f8c16d86ff01ba0bdc17e850d21ba0f2438b847f003600dc7c2818111aa115c249871088ff0dac09e84bb1d7606642f0847f090a1b463688493103e23540108f848e470bdc17e88f31f0a006c010819910451c5e21e844b088623cc3bb88e11f0a107c00d801f0042027c0cc87888dcb17441b5817f0dce185405482db14c21bfc06e81a701260bf486e84bb214a06e4812852307c20c74295841b002e1bac10c86e503e210f43ff46eb819a02f412380aa8dcb08640f887ed15da3bc43fd45d182fe1bb4173813d034e024c3f180a905b6298437f80dd05ee0bf428683c9097a12ec17485d1103a2314460819b033210f4275850300361c8c2d982690802230c01e848b214a1b547c98477083e22fa2e8c6ed0c661b8c359850d07920f7c1f385231eb200f4372852b0ba21ffa372c2f705fa07440318065003600240cc881a85d31b9438386ed0c660b9c05482db14c21bfc06e81a705ee0f242d381cd05d20f7c1f385231eb200f40318065003600740018171025a045c3c380090f291abe45580090ffd17463fb82e30fe5173607485c085d3060425d88c5006e141c2f088c909de0a6430485d10f3211ec87188c282ff0b9c05482db14c21bfc06e81a705ee0bf4286817f11e642fc0cf84e309d622ac0cd85e107ce208c41b88c082ff0b9c05482db14c21bfc06e81a705ee0bf4286843d05d205fc2e6819b033213ac1af819f11891736413881d217e0f9c271881a82ff0bdc28683c9039a05fc85f819f20e2138c27585e111920f9c45b417f879223141ef83e70a4623544588f59064a00f40bf88070a570954214c01502e10ba617381a701261f8c05482db14c21bfc06e82f705fa14341e484bb0b4e0dac174852b030207340108429006e141c38685e10c2e20dc031819f186a309401e81ab0372212a295c36b05ee0bf422b819f09da13ac0cd85e11055115e17b82fd0976209c47e8c0b033510a61b584bb0302008401b85070bc220dc0cf8c35182a24240c284850ba10ba61b5813d21ba0f2425e84bb089a122c23c840121aa1b4435782e90302008401b8507181a17842148837061e0dfa174c2e909d6066c2f08305904e13b441542e988f20f240cf88270332006c1bf837d061e0d6c20d88d511ca0f8418888b085cf069c04987e301520b6c53086ff01ba0bdc17e850d079212ec2d387470e961d3c21e83050e5e066c0cc84eb06be140c39f85b30e92122c23c82e70dda3704375852b05d21cc42718f59207618dc01e871085cf024c3a7843d0fc60f2436a8d9105ce1c84125825508ae1caa182c0930e9e1d2c17b850d079212ec0c081cf060a1d442f084eb0a0e14b41ef83e70dc6148c3a0873b0d663d6401e82e2860b13bc14c90710dca1c1c2e686090aa2153c3928735060a1d1237fc3f10e2d03760d382f70152298486e84bb01ba0f8c1f483ed217a) (q (ReplayFast.packedGroup 6 0xf40e090170ae643741e48117017a250400d808f013e032c2578a8d0dee077c0ca80570bc20f842a6820309160c6409e80630c56185c33e82070c0e0b94425822910fd0c6625d83210e7e1cec18c8744891712ec19088c111560c64470420789760c843a682070e86230c18c88ae840f223c130886084071fa439588070ffe1fbc3f887f30fda1fd43fd8803057a04f4303848b040e08cc10144af80e2070425e84010b12405c86e83c9006e0f7c1f3835f071a015c2f081d90a9a19bc30384af0e561ffc3fd8803027a1d0a257c607095e130c6ed84e71eaa1a2c34fc33902ba38ca345c08b177d12be39d88711036222442d813d1fc1042625e80dd0b12024c2f880a905b6042421590a5017a12bc3458af30b811a2e25f868b07d60f94036836509e6044a345c4bf0b9a00dc08b811305f2027c0dd83fb076a015a2e6c4bf07be015c0dd82f9022e04541c284f3813e0fea257c0a90856429406e85f105b612f454682ab02aa0784550811500ae0ed42e086f7161a26ba215c4bd01d61732183c4bb06d6140c18e8017060e22c443888b7106a13b40a78e4b170a059c6db430789760dac28184c3060e10943a5884b10fe00240a78d42884b139c27683459de60ce45e1430792121d44442885109ce00240a78b82821312f406e85890126026c2f8857301520b6c86e85a7084a12bc2158345151a067400d803507de0f9418385a50272153408488f91212232446d88b70c0e14e43ec43458b4e02a406e85f1013612f42c48425085612bc01c834507c20f94279863113821a162e7873e8c63055c00b864f060a284c318873e860b20dc182464f984a30540ae8b2489e7055c00b80390e4a1e243cc864f0f290d162d380a901ba17c404d84bd0b1210942158039095e43741b2834507de1c5c27987250f121e743d68c0d00420a6460783a10f4113ce1b287170072173c3ea83650e2e173c01c85a70d0a1a2c279808918791a161b287170072169c3978827103e1c0c27685b9189a0d6c41245cf9382008c39743458b4e02a406e85f1013612f42c48425085600e42578157012643741f983cb0d5e169414d84890a9a173c385870d0d3e15c40848705000601bc85280d3204a3f5c2e8866513a20d14462868510390d163458e0306891c162d380a9097a03742c480930be2026c212842b07e64374257803907961abc2d2854d02120b7c06880bc85bf12242a6829b0b9e1c342b887050d66055c25d831d07e60b6c86e808f0d8a034c852803d00e2012c0aa82110cde1a14411881f10360b7c4094685804613bc7d3889e8213122414d85cf0e1e1924539810901a6023c85280bd00de0342215c4af02ae024c86e83c907be0f9c1f580170b4a15342158bcd0066166435783cb0c061224338870d0e1e1c1c30b86490ba600747cb8067011e03445d045d390461a1440f442b85b62a340ce8057060e006c85280d314e61e7c48488db116e22144288513085512be0ab809305b6437425d84eb0d86140c28283e707d62a3400b80570b4a0c1c85280bd0a9a034c068808f0ce624243a888b7110a174c4284425897a03742c48093013602a416d84bb0b4e12bc21285030a0a0f9c1f58aa105f6034c00b8275107a02f2212c4af0b72435425e80dd0b12024c04d85f10ae602a416d90dd0b4e10941ef83e707d613ec02b90a5017a034c17981c1020e00cc0ef801704ea20f604780d0820f43741e4819d0d5e166409c83cb0c0612240838823103e206c3ecc4931079041e606801d020e303a1e5c19d0796236a083c01d020e191c32486170e1e018c30483a109de2352212c4bd0802024c86e83c9158600e43fe87d90e7e231446088c90f32230c867860709de27042458c0d189e109473747d9812600e43fe90d5097a100486e87d910820f1c01e8051109a1e243d681cd106e008414c862c909b2704426882710560754276829b0c5921360e68837052e316c61a8c250c5a06b44284841812600e43fe90d507e600443fb87870fce200c1ad89c1181d00460b8801101791ff686e83ef07ca1b440d380bd001a3d723ecc74b0ea21c943a4872f09da008c607868b08b6313a257c0dd013617c405482db21ba12ec2d384af07de0f841f38fcb0a0600d438b87030e56190c39147038976140c0ce87030f121e74606883700421baa381c4bb0a0606744e087030fab20ac46d8c0d106e1baa381c4bb0a060674381803d037a4294069868b103e010c40947178976140c01a819d0e7e231445e88c90f32433c27789c1181a1bae607839f18b512be25e85c1013603742f890dd0152169c25783df07ca1b0c01a819d0dd600f402887170f4a1cfc46288c911161e6441c90cf09de27040bb8c348f4b00d40ce87230f4a1e244ba87ad00421e823d2c19d13821c0c415889b106e292c4fd4703833a270429c829b0f42209c40c870309da292a3d0c1cd106e18b2391c19d0e961cc43a887390e4a1cbc0bb84ed157d1c5e05484af21ba03742f884bd0b8204b43754703904e1e244e090608df71cbc003875e8dd7429423583c6895f12f406e85890126026c2b984af07d602f437288070ffe1fd43fb87f30f0e181c2498539027220f2372c1e515651b4686e807100de01b40b6819d034d12be86e80a905b603742f8809b09f6015c85280d301ba026c05e84bd0b12024c2d384af002e) (ReplayFast.packedGroup 6 0x2bc0b884bb0a0e0c842d381c105f207ac0de803d025a3cc427d85b30bc2159420c8671118e1cfc3fa87710d8b001485d467182e212ec28384b90ad6173c18486710d171e2440a80950ebd19c61b289fb0c3a303c278835b11a9173e40384f10fcd15ae601864f14961fc227dc3650976141c38b830509721c0c327872a840704e408480dd002215fc04d85f10152437425d85a704060f841f3835504560d940578997196a05bc02b82f903be429428380d3204a13ec20d896d1782178438a8717060a203a27dc4bd0976052c0528a1c829712ec283836503e603d405384030aca1c5c18284b918a6309460a8c470296312225cc67d0b9e1e221facceb19aa0dc45f142df86ca1c5c3818722840704e408480dd002215fc04d85f10ae602a416d84bd0976169c101902521163fdc85280af0b6616e47ad803d002a05c416f854d1cea15a486d87c50a0a0e643d288c70fea1e6444f88c90486111c4c342df802a05c486e84bd097625340528f3b178214140dd83990f4a1cfc3fa82e9113d080e08480dd002215fc05490dd0406106c1588247043202bc4b642b1815a02bc00a817103e21cac3f987ed0eba001c48e420381ba00442bf80a9097a12ec1018a1d015e0292101c54d0272042404d80dd002215fc3f185f101520b6c86e83c90976169c12380af002a05c410182b102aa084c0f5808f014e06f402885650a0a13ec2cc86af07962e847b784890ce21c1c2e942b1897a12ec2eb82111f71080e084801101520b6c12380af002a05c42a6813901ba15fc04d85f121ba2a340ce90db09d6175404786c300ae0a3485280d3150a19cc5d08ae711b6214419584091a6104e608480dd002215fc04d85f101520b6c86e85a7003600cc01a835f151a0f7c1f3838d00ae08ac85280af01a6409400a8171051a04e42a68a730406436c05385650f3e242448788db10a2203427287a2840712f425d8fb3143904e60b880d300363cec7d0841b1f6607c4405880d0fda1544539410981ba00442bf809b0be215cc05482db21ba12f425d85a707de0fac1f2831d040616cc09c8569021200e40368075151a42940578171051a40947d9841b03e2202c3f987ed0ff612e43fa4109897a12ec06e80110afe080c2d985a7015215cc04d81390ad20fac28185b907de0c741f2819d05620424812894d015e357209cc3eb07ca0d9425d850321ba0fbc18e87e30792091c4d483cb033a02bc3578a59027212240b881a705be11bc1fa856b0d1622ac45a88a3087a274a345c0891d0d15ae25d831d21ba0f242b58f5509850b7e1f283eb07de034c096807b178203d42a682df14e5080e04d84bb01ba00442bf83ef07d60c741f280a905b6437425e85a70802080c28185c1158600e435783cb053604247ce846517820a74047854d04fa034c3624109a1ba12f425d8569083602b40578109132e092452c410982e20422101c4bd080212ec06e80110afe0fbc1f5831d07ca02a416d90dd0b6a03dc85280af1eb601b4038806f02aa05bc2eb85d9055a0aa420d896d021307c40d3401181ba02a425e84bb0b12024c08485b30b6a405c200801101ee429405e820307de0fac037831d01a24104056420381520b6c08485b30b6a004407b80bd214a12f420080dd0b12405c049809b0be2169c101868b151a0ab402b815510920f840ef80ad002e0342345d0d50d0a12bc1ef879d0e822354446887511a6217c09c81cd0c0e037c0ed4685904e205c3c488190e5e2054412860703aa0ad409c80df1ef912be25d8507006603dc4fd867d095e281430e845b189e0624608461d9186224c47e84f1149512be6188c2b1866116c60f420381520b6c08485b30b6a004407b80bd214a435425e840101ba162480b8093013617c486e83c9073a015c0dd8a8d03b23fcc42480ad01a2005c1f3834f0b4a34a42a68203181a12bc30e867d8cfa0074342467d8e4a00843cc461d98620e7c61b44af93f60984257818b01fa268c3cc44af940a0e7c0438c5084c32b5c0c3818917e901ce0398ac08407208c3c48ac902721c62008c1090b66435425e80dd0b12405c2da8093013617c405482db21ba169c15781550382080c0de90a5078e034c5b982e50c0e00440f08849091633140fa826107ee04f435d89ab06b618744218439107d0fde39b81ed0e710986431873510ba218421c8121827a26aa008d0dd01ba17c404d81090b6a12f42c490170b66435410182e5078e2dcc05490a501a60b6c05e81bd01260abc0aa81c1080212ec2d3826103ca004442483f3063e122c1fb84eb0732162c09087351b5e20bc02189e287ef169c04d81090b6a12f406e8589202e024c05482db055e05540e085b321aa43742f88203078e42940698401037a02f45b9826103ca122c42480110b4a34a40b880cb0242218c6d7886107ee3bb2245c741027a1b6a090c4bb063e06f4662848b03da21ec39b88711062048443c448b89760c7c39c889110662224447812180860c9409042e5878e235443f889510ce07b4662426181260b6c1578155202e43741e484bb03d60fbc1f5807700f2141c18e87fd023243942d2866f0916023c2a6860704c2405443042618e860fdc5218ab48407037405481090b6616d404d85f1025a080a114c8070fde1fc43f6860704c1081e1c78197006d080e25e858901260b6c157815500e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ae00880a9097a1614032844f02b212ec2d3816b0b92179c1e982d7037606f454682f905fa17341f38365006e141c321834f0e0e37f462c8f0315963c5a383c4bb0a0e00dc38385290e962314413802114c91c1e26a8e548e0b236427288d48c87004486e84bd097603441aa8fb7082a09f44eb45cd8152004425e858500ca113c0ac816b0b92169c2f383d301360b5c0dd82f9151a06f41f98fb704fa170c2e686430d022bb406e89110a1e241a340c4d51ca1190e019879d0e82228c46c88d5103e00742718c588bcf12f42c2844f02b2172486e83df07c2179c31ac0510379179e25d831d02b212f42c285e71ca238b471c83370c5f22ec458861b8a2220d22f3c4cf02b212f42c28ebf1d1e06b442a8843109e212c4188835092a08e4110905904cd172686e85759df6133478d43c580ae0f12227c2d320590f1686e8d011d323bec72c81ab108620ec19283a1106a113c784415982b20f1447b442791ee23644348ae30bd633120b5c3e5075e0f4c0b582550dc905ae1f784bd0b0a43740b5810708233fd478d416b897a16142084065897a00442c290dd015212ec03283ef07d60f9418e851f02d6265c1d783d3062a1046408880b0ffe2bb42ba8f1a875f0b5c7f443159a622bbc6fc4065897a00442c280a900ca05ae06380bc82b3104447d857710f5031e1698a7a81370b5c3214069862a179a032c4bd0022161486e83c90b4e265c03283e107ce147c1b280690136204439588070ffe1fdc3fa849503aa15d428785e71df63c2438d83a10dd1026e008899700ca0f8403484bd0b0a031c48688f30e961dec2ba81d1000a026c5ba815f1715031e008899700ca0f84034851f066612f42c281d309ca05ac04d8781018e05643b9409b800a026a0b5c7530e8e18dc2ba81598a1e3c6a034c51f1222241c3a7877d10162364002850f081101964cb801100d20194083c0dd120e139c45a40dd89ca13a445840658022265c0348ba1097a16145e48065018f1ddc3c085750ef901965b68b8302b22e5425e80110b0a2f244c283c90152026c48388f70e9e220c169822f00ca18d40d584d881372f24008809b0ea615d43a3409b972a2e0c5e48985079202a404d88f310f60b4c1178635217606ac421409ba1ba2ed400883c90152104421382d321762efc01e9025026501a625e85851022202c39587ff0eba2bb43f98575000e2f22008d0dd01520b6c06e85730be2026c008857f020e01a485280af1eb605ac4cb80c7073a0ebc02b81bb151a0be408b8115006e023c1f383850af2202c3ae8aed01cf09140734579974210242ab839f16fa2ed40af8b668aaf2ee42e48b7e88132dc44f68b86875f0e744cb90dd079212ec1f783eb00da01c4025831d022e249c15385070cde1b4409081d3075e0e743828ddc82d732d452a805707c210a2063c16b007a43741e48997081215e402b80c710161cac403855703aa42ea2bcc1bb00a20be4195808f0229031e01e90dd079212ec02b83df07c20c7454480650e9e1d2c39d87f903a6376c063905c881301b4038892700b9031e01e83c900ae0f8454480650e761cc43fc84091705019612081d100ca42ec31788f70c76186c063416b8eee1df43bd8773087a0f841f28051002a1c843b1817103aa1d745758ba1048634c4204816a80d302a40968068887f0f7c173c5570419017625d805d07de0fac1f28637063a141c46c87f7103e002c17343af8016252445a815189ca4172090c7770ede15e43af4069820e02a421582af01d64354074902501a6026c06e80110afe1f8c2f8857305b643741e484bb0b4e06f405783c71eb6055403481e103ea0efc0ef83f306aa0c840a8841f011e0cac10183af0eee1df439087790ee210f409043af8fc604ec34088f7118e240421f8493075d1a06120844b01ce0314272863d0e96212c30b8db0865723643b988d50fee090c27280e682a312ec19085a70a9a054420c901d033a006c34087730e820cac3fb46818fc6080c340874f0e7e1d1c3a587490e6a1c84225849309ca2a0c1d7468186561ddc3be877b0ec6090c28986808657090400286e10c5e185431d8657018e10fc47b420390161cac3ae87f51006112c0904139837a0c2439588070fd21e6c3fb4069820e02a421582af05b603747ad8155204a00442bf84bd097601a403b803706be042c1c685e104262872034c107015210ac15782db01ba3d6c0aa8011015e03a4075902501a615fc04d85f10ae612ec2d3811900d2141c869838b083625b2034c08f21aa43741e381bd0fc612ec2f0854d09f6080c034899703d60fbc18e8aed15de25ac0af816702720cac3b944fb87ce05cc1cc406982e2000c03481390eee1df43b9877909f61dc209cc6cb11ee236409c88c68407187c5608203118e1b743b8420384061ddc3be87730ef213ee21e89aa84071b7447b88d90273240421f89aa8213309426d8c48820f04e4084809b01ba17c405482db0976080c0838a8d033a0e2c281831d0b6616d41f080f700ae4292083c20302720424008809b01ba02a486e84fb07be0f9c1c0838b015e00540b881a7179a2e846ee81070e0b02244fd8b5b0e07380c40d410781ba042409c809b0ae6169c06981070db716cc2da80f689f715fc2f882db079212ec2d3831d0a0e0f841a7822b09f606ec02b90a505e603dc2d982de89f7) (ReplayFast.packedGroup 6 0xfc41f683c5002a05b411f83e907c60d9400890dd015212f42d385bd0b760b34179867b0aba11bc01a84b90d5e39d409083cb034e2a24539864f1fd62c6458d8b15012a24ba120c06508fe0fc41f683c5002a05b411f83e909760c741f18365002202a425f84bd048216f42dd82cd05e625a433d83fb014a1082120c3f107da00541f484bb063a0f8c86e8aa90bc2402c01b8287055e04840d380a509721abc1208a890c8a108448e8860878b019411f83e907e2004405483c5084e125455485e1055e12e41f483f1006e0fb41f190dd097a3a142d08193034e1614227815918b22ca40b38c1a892b109c1e2806508fe0fb41f883e907c6004486e80a9097a16f42dd82cd05e625a433d855d006a12e405785a117d216340ac8daf1886306c0ff8c64884f0f14032847f07d20f8c1b28011097a109c2de85bb05e611bc7428e7503260342213c3c500ca11fc11f80110152175c213447f8a6a077423f442787c6055416b85250a750f1611f806507da0fc41f483e30022437405484bd05fa0bdc049824b04aa066c2c28159006e069c15885e109be12e460d8c2902be3162158c2f705de12f42de85bb01de09f211fc06507d212ec1f6831d07c60d941f8801121ba0f2405484bd0a6e14cc1738aa90baa176401b82b10b421614227815915460f1417782550376064c02b81330b92034c8128597019a106c40084b9084e07c43008c650b2608fa1e2c01100ca02a41f183f10a660b9c2ea82b10b4212f42c2844f02b20fa455485d90a6e12ec1f6831d06ca3a140aa819305ae015c1e284c90b910ac6054801100ca0f8c1f8853305ce17642ea82b112fa0852173c4bd0b7a0b3438742b180ca0fc41f6801502e214cc29b83e909760c741f1801121ba02a42ea82e705de024c0dd825b00ae2b7c812859708360ac2173c0650bb214dc05487bd02a90486090877280d33ea46f8406585ce0044054806502d601a41d783e507a60fbc04990dd097a168c2d2858d092a175c16980af02aa29640f0807703ca0a340d342e7802202a4032816b00d20ebc1f283d307d60fbc04984bd097616f42dd85030f621b44037828d9a6210246dc81631bf101a6054801100ca05ac04984bd0b4616942c682d3015e1254034828d0b7a16ec387867b0aba0f8401a84b914b218c40b882e70eb90a3603480a90022019404985a5092a12f42d1858d05a602bc0b590dd202e38542eb81550e4604b44f381bd078e0a32391c011015212fc25e8133204e170c57083fa8e33165c4a0428d815612ec19083f307a6015c1aa8133132e165c0ef8033097207d65fb867d159101a6054801100ca024c03485a5092a12f42d1858d05a602bc0b590dd09760f7c1f38a5902e21c3c80b8e150bae0c7c05581550e32075c0fa8057051a04e476f876f0e421d7400484c08e3302ac25d831f02e219bc0f581bd025a260c4a081a70d5e0c242738edf0edd1c3e25e85bd0b7603bc3d8902700ae1c3617c81ba892b12ec2e684f3153101a6054801100ca024c25d8069092a13cc28285d50b4913ce25e85010b7a16ec16680ef1541125603483df06d602a4008806502d6437424a838509e600cc0c08701151a0f4c02b870a85f712f417d81df0b7a0ab40aa470b99e63c047458ef507421524568470185da27a2279c3df002202a425f84bd0b2e1c0402b813315be0bb4166811509e6170a380c0a90022165c032816b012612f416b81bb05f2045481385a51cea275a24ac06907ce0f7c054801100ca05ac04990dd097a06742cc870b092a026c00b81a70b4616942c684df0d5e02bc00e8ba1105a209c40f850f1789125605490dd002201940b5806907be0f9c385819d0b32015c24a801d0d5e165c08b82ed026512561e9882d1046209c40f881b102612540ea8e0300861c02385c19d0e16026c1e98c4b0cfa1c0a385c19d002e069c6098b2302ba308a034c01100ca024c25e80690b1a168a33ecc17186e062462d44b98cfa12e440e470784c22fb226fc4bd0b2e045c2eb82a10b7901a60328093002202a425e82d309be01a42d285cd033a00d415585971e62045409985c31cea0ed423745cd89762a2a034c0a9002201940b582d309be2a3404980af045e15cc1e484bb0b4e0d941e98057026640942cb8035033a140c2ea85d9202e21240aa80a5064207040348eb3011a3bf2034c0350b9a179c03483710e0e377c69d8edd040a1cd2034c8cd118a1264034470786e2007c6ef8d3b1dba190e102878e8bcf1e743a0801f1179173661f8c508b2f12f407580e90b85137e03280a905a600440b584bf097a12ec28384df06ca165c02b812d03760be479885bd0b8617842ad83fa8b2f137c1b284bb0a0e00dc054801100ca05ac0de83d31e023c4c6fc8acb18a9137e05482d3002201940b590dd09be0f1c4f3813289bf02a405783b5087f0f8400a84bb0a0e00dc0b880dd174210fc2ab416b8126437425e84bb0a42147c1dd83b305ae0f7c1f083e50372099401b850703b2005c2d1858d015e03745d0855702d610fe5b68b2315962f0a0b5cba109760c7426f84c1116103761f083e5002e10fc3ae40658022437405484bd09761614032844f02b205ac290851f07760ecc16b83df07c20f940dc826520660c740ec9025002e172457680dd120e165c47b45c9806e3a3c6fe8bc918b23c0c67b8f6b1db1)) (q (ReplayFast.packedGroup 6 0x17342d2414b8126018400880b1050605e41f3836507da12f40ce814b05f2074c28f82e70bc2137c2ad84b9014a07d41e981bd025a409c2e1846f0866168a1c9c81f104e143c41641f5833a07d20e9c09313aa00420a5c0930022275406ac19d02f20f9c1f682830a3e2004173805707a6030c25c8597055e045a061c19d17ca30dc33e80d5184d018600880b1050605e41f3836507da12f425d80610126405c28180c3006e052c10c80f51ad6084c2af84b905da0a7419085bd0afa2124334852302da069c4428f65025a15ac56383051079052e008817907ce0a0c030809307da12ec80b8503018600dc0588365018a0e4c29485f50a3d031680b80930022418c4298c2e81871c040ce896f21b61e0443b813280c30044058817907ce0fb41e482830ffa12ec0a586ad09d6140c2e68507055208645e08f3b1e3e023c0cc82ef04620bfc00d80350266028c01e80571002143486481d3018a030c31e861700c21d3c39b872b0e9613944c240c5818a164a0e9c77d0eba1dec39084e5208d031622280c50c7a15c40e9872b033e201a0e9c0050e9e1d2c3a081d309ca1e32356c14b02f20f9c14186ad006e1c044b7878102651ab60a5801101620a0c0bc83e706ca0fb425e84bb0726147c16d852904321ab42b3906720424072356c19d002205e41f3814b05060d9405883ed0726147c16d8529022612e410c90c9097a12ec2b285b307fe0c843d68437049e0d34442884d034e164c04b8787000a1c92294c011097a3cfc2849067203a402c2e04393802202c4141817907ce0d9425e839300ae04c440087c517823cfc284906720350e4e00880b1050604cc85282ed05de0b9c10a811704260b7e2b280a682970044058828302f20f9c1f684bb025e0e4c04782df00060bfc1a78961049e05ec0b78507006e2f040ec854d1e86148c21b814b0ae603a429485950d961d7c3b880210e411656291887b109d14a629c85950eca14a4365867d105116564f0842e8a531d9430f86cb0a52241a29ccc5b09bb13546124393825a04bc069801101620a0c0bc83e706ca0fb41e487fd097a12ec2d3821901ea15342e681b912de148c01b8d6b09720e4c83185670b6e20dc2ff8245089615cc21984350b2a107438b86f5061e0c1429c86ac8727148c25e86db0b0e0f4c7c68c6285bf05e41f383ed09760e4c5e082df0a06141c1548e0d03310b7e008817907da0a0c096812f07262f040dc852301a61f8c05883e706ca169c4b78877201610ac83184b90bfe10d416f871701de0c140b8864f04050e4e047812f002202c4141817907ce0d941f6854d041e08442e68f4302aa21dc0ce8881086e0d240b88885112e229426e874f0e560e4c3a548a590521f9c1c98826912f231c46283930fe913760b8819d1082173c010880b100e13746294885833a1d7c3ae877110821c82440c19d025a05e41f684e1037a05c40f5487b833a23644148907118e1d3c01085130cf921de08589a890c71e8401b8365040621dc43188410e9e1c843a48741089626aa431c8290ebe218c3974877918e1dc439f8863800a1b2a429c55f202e10ac053412182421d1e3a3878e909b0c2438387e6909315f42ff484180422994327483d800a1cfa101c2030fed20de3bf8a730ea9200616b81ba8ffb02d4008465787d600cc1cc44618976108423085e087730ee419645eb83e217ac3f6450984fa0a8414e80a480d7023c15780a302aa045c43481c100d6006c284874e8c33091430c865687530ea46ee46d18006002c00387ed0e6a07940b645eb82e2086425d831f123a19142f587fd114e1b443fd47fd95aa3de454787f9867e1fca3ecc8751062145444347d58be208ba3dec7750a411eb625e84bb0432084c2eb85668f4b1e4440b887110f21cdc1ed80970906001c2ac47a38eaa1d7c00e87208f4304f409d87208f3f0abc215478183c2075c02b4777897a175c8324775897a2aa40f182f30b791d4e0da90108b6f243c53987aa8a7706c40d7842e881706f420588d90ee620ec2a980990a7634b40d78c6c881733142db85eb0ea614ec20581ff1a2d1d4e1d3839f127a323223bc47719b51d460f48f0a8e9b1fb4563880e8e8f048476f87668e47147c307470f8d0212965d0872b094a1d72368c00b1bb641b43b34681923a21a43f6885b10b237742748b9504d62d72322ce7307221fca2e4c08d177d164e3ba87fb000a1d122aec1210612202c3fd872b0f0e154c00e8bf88a77354c76381fd1c09125624a87fb11d220fc47284e5151e36d46e281ab191d125656a89b71a362a3c49e815f03561fa2213c0190eba1fb43f98aed0e56001c48d43fb897a12ec2ea856884e7024c118875d0fee1f9c405880715da0f3c0e7844b04e60bf4177850d0a2606ec3f443c59ea22ed2158c77b0ebe13bc3bf423f8b9e1fd20d3cf8d165104865828dcb0ee902a601988150f1e1fb4433886b0e6a0074277864e802300440bc40658d023c6a008c0a9002201941f183e907e20fb411f83c502420bbc17b82b1154e178401b84df0972069c79380bc834f005486e81a704832e846e1412180ca0fc41f683c5002a11fc11f83e909760c741f1836500224374054816d04820fec55485d7006e055409084df034e0b5c54484b90c9e149458c8b21163a2c7c58b8b15164e06241b7892a87f709042a6806508fe) (ReplayFast.packedGroup 6 0x52e04a80bb0ebe074c0ce90630baa202204ac061017603140528011002a1ff404a81d320c620242ad81210baa06740b88feb0fcd03160088093018a086480b82130abe418c1768fff027f15f44248bfb086d02560bc83c9012600543d0809510b6215c3c787350da208dc00e80ef9476056a04ac09301a6005409f80950f2a007439d409582f2060425c83df07d20a4411e80a507921e841a48449012a001c00e8241061e2d643ce87a9044208942be875b0f5d025614880d30e4a1d2c3a080950c0e0dec1fb80ef0e9211f42468f49020904fe148823d014a00540a58349072e002c003872b0e4a05b404a81c1027d0e5e1208b1503fa2c4a0a5c291047a21c43ca873b012a073409fca5306f62fac11089988177034c03080150ffa169c0a5813f02e202ea1bdcbef1a16061c69240e7844a039a1a4c7690e6e1e4442b80950ac10c3e2178b5f030e2c5a120cb63171e061c58d4209844a18fa05dc0150f42202c3f787f30eba1cac3c38605048a001c1ed815b0fce02ec0ce415b852e073400e8067162e12cc58d40bb89d62aa427e880d0fea121414d8609003e02ea09fc14b00c2005425e84bb1742370c09f815b09d21e5439d801f003a132c557881a82b71d3c3d5801f003a231c5578828827f018400a8ba11b86052c3fe8b9516da061c09f87370f22205c00f8aaf10e504fe030801517421ff425e89850b0e17c416d8409027e134c5da414b80c200543fe814b02c213ac1018ba1020e37746e18b83172a2db40ad8187061e09047d382090dce1df43b48615044a099a120cb830ffa21c440d8985029e13cc2f8824110690c3e5c187fd10fe209c4c2814f09e617c4425824185b62a32104c4491f4e1bb47c180850191080e00a81710fde1fcc3ae872b15da201c7bb86ed1f0635820b0c01502e206740b087f30eba1f9c3958aed0f0e001c00e8b2282c3067400a8ba1179a37746e187a3020e2e0c5ca8bc3031620a440d8827102e0f6411284d520b9052e00a84bb02e2279c18e80df033a221425c82410fe63af410640df802a12ec0b885030b9a141c2ec819917820294213830902420356230817880c31ff400884bd0976169c141817907da0f9c058814b0fc60c3c06a816101be034c07b80610a06141c75d85b51576148c2c383d305fe080c2048d310b3607ec1cb839080c3037c096812f01a6018400880b102c20294187814b050605e41f3836507da12f425d85a7033a12e4104852301860f4c36d85ff0ad21c5421984350816080420f8cc5119d08260b0801102f20f9c187819d0972037c096812f01a6018405880a501aa0fb40a587e3050612f425d85a7037a06e4864851f03b219dc17f884d040615a40548c070d15037e0b080d5061e00440bc83ed02961f8c03080b105060f9c1b283c906661ff425e84bb0b4e037c81385c10b860b6c852803d00ae3aec86c85e109721a142a6856d13f6303c257861d0866104c2948a610a1a1d4c2c986ad02aa299411888730412217206fc0a502f20f9c1f68283097a12ec17682f905ee04cc334805702da3aec0ce84b9109a1a2c06f82a30ad202a4603874c81bf27ec0ce84b9014a19c430e879901be222a0b0c0d5061e12f40b08117206a3fb20b0c0110162018418782e701aa05e41f6814b0fc61e8414183e706ca1ff42d380d3025e04b43cf859701d210ac08c808f02c206742f0854d0d46106439983492192148c21b81b903b20d340e08203110a1aec42088a486931f8c3d083650bfe06f421a859516e60b941be86bb091626ac22587690ece12b43b541618fc61e841b284bb0b4e141c75d81990a46070417e81df088a0efc101855703f619040b086b7085d0b9e81b80ab0f3e046206ac30f0296018400880b1050605e41f3836507da12f425d80d50b66140c2b482e701d6419c81b42e7833a0a0c1b284bb0972029409c832102421c1c5f98bf117ea0dbc40e413987f2107a06ac30f0296018400880b102f20f9c1f682830ffa12f425d85870a3e0b9c09c850701aa0be42f090e30ada02941fc8a1d069210da09cc011050605e41f6851f05ce0c3c0a5806101620f9c25d819d055a066486c83fb21c60bc40ef8781014a0bfc099813908d2107c19084950e8d0c3e030801101620a0c0bc83e706ca0fb425e84bb006a00dc155830f0a060dec2cb8719204e02ac83385c286f700440bc83e7006e0c3c0ca83ed0976140c27580350556006c0a587e300c202c43d083c905061ff42d382db0b6a16cc0aa825b06f604cc01e80570136143423186ad04d2241c3bd88d50d562312356c7a10e9e1c843a0873f0d57112c24687108b2714a4134874106b61cfa294c8d506b62312231c74904d223f2222c6bb09160d6c43e886503b6224a1bdc2db01621e841b280d3025a099429185ff086a2dcc172837d0d76122c1ad837a86fb07240ea873086f71aec2458479091a11141be430f802205e41f38037006a0aac00d814b00c202c43d083ed05061ff425e84bb0b4e1c040cd81c10f02075c099852301a6042c2cb80eb01d210ac2ff86bb09163e842198435143a2dcc187848d06b611e41bd844588c61b04355414b80220a0c0bc83e706ca0fb40a58035006e0aac0fa870103361e040eb81330a4621242cb41f58126004425e85cd032e167c61782cd025e10cc4eb414b812605e41f383ed0296))) (q (q (ReplayFast.packedGroup 6 0x13dc4978b2302162d720e9c1710eba1fbc4058aed048a08245c1413f811a327a06acbd917ba08945f34097802a080c5d08107130a089a035c09500c21ff400884bd0976025c157806b0b2e0b6c06a82e71ffe039c2b685e102f2081c295825a81cf0b6c09f40d5812a01ac2cb82db012e0abc03087fd002205e406a85e108c2023c0738093185d039e275801503a6080c5d081071236039c43441d38a6e074c0aa40e7802a080c5d08ddd1a0e246c5c180e710ad03a633186dd0ed2082c3b340d58022025403580eb08ce025c0bc859705b603a406982af00c200543fe85a70a9a17542ad80d5023206740478f4302e613ec399816107c60cb421b85730be205c4196819d002a218c05d82e90c0a22d20b0c01507e605c406e8107087d035606982af002a1e842d3810b02c200dc1f483df0fc60cb40b8825b02aa070424580d517420c246ee8579020e17c41d48e971705058600a87a11552066c0eb87e30382077c06a8ba10612041c1d48b831abe215a06ac7ef0fda076c3f8406b812a025c1578061002212f425d894103ba045c055817900d60b6c2e1906701be0e142ea8701006d01ae0088097012a0abc08b8941015605e40ee8061097a12ec099806b0bc2037c1af816109fe170c1f9841b077610cc530406b8022025c04a8941015605e403081330772077400a87fd0a9a105c2ad84370ae605c44a080ab011e005412d80bb1742377403587690ed607b43b3406b9282023c36588b5089201aa05dc75d01aa202a04bc09500c2004425e84bb0856025c05d8569012607744ea85bc83bb0b34284895e817700440bc842b097a12ec05d80df0b76170416d8508817712ec08984211f360c7204bc015002212f425d80ab0ade04544af82f905ee16f40b68c2f0e1d025603084bd0976025401a8033012e029405d823d0ade07740f184fd2031077609080a503b908f600884bd097605e41c68421083a15a41fc809313aa16ea05dc097012a00cc0c0803506d6006c03080150ffa2aa415685010e023e840cd81c103be075c05d81790ab60c041c683df065a1e0429181330db60f4c18a8aed0e1502ee052801502420c243ae87ef100e1fcc395895d046e0f641814097812a00cc01a8061012e171480b850115ca3e8416f80f4812f26f400d85a70176034c062906305b605e41af83df012e25bc1328bc101ea148c2a6808f14c220dc2db857301ab112c30c40bb897a266c2de90a502f2025e1c783df0f0225ba04ac061002212f425d80950176266c06a82191e7e05e404b85c101bf0fe4833841b07020c7204bc095017603540bc8061002a025c3fe90170552402c10a84eb05de04cc1dc816101be080c5d08107176a2e646e1818716d905861f1853302fe015a06ac0950176266c030801502e2025c0c087fd0976056c06a90170aca058418f80a701ea40647a984b907c61c1c2b5836514ca273c3cc40d58022025c0c0815b012a02ec4cd80610ffa12f425d85bd0b820b6c85280d5047a159c0bc906704830f8c1f48364847b21240bc85190d9903560b0857d13f902ee04b8061014a02ec06a812103ba009c38382611a56063c68441dd901203ba0e9c17104b5035605d80a500c21ff425d817901aa108418e838b1012058206ac01102f202ec05280970302025403087fd097a12ec0ad81610126156c2d1857d0b7a16ec2a284a920cd02ee052809500c2004425e84bb017605e41f183e906ca0c743329067084203542b485d7204e170c8528433217a015a06ac01102f20fa41f1836520ce12f42ad85c10b760b3485888490a32015a05dc0a5012e060409080bb004e1c1c4ff84b8817702ec04b81810ffa01843d28237014a04841bd80d5002a12f40e982ed05de0b3416d816d0b7a178427c84b90402269a0e9c121014a025c0c08095026605e41f183e900ae12e40bf85330e0d052e2ae87ec81ab0254178813301aa077417a805681ab025417c902700220bc409982fd014a025c0c080610ffa12f406a89fb02c205e436388490b7a17842ad812101120dea06ac0a50976056c282850701aa029400884bd024203bc617859f02f2170c219838308dd03be00a81710612109a04bc09500c2025c0ce80ef05e2078c0998781019305e41ef80df0b9a202204bc0bb012a018400a87fd102e206c39787890df608dc22483db0192052c0b887e703a2025c0478f3f1f1612e40bc83e921be058204bc7e703e6206c10c81d3012e20842af882909d21ae20e9cb45169a2d1c5a5892f16a9052e3c480a50d1620545a48b4d168e2d2c51f8293044207b429e817c8193005406481710fcd03260ad84eb0e5e206c1ed8449046e1bec0e8814b0432023c7c580c9097218f40bc857107d23e9c413415b8976175468e814082970054052868b061103be05d809500c2005400884bd033a03bc0cc8ab9014a0bdc2ec816d0b7a052c61786811742129a0a5c01113aa0fea05dc09500c200543d087fd0b4e1da43b787210eaa02ec3af819d09d603bc3b382330526052c0cc8ab905ee17643b5816d0efe0ad43ae86030c120744815414b8382077c0eb81e30eba2c1c4e1877a81df0674152819905e22f040eb81e3026617343b0805681771dbc39083db0eaa00543d0801d02e21d745d0823501dd025603080150176031405280950e421d543b3814b003a0e5c5d081710eb9) (ReplayFast.packedGroup 6 0x1fc43c3803f0512035c243801f20c1038e0058053002e0d3414183650a46169407187b30e561fdc3f887870082035c4ab40e38a460d9400580530022039c2d985ff0b06094c1728b7301c603a40e9c39b0a7620ea074c52306ca03a438285e717c103a6289895701b21e2a071c52300a602ec1cd80e312ad039e291800b00a6004425e85c307a6419c05d80ad073631ac041895680f30f240ce85cd0976140c15681991782077c17e81c100163aec03880530b4e008c3de807705060f4c03c828d05fe168405d80c5873633cc16e8ca48177217c3828c2d1bf1025e2a18b3e80f30f4c3d9872b0fee1fa440887f5100e127408f80450dd21c6a03bc053002e1694030904b020e01a429d882f106a1cc4004891a80d313d459d4061802e01840838d311bf1018602987b30e561fa4576840e8047002c2da85b301f1002e25d8061004601dc6f6817907d6002c02ec19d00e2140a005c07900c20044011807702f20fac1b283ef065a37b402e84bd0976169c283809701a611a40758437016204bc8648e2b00d21b6c073800a80d30184011801100ba01e403b809702f20fbc1968469025e38ac6f68437219202c407583eb06ca12ec18e87fd097a418c1e985870186405c82080a5024201a46a28acb1a9d025e0bc83eb06ca0fbc1968ded20be04cc852846f20ce02c429182ed05de0f4c21990371e7e084c090820280ef01e4011805d0f6201843fe8011097a12ec0bc83ef07d60fc403a831d06ca01dc01c80eb20be04cc852906701620bb42de804d022a405c055407780f201840bc83eb06ca12ec1f7831d00ea0fc401187fd00ee417c09990a50e0207d4026407780c200ac03c801102f20fbc196807700ba1ff425e8469086e04bc04b85b3055a161c0498154812f004403c806102f20fbc196805d08d202c403a83f107d612ec831850301ce26a406240798946018202ec06109460774069802300c2004425e84bb0b4e0da402e842b20c6170416d80b11c5605e41f783eb07e21bfc196850314c2212456184330072002e2e8800b05fe296412780a50ad21c54332880f08160c1445f405d80c238ec0308a2503ba07ec36d879f0046018416d8e2b002202c42da83690ffa12ec2918a61109215cc21a817907de0c7402e80710232141c04785e10a9a025c03c81e503a60cac05d8107062a252430f8b94812f15340478023002202c40ee80d300c21ff42d3809700f6083c00182e5040e1b2c07484e30edd081e4418899041621a202ec01103f60b6c03080231c56148c42484bb14c205e41f78433086a077436d879f016216d43fe807700ea00ac04b8f8902e217840e9854d00ba09cc1228949062907ee1b481dd004601843fe84bd0976170c1668e2b02f20fbc1f583f1063a07ec03b807505e6024c02641fb80c2008c1668e2b07e20f4c1f784bb07d60cb4292801101620a8c2cb87fd097a01c428385e1018607ec17980930b0e277420842038e4635520fdc4bb07e20fac038850707a60fbc18e852500f2079402690170ab602ac0908d4f15e22b2c6a241dd804612f409990a5059a170a0e9cb0703a501c615687b480cb02341bd8d2f1041013625e85870a4a0cb41e9806480470184025804d0ffa12ec0bc83ef07d60fc4038806f07721b3418e836500460f4c0ee8093101207ec098815483f7004425e84bb0bae1ddc2de85bb053a151423741dd897a161c032c171062a20443f7880b15da15dc032402380c20134008817907d60d941f784bb063a012c36683b900de01b403883f10ffa12f416d884914c205c40588433025a11bc01180c51336170415481550f6a141c2f0854d04e6091418a868703f625246bb81d38eca10ba062c17109760c7425e80a5143a19942f5402380c205e41f784bb07d60c7425e8117054e0b9c15785690835002e25d83f107d6141c1f78171063a028c00580c50f0e1fd401187e6818b041c1a284c280170fc40b883eb05622b1c1828b7700ba002c20485131189028e0b880a305622b1c0058dc2814705c43278aed18a5025e0aa82f30f3e03da030c0110162018204acc15187a07fc62e406b8e6a411c433406180c2004425e809500d60a9c05180970126031480b8179133616f416d8849214a1b1c0aa40a3854e028c08a82190aca10aa04bc061002a01ac0b884a5012a0a9c0f987fd097a12ec18f809705de0bc416d8215042607dc2c3802709be171438080372032074c3f78aed1309074e6ee810703b9025e030806b012a0a9c0f987fd097a081c2cb85871336045c08a81330b7a00f40bc85c5003612ec18f801502e212941018209012e1fcc4ae81d284130fa45548036812f00540b884a5012e041c27581dc840f12ec030831f002a01ac0b884a5012a0a9c0f987fd002212f41038fff07fe05e411e8117026616cc101801b20f600f42ff83a30d9a0eec28c83f3012e00c4563854b020e24bc5ae42078976018418f801502e212940088179040e08f421b85f1048a0fa41f1820906ca15e4451424582f2080c08385c8847b2fec21a8a60841300440bc8061002a05c425287fd07d20f8c1b2832d086e13042f88b830af205fc5b4420789760c7c0088179040605c43fe87f30ff625740e983e907c60d943fa832d0fee0c4421b8bad175617c41cf8bb0840705c46ee8ba30fe62bb48098b9c83bb2e545b68baf1786)) (q (ReplayFast.packedGroup 6 0xf4c06280ba823f07dc01880271552002c5468229026a005c14281f7151a009c55480310452002c09a817906ca007c546802715520ab400b8013048a0f4c19980030016014c00d80110b4e0f241a680b304a6047c31586e10e6218dc39b814f0736246212dc7350c6e0fdc662411f8e26193408f888711be0e6c7614245804605e41f3803501960452114c00b00a60a0c00b8179051a0f7c114824509ea14ec39880091069091625d831d0476041c0498e15047a1f6c3a588c511622434472849d0982180422083230de108f6273861b117508ee26a8b82845300440bc83c9051a0a0c00580530b6617fc42484670ae6078c1e3853b0646212c3988835109e00241218447068d07de0188027055a2aa400f800b002212f40fb820904ca148c2908f25050616cc0118281002e2fec1ef8437006a0ffc08a859d013e041c2528ff517910826308805483ef143401880271552007c00d800b002212f42d382b305de17d438085210a3e13ac2ea850105960b4414185a50b86161c00b8bfb020e05e421b83c907f20c641a981d103a61c6c30b857100ce14c400488b083a7047c2f487df0aee1f02018c027055a2aa400f801b00161e14395880703aa074c0eb819b09d6175428080310fea14346e082690ae200f41328f5901fe0b2c79d822883a7201c1ee81d500161ecc2d387e9007e018c31587130c9a074c2da85b30fe2200c24880e51ad1074e825811f1021038e6508cf3035a32da040cb3d19e20d0c66a4031804e2aa4403872b00161ecc00f801b09d6175401887e9151a06f4177803d00aa1694823828315d900c6403872b007e411c13485130fee0a0c4048aec804f007c00d800b0b4e05e401883e912f60f8c1f6803500aa0aac0cd84eb0a6606f4013808105de14ac10390ad026a1e1440687f510161fcc3fb80e30c06111c31c413580aa06f414681d309ea1a9a071c7b30e561fa440687f50fe2071c01f828f0c590206018801f02f20fa401a82ab004e002c1f1805512f6066c29981bd09d60fb4196801b002212f42d3819703ee05bc8568081059e17cc2e0843708d2038c3d9872b0fd220343fa87ed038e00fc14a862c81c701540de80e28103007c4bd816f215a002c02a81bd06ca004425e85bb0eea419c04080e3851a074c27a80e901122cca040c01f006a0aac0cd84eb00161b5a013c179003e0fa44bd819b07c60d9400884bd0126168c2d2857d004e41f483385ba806305e400f801b0016004425e85a701021c040718031050a0f7c02a82650a4604d404988490b7a0bec1e98aa1002e034c14685a5101a1e1c2a68a72826b0f7c29181fb03be14ac0b740e3803e020438081790792006c00580110b4e00d4155819b03820bf40ef81d7026a081c42481f701c5081e25e85bb0cf616f2071c20300a612f425d8569040e082411d80e3118e2174272820e84771f8c3ed89070e96219c48481370586090c031829521e5038e25e84bb0ad2038c435886909da139467840e3841e13943a780e3121d083e6638c8f03fe33d2104c82f1096214439880e31071081e25e84bb0ad20e6c05d81d30a760a0c417884b10a220e44278835020e12142768aac8177018414180ba826b002c00f8081006a0aac0cd81d700a6077c17e81c10e0205e400d85a70a4614847928283076e04d411785a303ee02dc068809f04060c640f183070f9600fc41c42038f661cac3f4880d0fea201c3f6803f01c70a54276862c810312ec1af8502803f002c25e819d003e13f4280808101c605e436180550a461f34132408181c6020400f8761040502060ce801f0a0212f455d8f3d01021702101c00b00aa06f400f819d0a020a1427e8011097a07ec04985a50b46009c2be855f010216ea0fdc06103b7005c02981d303c61fa440385130fed0206008819d003e02040ed892705e217fc2c1884900160aac3da81d700a61bdc06981df038213f42d3827b08d60a148498061002e014c196848b05ca0e6c28987e903c7041c03441db833a007c28084bd0b7609ec2de40818022020400f819d0a020a1407181db002e02cc27e800b0b4e05e41c586c3070601540de81e315720bc417e8aa101a2034c079808f0b7201341e9828d04e9078e0058011097a17042de80f108de419c05680d105de10cc2ff41db84aa1b3a071ce3b003d020600f8285014a020471d80148103007c0ce828509fa002c008808101c6024c2d18581016d038e1fd807982e2109c2528309010a377200fc19d003e2aa40f189af1572249c17684bd0b7a170403c836501931b0c0bc4079801603c4008846f086617fc299817880e30e6c3e78741007e20ea00fc179033a173425d8503055a06645e081df05fa0704178800b1d7601c402984eb079201e4550811701c6039c00f81f503f6032439387310e961cd409b82b90a76181c10340c980160e6c275813d01920ae401f878b105e212c41d829304760a0c36484e71069032600580110b4e1f6c3df87cf0c0e0a0c06481db01661f020fdc203027a07ec3ed87bb0f7e181c29d82b7040f08ec1448f290a59080e39380d70e4907ee06b8a3c83eb1f0c39c803f1065007e0ce84bb0a060ab408b82f1154201c407481f517ae321c642826b0f261ce400f888a83eb2f0427a81dd96662cc45a0826b150d03a66388b2b02ba31ba073c7b30e561fa43fa88070fda) (q (ReplayFast.packedGroup 6 0x73c4278e3d0522126c30282550fba1d8a018c1a903fe00c203fc00b00b6007c417885f0f7e215c40a8869017604dc15f849b038618146b486530c9a19d43448299030a21ac0d985b50a2a21b203ec02b004e034c005805b003e25a417981e503d201f403f8031017607fc433885f10ae1e5c3f640bb8176324a018c03119fd01fe40987bb107620c441787e9109604dc15f849b04660a446ab864d025101f664381a91c7a20ba015c027136a002c02d80710056074c017402b801600ac038802700b601fc12e81ed01e201f410c8bc1054e2a8c10a810b049e272403d407f801600ac0388027003e01fc3dd883b10660afc13c81e1039e060c0628231046625a403e418390260a440c1837500f9073e00f88130382073c785884a83c3002c41d8071136a0e9c1d28d59065a2a4a0c1c81300e2016c25d8299052e0a44428878b00fa402c10c8bc115463e2408589c8818b002c3dd849b026e00442d38dbb10aa28442da85b90afa35644288847109e20d4301847b079a111c349407f801600ac0388027136a007c29d82bd00fe03143e787b70386060c3d9814f1c7e0e8471b81d39ab20cb20c1c01f00161edc03885a703ca0bcc118809304aa093c3ef875900fa181409d844b05221a2434687130c2a074c3f28a110b6a15cc83987e0818b14ec005802b00e2009c00f8045103e1d4406282f30126083c3fb814f0e0a3932062c53b00e207945e087f700fa053c0a38db880ff03143e14027801601fc013875100e10316022888c804f01fc005805b003e009c64381a9195a204c0c4818719922f7481f802f065a013e1f68178804f009c005805b003e013c0f080c510261eec41d8831093607b4417818318e6035c3c580b7054e3b920c1c2bf026e0a2c1358c7118de298c094821f03063f7a062c0c504d606b463841e1906624c40d680c5811231ca03fc0270016016c00f80c500fe07841478289009e09d413d881f107621d40bb81ed085e217c0a7824f0fed0a3e005805b003e12ec6438ccb035231d4656827510261eec0728189108e33242d985048513009c062807f0016016c00f804f04ea09ec40f883b0f9e21d40bb81ed18e6217c06b8215054e1e7213dc7e304f61f6c483882710fe212c09b849b057e08e414581c321dd09ee28988130f76213c418828b039e04dc24d82bf047207b417587dd105e19543b182190252027406b878a84eb225441985131119078625e83d30b0e31f46658cbb194a16c4680407f8016016c0088093185e0f4c03f40c59012002c00f802700e235640f080c5041f083c0b840c58056047c062807d04772a8c05b41e18022009c00580711ab20cb402d801f097a12ec17682f905ee078415482a70a0a16f4424816f023e38ec1b28039005e368c29d881310760e9c60641e1804e002c0388d590056007c03e880903c1083e00680b683c30bdc17c816f023e031606280df8a76152474540c5906638f40f68dd0804f002c02d801f002212ec01380df018a0f4c28382cf0b6a212413e82f905ee0a74150803902c63eac0b7811f03b601f429d8b771c7a37da0edc20f01c620ba0b1c03900b6058a062c05b018a00e46f6816380e212e45ee808917a9031615080c4820f016c01c8ded00e212e406a40df804e002c008817907d60f9c1f483d3059e212413e8aab03b5009e005805b004e05e41f5807100ff24e463e407d905e217c02287be809f022463e4027809e0cb4005805b003e12ec1b2802f00fa01fc2f0850701be00e46f6802681bf12ec2f08507018b045c512803680ff002c02d804f06ca0cb4017807d04fa0bbc16784bb063a007c00884bd0a1616ec237807f022e00dc0bc83f100ea2024026407f8072030c05b843309721b942cf8ded023e104203ec01f001612ec17682f905ee0a8c14e82a10a1600e406184b900fa37b403d807f015a02dc006874d0b4a041c6d1407f803e12ec285831d002212f406f84210b761424617800d023e3c4c7808acb1bf1013e00f800b009e0be4150807e809f002c00f827d05de0bc44b480c502c60a14005801f009e027c05b41638016016c00f80ad0156045c142803707de3d8a062c11500ff0a14027c05b00723eac013c07109722f9200fc0271ab2007a015c7c110ea0114418401f803e009c015807502f100be66281a9107500ae00f80270056013c017806d02f100be06281bc8057007c013802f09760c740f0800b02c63d1403f802b02e20f94196852304e620d442587e91bb6139c261828d0d3e08ea139c53b051a09a63fb80450f65058e0058376805700bc25d831d005607847a2807f07ca2c041968523126a098441a883b123205c43f4806902c61302130c32d044e08a412283391932094e0d68cae848b326c0d68cb0845322c428988a2844f2cc40d68b2e83ef2e540d58b3a823f041c57640c5897a09943e685f51552147a05dcc85035a320a035c84b0e6220e41be8aa51f1e1b82018ccbd035a329a013c00b004e077c0b782492119009e01382ad1552007c00d8011097a00c40fb811f05de1c0427585d50a02169479d80bb0506005c08380c505960b440de82d90b86423c01e835d00d6089c21b891b07f20e4418c81ed208e2252062c017051a0bbc2d281070016014c03b81e3047616d416a853b03ea0e4441881ed105d02ee0058055026a06f400b8013048a) (ReplayFast.packedGroup 6 0x1b0c08f80a9097200e45478c1280f3009c00f84bd097616f42f085330a3e0f7c2834053897a24ea018c0c50033009c00c85f505a2148417a85248033004400c8fd7016602ac00880192012009c00f800b01660294018841b06960fe4029822f05ee05e4032807f0a4601e47ac83eb00a901fe00f8011201202cc032802717f6002c1f884a504122ecc7ac807116762cb45978b41166e2d0c19b859080f3007c008900900ca0f2400c808f004e2fec25d850d001612f42838161023e19bc2f083290b8200f4036827d01a601e43f987e714fe1fd44d180a280f32f3429786e30c9a01f403c885f0f7e126c0924079923601e41c8407d9bc6136c6da4079828e07fc452875e80cb0f941ef83e302c1014e1a58027003e004425d85830626151c0bc82af0bc209f4299810b0a3e12c428340318022009c5fd84bb082a0c740188583040e0abc1ca85e0806310dc00840198022402425d80b3003200c4210831d02f20fac1f48078806300440598019004e2fec80480310fda202c3ae87fb0132154c69184db1a8100c600880b317f60c240f881211ffe250408a820705ee1f52016c85f0a2a20ba013c179005a0bf417781bb004e092c12482f700c20044804801f001612ec4cb80e100a6178401580650a0e0fb41f184a500e204d459687ed00621fa2032c4f907ce0f7c0fd4053801600b417e82ef03760384008802720120924125899705ee4224030801f097a081c2de80a512e209f403d9069083e04844ca8309029500b6008802721120184804801f001612f425d802d05e20be411780b3086610d40bc807d04ba09f402985e1040e16ec052844d08d6107c09081c302ca00e4190806480a70bc425d805280fb009c0089089005a0bc40bc80b305f2402400f800b097a12ec2de85e100a714dc01580ef0a0e00541ef8171081a07ea016c027003e004425e84bb00fe055416485bd0b861784016817900fa014c077832d07be0f8c28340ef850a0fb4283407d80220fe4059896c80a708b421b402d80fe12f40138155059216f42f085c305a201840089009003e002c25d807d022a0464235802d0a0e3c2c01b402d850a13e4016838f00a605bc1e181fa80fb02cc80484bb02720484077828509f20c7c0b78a5900f903be25d850701660484077853e839b127409540ef897600e401581cc80ff009c03080112012002c25e82ed045e02cc219817900fe0a8c15785c301e20294237841f0242070c1b2828307ca0f8c077407f804e0bb4117801102f210cc0598061201212f410385bb0b7a029413c841f08de048403f81c387d60f9c1f480ee80ff009c117801102f210cc05980612012007c25d83650a16201414183e501dd018600884bd1782091c7af8465042a160c15485bc804f0184013801f00fe128c01b40c5801602da030c061018a2f040e140c58022007c013807f018a01840f5828309760c7400584bd015a106c0bc83f920d20f8c28382050b82170c2f082d90e190816165870d04f908063df88150f1e219406c8a5e83d7428425c828309760c7410c81cd084205e40f483e306da21842838abd10ba299456441e98402271c1028c08839b12e45f584d517ed0186062802700fe007c0058061000605e425d83c907ca0f8c07084b90a0e030c0a988130f16212c3988839090e1564278808f101e086441741538a762f640d68bda80d72ddc0a9806a80c3031403f8027003e002c0b8806102f20f941f181ea80c34344141880902f2047c1f284b900c2135461140c5818a07340b841e183b205b417781ba83b7371c0d58db883a7063c0c38e92839f1edc01f872e839b0314013828302f20f9400a825502de0be40d9c0cb0231054e41a884f09c6212a062c027050603142518016818b054c2d28027094601fc141801f001612ec0d981c300a6031415382af0b96142c7f7811f00c214ec0ed40c580fe009c141801f0016045c4f380c4838701fc013801f097a12ec84281bb0a0e0bb42f087cc8367009c14184bb094601fc18e801f00160be408b811913ce03140de90850a0e047c2f08179077210fc04f818d0c620c64174889f0042206a0c6c7f30fce1fec39587f5101a008418d415380fe009c141801f00160bbc17e82f7012606ec08b89e72146031625d805307860f8c0b08507023e018406285e103b614ec2e5407f8ec2009e00f800b097a12ec01381bd081a015417687cd0bc200ac0bc407d86122bc408f8a8f0fd900ae1f88f80804f007c005805b004e034c015807d00fe204c3dd883b10621cc409b82bf09360f440e681290ca6193430b8063003a1e2c05b80c5105e0a44119868914f229c40ff8a6680ff01f4015802701a6002c02d801f0b4e06a405d803100fe09e405b8aa310be1efc42b88150e6a04dc15f849b03860f446b486530c9a185c0318187031a10bc536821f0d1101fe02d80bb0062034c078807f018a02da03fc85910be1efc03f8814818b0a9c551407d8056009c4da80d30016016c00f85a700fa03c46ac832d005e03146ac8831106607b4417821917820a9c10a824f013a024c17f87e91e16078a062cd59065a03140a989368307094c66b40c58f82205c43a886f00ff126c14581771fb901f600580270056034c13c807d0462024c062823b00fd0316005805b005624cc03e80930056002c02d801f0062204c3dd883b1062))))) (q (q (q (ReplayFast.packedGroup 6 0x384409807921260f9c41d8071065a02646498c8d073e322a04cc0991962062466f40998132062465d839f196502664a58cf880f31cc440984bb006e20e4010867d00d60c741a7817080d7008453284dc80c3009c0ec81bb00670bbc0b740278016009c0198179014e0f8c29081d91eb205ba019c027001605e428f8525014e3d647424027801617d42f88c6102f2009c81d908d0c95009e0bc80270a460fb41f8852b1d09009e005801102f2038400c801f02b617c463085f50a2e0f941ef83b7006e10dc05b8255004e07bc0aa80cb006612e483480610e0e020c52f4061902e204c0e780d480670064150811308d21b7a013c01f006e006417c8027006304647a18116804f0be40058c61016e007c008801902b6169c834827d014612e417c8255006e12f425d82130b4615b41fc868514be0eac30e878301ca1e4a00cc01f0976009c00c8061011e08640358099006205e417e81e503ce01e4019852305060f7c1d984b90a0e0c740f48421102a218442e8a65157901ae00c80270016076403580318032009c00585f50be200c2030c06101330064013800b00d7026403540618032009c00585f118c24234013801900c2007c03c405380a62bec2a7886880f305e40b7853502e20be40ec81e50a460a0c1ef8a59006e06ca030c019004e002c03080790be2318405b4079804e002c00c8079013305e405380c50131029e1dd830b0411018605380790032009c005825500c242441048ab10a4203161658c1c814f006403c8375014a0064051c0cb02e1028605380ad04a225a203cc06100d700640bc8aab00f101860058019004e007c00885f50be205e425d83c900620be417e85350d8e07640f28c2f0a4600cc0b8828307be000c52c850709721784065806b17a61c1c0e7403194f642340b74019804e007c0058011097a169c00c8219178201840478031042a25a41768287054e0aa42de85f1185e02dc050817901461f443d987df0f821f8422184810a9e08d4077811d09ca1f6a051c3c901e2143425d80a301de141406287e710161fc43c3880d14fe1fec06b854f1b4d031615f813701ce08d407480c5179a1f4c41340c5826e072c347868905d615c4326867f0c920314272852e818b1ea4062889481df145c28c83e9020d03a609b80e70f5620a44748899121e072c2408a5681cf180c302890e818b035c093812304ee127c01e81771e3206e43c540a3826e205c44187ef10de1e4443c81cb0c0a090c15c848314ad00c600c806100163c8a00cc0190506009c286801f001612ec0bc8d5907920f9c7ca83ed09c20d9428380370a3e148c2fa8f651eb21784117859f006201f403f87cb103a21cc46388c511921fd409b82bf052213bc384407f89760c144078415012a29bc4d0894503fe0dc476d407d8f7e205439a886710be217402084568063007c00880191ab205e41f3803709760fb4283828306ca009c2708437201a0d3401888150fda1cd4420885c8063007c00880191ab205e41f3828306ca12ec1f68507004e138421b900d069a106c03f800b1f2a148c7ac859f1eca17840d180370062014c03e80a3158e05745c440a398ba3c1c67d8edb1ed63a5203fc03710421fec3a28841117d01f62038053183237847008c9500be0de47d240538aaa2bea018c01f041a37740468b6a803305e401882fd05e20064013850d003e002c00884bb079202a429a86c717f6169408f8329016e014c0688437082a01f403f80a310ae216c39a80091309028e148891b07ae206a03fc7ed05221f9a03ec66f00fa1fbc3f687f30f66202c395878504660afc71740318032009c286801f0016004425d803117f601fc176828705ee05e41e485a100a610dc05480d1011e105405180e9023e039c1f2851f018a16cc03e87ef0fda1fcc405880d0fe207b4223867880fb047c03e40c587d612ec25e841507fe027c06240e7823e02a45fd801f001612f425d85a7041206e4290852307be141c01b80ef07fe03e404f84b901ce1a141008147182503be00f8037001600441fc85b3031a172c0f18319060e00fc3e540e9814600c403f82f70022009c1768179015203445fd80190b42014c21b801f00160fc41f483e3041206e4292807101de0fe423485b30b96049407484f503ba2cb2092c7ef0fe61ecc40587f7101a1cac15e84470c0a1af467140ef897a0ffc07c809f02c5028e25d84bd004e00440188bfb00fe00640bc85a100a610dc17b82ed0152034420a834b050e007c00585a705460bcc15080ad07f216ec0778517014503be0548bfb097619bc28286570072031410484b9057618c41be8202818b047c3f180a9079214341f28329007a031403ec07d046a090c44140c58fde1fcc3d9880b10061fdc2238137057e18a4668407d8cde2f340628f2b00fa03bc4c286450442088c72840ef902e051c42b40c594862ada054c017032601bc194407f80fe05540bc80270bea01e416580998a420f8c292407f803200c4013801117f6002c25e84bb05de08c404980cf019a014c0bc843700fe108423083f9063a17041c6894304f901fe1a580270a1a007c00584bd07fe3ffc08a827d00f216cc03f809901470fc41f4851902c5026625d831f0d0219141e487e3023e19bc28286570e9a00e41848bcd159214bc0398a5113f61bbc14582631f8501fe1f183df07ca) (ReplayFast.packedGroup 6 0x28e051805b00aa3e541dc840d00de01b416c80d50fce0e4c14640d589760c741b280d50fee235445e84f11346193a06ac4bb063a03543fa88c5119a0476287828c81ab303406a85cf09e229944588379098503564d186ea81470d940de8813107620e442584f101463f94196834d1ab201e2039c02300d6009c00c801f001612ec0bc815b07e2064c1f683e900aa0c741b281bd00f1008e01189ff0046009c00590c902f20f9c1f5832d0412393c08f8cdd09ae33da011c50d004e006400f800b002212ec1b2814101aa1d4c104811d2192147c0bc8d5907920ee4037806d063a10dc0398e4f024a16cc0118123103a1f2c461888b01ca27ea092c019002212f425d8fbd0b81048e864850d0032007c00584bd0dbe17041ff86a30126100c2b287e30cde04942788122824b1edc40f881b104a20a409b849b088e1c42039c4bb063a006400f814106ca002c25e85b50b720ffc351840300e60c1409187e71036209c41584250985048e00f8c0d1346069c61e884d182a311c61281fd124501ce25d831d097a20743fa88bd118a1f2c26588c31192303403986070c1a126c261847b0dda0cd436a411d80160354512820881ab009c06a8178820f0b2c48f40d58032007c0a083650a1a002c1e4811d2192147c29185f51eb23d9471581b9045e00dc0e0810701321edc40f872f104e207440b849b0dd2035415f8653097204a4069811681330264600411d86ca12ec0c983ed07e20cb418e8037018b041c09180810133021c0c48be281031f9c40d806909ea130203cc0370fd2204c41c88410e6101ae0138019003e002c25e84bb034601ac03c805b01321494291817902b617c40c983ed07e20fa4196831d006e0d94040409982f2002c0d1807900b601ac05d80270032007c0ad80c507d20f9c1f5832d002e04d43f387f7100e021c04c851306022f92062c4bb06ca031401b807507de0fc4196831d04c224d2062c0bb0346031426480e280f301ac0d180270032007c005801109760a0c0bc815b01c20f941f183df006e0c7408e81a901c6035c08f834b00f20ec421b857d0da608f4825411d850612ec1ef831d07c60f9400b801f006e002c070801902b612f41db83b31e4a02060838123023a0fd404084ca823b041c00f8189023a1f9c59c815d1939048e6448c0119162cb419c881a823b041c00f818915961f9c5ec815d034d041e6428cb319722b2c5ed406b8346009c00c801f001601ac0bc815b01de0a0c1db83e507c60f7c01b81cf0a423c946068fc90016007c0e780170346006425e84bb035605dc18781f5094a16d412c8567149a15a2077c52307e201c2035c06b035603a429d8019003e002c0bc815b1ca606243db81cf008a0f9440f406b81d214ec01e81a3004e006400f800b02f2056c03583e507be00dc0e781d3018501ae21780e90a7609a40af8e8a80c303a40d58e531c7e38dc0c483a1103d009e03081a3004e002c0bc80e1035201ac1a580ef0da6131c0d6813e81df0d2c0d4853b01de023474140ef811a319a074c53b03b501ae0058061034605e40708019003e056c01384bb00d60a0c1f283df006e0c7406b81cf0a7619f40e98dff0316371a06bc1a3017603140a98087103a0fd41b9837919a5021e0c3818f197101ae035800b00c2068c0bc80e10032007c0ad8027010e0ccc6ac83e700e200dc05d80c502a6144c40f8637004222f2062ccf919da2b2c061408780d6002c03081a302f2038400c801f02b6009c1968087018a028c27880d7034601c402283eb0f950316005801f0032009c030817902b601ac04381a3018a01c429d83eb117a13c474981ab1ca50316005801f0032009c030817902b601ac04381a301c203141f588bd09e2328c65c81ad19f10316013800b00c205e43e782c30022006400f815b00d6021c06281c90a4e0f241f987410cae0e6400d80630c5619340b8852b02460054065816f01a60be408a40c5865a072430381a302f2038425d831d071a05cc1f5807100e602ec0b8852b0132000c00a816f0f9e1d044b180b301ea0b0c30b887510be08cc148868e810f0cb40d180e10f6e206c40f80450a2633b467c8ce1018a0fac39780e719ae39240b98cef010e1e6a073c339066e3a72062c4bb063a20741b78cd680d7002c03081a302f2038400c801f02b6009c25d80c501ce03a473683e307e20c741968071006e02ec035881d103e0fd4336891902a606b45658cb280d7026445e874100d619b2074c1a301c212ec3ed8827118a03a414183e5063a00dc3a5806b004219f2074c8d5008a02ec04c832d069a05c2073c1a301c2424c1f483e707d62354413832d00e2035e04c80ba818b006400f815b02f20184013800b002212f425d834b00f20fa43b083e707d60e043ed88d5065a10dc2b98d4902e214ac4868015019605bc2be80f5143901e60d180e109760d9414183e507c60c7401b87db104e1d2c462803f0042054c3364061804e006400f800b0022018403c817902b60314120884a818b05e440980c510761d841f288390e6200dc27880210a7103160bc87bb073a0d941f383eb0e6201c40b88003002a258c059862b106219347614079803e018440980270032002c0bc815b01c201e41f783eb07e20f9441c884b10760cb427880a38146031477c83a51dc503161d383a11e09028e04c8c9080f3)) (q (ReplayFast.packedGroup 6 0x2c1de835d178e17e40d481bd10aa211c2d78832811703ec0a4812301060094005821b0116224c0bb828302f20ee41db81a9037a211a091c0830016048c239814a81f7002c0ab84750246072c26d80fa8247002c23a821b1b0a0534091889281f70094005821b0116224c0bb832d02f20d340b880fb1bba200a0abc0250016086c0a480830296072c0ab888d1126117c1ad8d8302b6222a0e5c0250016086c6b28ac5085d055e26780fc829712f48268ea4810705240a5814d1f920094005821b158a020a0a6c0251b0a09c4730414b8292002c10d889309b6009470c845f1ac905260058472822705dc26680fd804a398c1388d8881f705c41c8880281b7002c48b8dbc8117116422f8d868107136c6b240298a4a00ba012c00b004a022c75b4025804a002c71084bd08e6413426d8eac804b002c0148ec5004a31147108389031a13547654029801600a47518025188a363c06d8eb70106002c7358dd70312388407d8eb501fa333c7e9866b0cce1a6c32c8149029a3f8c0ab81f31752032c7eb89f1015503f60d7830106c903ee0058e6b1bae062471084bd0296198430981491fc63f4c0ab8ba9199e032c4d840db8016022e0458d8e8053002c6c784bb0052002c6c78083810634e2012c00b1b1e375c00d81cb004a3a8c06d80fb1a72044c07e8789033a07347fe8ecd0432190a0e6c24d0016048c23a87a681f712ec005802881b70dac07d862101b503ee0058e6b1c42375c32e89cd1d81036e0058d8f004a3a8c0e584bb1e4234e4014c4150d41009606d836b0016375c0e58d8f1c42020c69c802508060c5c7b886990d3a07cc310866100523f8c07d8de91751009625e800b1b1e022c75b80831a72006c7358e211bae0ff41ff8f3f1c76389405880cb00aa2ea40128cce81b7006c0058d8f043612f404580831d6e34e406d83fd07fe3cfc21880cb08e605e47568ba906ca06341b683e1076a0ce40d4883481b7002c0458eb7010634e40e584bb0806105c06d837906e23b1475a8e4105ea0d9206dc88b062e036c31241cb9cd6061c6eb41c38386072c5178d7a839709b41358da88387399476282711b1506ee0eb81bb05da066a0d8c2cf0bf906be1da8178834f069c0d881af1c1d069e64e81ad196506361b2818b876605e20c1cb3916fe06ac5c9417782ee397c4ed8d7282ef060c0bb82711d59060e6c1826d1b2d05de137826b1ced059e1c5834f1f4505961a7831c82971aa40a5409996f62d9404c81671c4d058e2fd81b90a4905860b0827104da36020b0ce5d1ae104960c38124813305745b2408781322f6c0438c8482b70a14196415383b205ba023c1df1cf500960c3805f1fc606ac32d865f0c4e188c012804682971a74801414188763f62000c7eb0fd20002093c49b024d04fe3ae8000827332e41368cc8824b049409c8a170aaa286a09cc5530aa22862092ca0d1416153c504412382463adc22f8eae8247116c22e8eb48223007c00b40f581ea060c64c40f5999a06ac0d78e2881df29ac5348c2b04de30e206ec111033d01ae21c847680cb0f84032402f878e00ba029c3e301b900c62018052804f0b1c0e6402385463f4200fc19d03be401200cc2d705a202da008c4c30d3e376a005c019003e002c25d8027004601ac008803106ca05040bc83f103260fb401b832d063a028c60680c501aa268c607864f07421fda06ac8bd0f96010439f40c5981a01f40c7818b1e9d028e3db881f00821cba03ec365181a29946078073874222f2018c9ff002305e40358023007a009c00c801f0016004425e84bb0b4e056c051850d01de432428f8f591eca17d40dc8329045e03141f38365006e01cc4cb834d069e096421b8031019612e483480f504fa15b403e83f90d0a04e43838c1503fa30f2039c06b01464324011803d001603bc7ac851f0bea08bc7b28019097a12ec2d18e67016e01cc092806b0146004400c90c9018a0f9c091900d004600f428f85f50652002c0778f65003e056c01380d501e216e407940d5897200dc1b2846f04fa15ac06a81390f6e010440f413993f629941d5879881ab1cfc06a872e824b01ac05180110032432406283e71ed2048a018c0310031048e1aa8ffd086d031603580a32192008c01e800b01de3d6428f85f5045e0ca47b28019003e056c0138011097a12ec19680a907e610dc727834b1c9202dc32b80d100e734d404f856c80d7008c01e806b004e006400f828302f2056c1f283e307be00dc00b8073037a1fa4409883910961cc427880210c9d01ce25d83df063a0f8c1f28017006e0edc1d980730fce206c3978827103a130c00484e7080a2f0a039c017006e303406280731f91031600b80370fe61cac10684db00be0cfc6114073981a12ec18e8073113e210439d40738986376c19c8337030e2c8a011c06b004e006400f84bb00460a0c0bc815b07ca0f7c01b8017063a01cc1db83b307760312039c3e307ca005c03981bd0fd2212c41a84e700d101ce25d83df063a0f8c1f28017006e0ed41ae80730fce206c174872e80e7005c01b8c0d024601cc40387f30e561fd4106833f0042411a039c4bb063a193c4d18072824712ec18e8017006e08fc039884101ab13c43a5407389760c7425e84cb05d21cfa011c02300e6028e03580270032007c005817902b6028c1f383eb002e015409a81bd0fd1) (q (ReplayFast.packedGroup 6 0x74005821b0292024406e892d112620cc09b84910586045408b8c79190204a46388a6308a219340d68c7d178e05e41418c7707920f941f188890d221ce444a833d06763a7208bc0910016086c06e80ef00390456005821b003a037404881cf18e603be25181f481bb05240e7800b097a039406d904d01b900fe0a48c7303961f5c423803f0e9102460e7801d001606f40488bc702ee136c072c0250016285421740dd89b605da048c1bd0a1a007428d800b13e63d940a4821b097624b4449889d112a1244163809101de0dac23c83d501ca128c39c80dd033e16a4376889b0d62177c1bf801b1d7503be005821b01de0072048c00b04360074496809101df1d8444540918016086c00e84a30e72002c10d8f65037a007428d889501ca05244498479092214340e78bc705062224048833506823652072c00b09d613b42ef889a81071ce400581bd106607d407a819306e20dbc22f8b5719550106005847121a9007601280890106002c00e8041004a039408a826d190203bc6ce4115803a01040058c731aea03be1d08f6902ed039602080db804a002c0b0408380160074239804111a6020c0c681ca8107002c00e84730106234c0208025097a0ffc20080db15a635fc6408d6f035620ec0de8f5901ca147c7428da502be1fda072c00b003a11cc25e84010866301206dc00b0b5e16b446f88db201e182c2e381ed10bd020e469801d0082020c012826b01ca072c0ee87ce803b0104012800b06ca00740bc83850706067407781c3103e063c4fc89fa803b00740bc404f81b6145407d401d86d20d94020800b070a0fa41f5838307ce11c40ce80ef065a05dc02781bd1eca147c08b8c05086616646ec801d0e05013e027819d0082148c40981cd074e021a027c19d0082068c29181cd074e144c04388268083002c10d888d009e0d94020883302f2108c1c283eb033a1ce440c8043010d010602783650016086c44681bd1eca3dfc40c804101b327fc28f40418016086c819892d05b238ac39c830108460104043404f801611cc005821b03fe24b444680831126013c06c8179022a20cc02281270bf217f42be82ef05e2064c1ad888b07d20fac1f3816f03f5064e0d38cec824f05e425d852315620fa41f687f1032613d418e832d1112130459d4115925a223400581bd1eb2146460282d90a1a22542be8e2b0c962264101873881b3020c005821b112622340ff892d093622740eb82c7037a3d640ed850d0a3e21bc08a871d0caa036208ac00b0436224c01284bd0bda3cbc2d48573044a15dc44d8a2b113228cc1ff40d99eb23d94163800b0436009c093804101b21ce43c98f351e8a1b947eb8114809f002c10d81ff125a02fc02781db03ad013e100800b0436223444884bd0802224c19884ab064a222404181ff017e092c496857f1132013c0de8f651e6a12d4080850d0e722254101c7f1008213d42728e9c809f002c10d888d112212f42008893066212ac19288890396053441981ad03e6013c2914201810607fc05f824b0016086c4968ba7045e0b540eb41ff8016086c0a48893010607740e590a5113a223425e80b1015e0cc4448858d10de12ac2bd820103fe2a74788420198fe0e846cd41ff958a117477f41dd897a02c420040838016086c04181eb03e214940ee888d10662b740a488931ace07cc74d8e7d08be35f20f9c00b043606ac63e8ced158a340a0f8c1bd0032349a0eec1eb0106077429281cc83d7002c85281e98172403c05b41dd804a002c0f4842f03d609bc7408cc1070e07720f5cd7518e614ec0ee41e9804a002c135826d1b3a35bc64081ad03bb0e9441d41cd804a002c0e6826b04da36b20edc1bd1eca3d6425a851e83af002c10d888d1066149456e804518fa33b46818ac51975073e0448024839b00940058d7d04de3a6a0e5c00b039629d46bf41cb9cf2002c53e418d804a002c1358161811a1a920a6c00b08ea009410d8a2b085e224c1358a148107002c1b4808308e1048e1e98071167d020e1b281791f7e0a141f5832d002a020c21484a501160214012408b86122d4c5a88fbb169d020e1b4836506023cfc1fc8df4804b00940d1808b0106048c1b1814d1c76015a0a6c0830116048c1b18025034606a44ff85228247020c012812302f1052e00a8171023e12945d14123831a2b840d440258106002c10d802502460d9421183010295048e005821b004a048c419414b833a20640a58dbd1fe2374a0a5c14b1cca063c615414b8312061c61e40fd833a2062012c08301fa00940a5836481b723ec19288ba804b03f406d808b004a002c25e84bb1c4a11c41fe812310aa16ac428814d0ab605e42ed83e31c81053607e884301b6009425e858509b236341388e688247044c04140fd8116020c012800b097611c41fc84c502c203f4712828302ae044e1b6817881fb002c0418365050a0cb408940db81b6022c0418025001612ec238814d07f213140b081cb06ca0a14196817702460cdc07e41cb801611c41fc8e2513e60a0c0abc839107e0c4441a414d8016020c4ad817702960d944f9884305060c9c41a414b8016022c4ad817701b6020c1b1828508460c0409181c301de06740c78e028247002c2118301038603bc0ce8ce881f720ec42183251069022e2338083804a002c10d80fb0106048c0a4808b0296360c5628e5e8297) (ReplayFast.packedGroup 6 0xf9c1b281490802053201ec0250016086c044886f0026001c0da8047004e17dc25e80410eae024c0aa82870106146444a860700a2026c0258739027a00f4286816f0fe208d43478221085e05e425d90bf1d3a1bb437780090c6605a44448f8507ce006c0c38ebb01f9020e005821b000e014402587390026009c02081790136147444688910926146444a83cf0a1a00f435a86e905c62112028c00b0436004c013851d111a01044488493011221bc2868007007a24b415f812b0ca61ad417180c711110106005821b0026009c28e888d0a3222541e78607008e022443785730a1a001c01e857d113208e4020892d00aa04dc24d82bf1ab2222413384470de61bf4359864d0daa0eb4094835908a611cc44940418016086c0238027002614740038adb13ea11c44bb8040804f002c10d808910de011c2b980130a1a001c25e889d0b1a161c30080830582024c41981b5036e05541438027009602c402887390eda223428f85ef06ae1fc43d082370e3e07447e14089808e15cc009850d000e00f4005821b01220b840448899014e403c05a889d125a12745114089808e002c10d857f01122272053c091008e004c005821b097a163c2c280a713e6145c41981c91129029e005821b111a011c00984bd0b1e1614448843d012215cc2868007007a08ac05388890182026c063cf9502f103060e08833038a05bc3f8409b8026001c005821b0a32012c44a81d50e710246023857300261434005821b012222742bf8899013602bc3b6822b0182147428c888d112a0f3c82e84e502a61fc2060c01300ae001a053c493064a0b8c35f842c8137002c10d8047012222742bf8899201e224421e80070026026c05c8057008e15cc009850d000e002c10d851d0a32223402a88950dca0f3c3f8896509ca416a04dc00b043624b40238091113a15fc44c8605201e22442b980130a1a001c01e80250462092c12382490eda21643f8809b058620cc28e8519111a22541e781508137125c09b812b0ca2193431d868903f21b62048c0470ae6004c2868007007a002c10d84bd0bc602242c280b5125a12740484089808e16040444091858e288a044c5e30026001c00584bd0112100423981af01b20d92044c007002606fc005821b08e2224c10b90568107004c00381a300ad011e0098007008e015e3668178808f002c10d8047000e0144446804b0e720f4401e8057089e3824063876d01261fc444c81d10d89015e005821b10de05e4005821b008e16fc44e82c1000e0144446804b0e720f4409e84990026147c300850d007a0fb41f4888906ca222c0a4889308f21c440a08449112202c43b540478016086c023889d180a002c10d8047113a001c0708280808f178c013c013000e029c0bc4013800e009c0238013007e02fa009c00b0436004c2fc889d004e224402b84b70af6024c704886e80af004c00585f9008e086c4468007004a04c402b80891b55015e44e8add0a1e05fc44a40138ae6002c10d8047111a009c003803d097a019444e858d007e0b4c057876d00ae417c65a817f0e721fc40098895000a143c5c38b7102be3a7202bc00b0436001c0238065113a009c448888d092600f4419805715ba0b14797871b0d6a0b8c6ac888880cb002c2fe893f0df1011e005821b004e001c25e81af06ba05243948041829a414c449403f80b60b4420640278016086c01f8833000e24fc44e8179004e223402083f100de22540f0850f051a1fc2020c00b0436009c446803f106624fc44e800700aa04c404d80b102fe0bfc3f8811d1129009e0bc800b043600fc419893f113a001c01e83e507c60f7c31a8739112a24b40208f850c5619340134041911612ec00d80211d7606ec40c403f800e068c01f80b506ed00fe0d180070016086c01f876b01620dda01fc00b043621bc15e81a3000e009425e80c1027608dc05b81310bfa22743008179007e01042398225029e224c3f8848f00ca10cc2c381cb1ab606b40d28f2f0e3e3f0c1438185008e2062032c00b00ca34640d68f1d08be36aa032ce7f035a3c22020c00b043622740d18007007e11cc4498d6715ba144444683e3112900fe57083b507d6015a00ec311111d001e0488df5000e007401f83b102f100fe048801d007e0bfc141800702f20f941f18041094a10cc7278018807f024401f80b7026600ce1788032807f00741418007012205e41f283e30762010400a8433007e09240b682f114f500fe00a84a52072006608f83c4800f024400e800702f240cc05c8f59003202dc132822f0b020192003c179012207ac00e83e3029212f429083c7209a0374048801d07ca0f8400a8149004a002c10d8083039600fc4498779115e1d240038b9a8107053406e801d07c212ec1ef831d07c60f940a4800b0436020c06d8833035a07ca041c149004a002c10d826b112a224c041888a81bb024400e83e507c200541f18149097a4294099852105de0bc416983c702da425482684a50b46047c3964091803a024485290330162256c06e8179078e0f8c29040dd8122429425e801d016202bc2c681cf02f20ecc2684091839e007404880ef01ba10bc0bc83b309aa35f2077c0910226007206ec091003a002c06e80ef02f20ecc1d881cd09a605da077c00b043603ba06ec1cf003a0094005821b190231c41368833035a062c63e4091839e)))) (q (q (ReplayFast.packedGroup 6 0x2bfa01ac1790d8600b41418025003a024c1ce800700160f8c1ef83e5006e005425c803d0c62292461a8c2500a601a40b680b9016e0bc42c08a7a805b00b40bc83df07c6001c25d810f05560abc2838034805b05e41ef83e3000e002c016810b009601247d7819d0069012e003802d02160a0c012801d02f20f7c1f180ab202e26bc3618035807a0a0c01283e5002a05c42528053170a2dbc0af8bc2805b0a0c012802d003a05e41f283df097622840498007001612f408c8213006e168c2d28581086602dc20e812f0ade065c2ef402d8506009400380b901d6119c00e80930506009400380b9017a38242bf8959065e0f041e383e302d50096003800b09760094058817907c60f7c1f2804b006a03c401686c30a0e0a8c04a402d804a02c4003804b01e603c400e817907be0f9401a83e30126002c5618023097200f4318809b019602841fc802d00ed0286047800701a602b405080830a9a0bc40b68a84813705e41ef83e5006a0f8c053404b804a05e41f283df07c602c400384bd097602d407c804b021e043415582af054e00f470d85070ade03344078020809700740bc83e507be024c003804b0136042c01b811101a1026e005804b1f5e00740498d35097612f408c809f0ade1682025c01d004a05e41ef83e3016212ec45085070092030408c8ebb0332032c07082f103be09642be90430a42022407a80c700222e4402581ab035a026a008c52106860ce477a80112095031e29087f30c5e0a32060c4bb003a05e41f183df0a0e001c1f28093021606547f380d080cf3e3c03340b5803a00940bc83e30162024c003800b054203b413f846712a60b3c29080e1078e410c2d1402582f20094065801d07be0f9400b80c1018e007c01b80b50231036640b8819103a07b453740218e6a2054010885c819b002c60a8c3d14922fd40fe8858818f030401283e5002e032c3618b0b1f89030601283e5002e0f7c1f184bb006a03043618507055a1ee2060c02501960f7c1f28035002e0f8c00e800b033a12e405385df016b0be412b40a7833a00f45fa808515350096197801d097a3eb403b83fd004a405c04e817907c60f7c1f286c31352067425c803d133901de00e8fad013e05e400e800b07c60f7c1f280350092067425c8109007a156c2ed4069823604b434b8be280930f7c1f1801d001612ec361855b1c81009600e8fad000e002c25e84bb1f0e02b408680490ade177c0bc83e307be0f940128ebb1f99009600e8fad000e02b4086800b097612f4024856f0bbe15347c3808f01260f241f183df07ca141c75d897903320bc412c827f0ae60094560845500a21fcc3fd88070fea015c3038dbf01d6125c3d94025865e0f7c1f184bb011215cc1f283c9097a0ff418f801d001601dc0d681ab01360ecc290846d0afe015c0a7802500d1015e02b8802813703d4146803b167e0d0c3f94077865e0f7c1f1808900ee012a044c4bb063e20d40008157098501de2b983e507c60f2425e83fd003a002c1d9852108da15fc03b8b79171a2e045bf8459183d01de25d84bd07fa0c7c1978645183e015c0468e43132636ca02bc7fb0e56201c3ff813d0a81012e00585fd00960a347268e370ff22e1a025d04b0a761adc59740498b420072018c03100ae218201dc28d178a3b5c3418ef4803b0a0c1ce8007001612f425d801d023604bc096817907c60f7c1f2831d007602c4057832f0eae16240ac804904aa12ec1418007003a05e41f1839d023604b41f2803b07be0c74058832f097a02bc2c4812f00161d5c0ac8049161601dc0b781df03b212e42908c590992318a024c11f002e37f47288ed91dee2f240ae86828077002c00a814b02e2047c2528b8317962e5459d81f704da012200ec283000e002c25e84bb00760bf417b801301e203e40bc84a107c60f94025801d0496033412880bf0232386c2b680370bba1b0c0cd403b8506001c01d80f102f212841f183e500ee005c00e80d1021a022200ec017023e12ec18e800701f2002c05c814b094a2f2c5ca8baf011a09b45df888911160fe400e4089850600ec0bc83e5000e03c425d83e300ee005c08f84a1001612f40688d3515d2027c2b685dd0d8626bc01e8f1518a637dc0928e8880ef0a0c0b8816f14b20be458581b280770a0c005808902f20f8c1ef83e5007602dc03b816f01230bc417c827e80ef12ec003800b097a047c00b80d101220a8404e80ed013e09fc4a9856d059e148403b4091801600d4048829f012b2ae4178827e812300d425d84b90a0e2c8c6118c1318a6057411f403b801602cc164801504fe05c4150829f0076047c25284b916450226141800b097a12ec05f82c90e7a09fc041858505f20a8414f82a305022b3c361856907be0f9401a84b902de00f431880950fd9020e005829d04fd015e0188afb0aa223a2028c25f085d012e1f2852a808f0dbc5e14041934601fc40a403d8976141c1828e12805b0ec4236402590e21fbc273887e8027002c17782f704fd001e00384cf0025001e0038025001600b4135826d1b4900b60038025001635e41378e90804f00b44364013800e0094217826b01c9001e003801300ae011c00980270bee002c10d808910de001c01284bd0a3a14640da88950c0e01043ab809302aa0a1c028809b009605e439c813d010605bc3f882350d1e088401e84e71112) (ReplayFast.packedGroup 6 0x58c12c82ed0e02177c01b8a0f154600c401480a301aa031452d4029803a0cb4014403f803a0154196800b037a17e40388935003a0d9419681bd005e12ec18e87d9007e20ec0ab8919044a336201fc01d065a064c028822700ae03d2011c00b1606001c07c80f300261a52008c02102f2001c25d804f07ce004418f8381071a01341b389428023008c01f81bd004200740bc804f07d601c40ad83e7000e004407c804d0602108c0ce80871026206c397882704c2014407380f4802306f400e800b00a606c40f783d3018e2cfc0088cd6809f008c01f81bd0042007400384bb06ca013407c80f30026014c06881ef0216027c03d8927064201c428380d700f10136011803f037a00240598021003a002c25d846d1ed20fe421984c50bf20f4c0268071126901360bc801d07de0964026403f804205e400e8007001612f425d8a311f823e54032840d00d20fac03682ed034203e40788365063a3aec0ce85df013a027c236803d0ade267c03f804110b62184435831b1029008e004802102f20074003800b0a3e148c16c85fb0866008c7e083eb06ca11b403b4023803a147c005852305b205e42fd857d000e12f425d8e2b1eb206e40ba826501a2014c2c580f901e211b404e809f06ca108c2b683e71f5e047c0188c5719ea37ec7468187014500260108179003a001c00584bb066202fc0a180091f2a0f9c1f683650046148c07f805306aa03e420a846c804705e41f683e707de3e540b8801d037a04d400e807102f20f2400380d300021fd439588070fee1ecc3ff81c70a26124c37486531ad1002601080bf04960074198800b0012008c2b98fd5174e022c84d82f100b60f4c0f7804f1926338404b8d628013092c00e833102f212ec23f83f107d207bc02a8365063a03fc038803f009601643f4873101f620d40048b3680b3007419880f5032601446b18097044e015e1cf8339114501461228ce0807f03fc25d817907d20c741f8801d0a66149416a815512aa0674014c0870101008e01080bf049608740bc8143003a0cc4003800b097a12ec014808b0a3e148c116906f216a047c01180ff1eca0994715803f00a6162c1f980a301f203c404e809f07fa15b418f846d0bba19bc1c183cb006213bc78a4023803a148c0d18179000e12ec3638fc102aa0fac036810d1d7603c40798f570046097401e8df71786314c74480591c9500fe08f801d0662078c6b18cdc8053008405f824b02860074198800b007e06f4014822d0bfa0f4c49a804f803a01c43728273051a1fa2014c01d007e06f4003800b0e7a3f5484d8ae905e20f4c03d80711a0100860bc801d000e002c09680af025e02c404a804f05f20bf4029847f01a200842df808b037a0f4c0de801d066215d40b8802909ae38da010c179003a001c00584bd097615cc2c685890bfa1bfc29181a302ea09942c5805107ce141c2ef803d004233f404381391031008625d8507003a0d94003858b0662002c01080f7097211346268c49149230d41d08360804312ec283801d06ca001c2c5833102f20f2404e809f01d60c8402b864f004203640a38c0d134601cc6f54051800e162c047801d066205e41e485a10a9a39d40b98063013a027c075866f00ae181c028813d00d62094410874310450146028800701a61cec39c87370e6a3a1c136820a80d7014400e8331027a01ac0048ddb030e370a035c179079222ac457806b114d018e00e817907e60cc400380d3001603dc23683830bbe1abc2cc83cb0536180c3398489158e04140288f2d0ba606242778ddb1161013e04a801d01620cc4003812f015e04b40bc83c901a6002c25e81ef0372013c2c685891eb617f47d681550dfe148c0478287021a0fb429983e90b4205cc1b289550a9a08440ce8599015a1abc25c8079038e353408183cb0c8e3cb430186730912185c2e9807d00c5013e003812f025a06e404a81ef003a02c419880af02f2002c2df8091005202146548ca51956326c2f283d311be0fb40274085800e04b405780b1012a07bc09781b9001616fc04880290136396470e808502b2379473a808d1c8900a6014809b0142029458781ab01d208945cb815d0fdd029642a8145106102865e78e991502381a04dc01d066205e41e987d90a760fb41f488551076210c07d8365074a15ec7734029803a0cc40bc809b07a61f641f683e906ca00a41128ce5197e06b407d409b967e34046498ccb02ba08943f740958162001c09780af025a12f406580cf012a163405081b90122026c00e83310c1d021670e80851a41026e00e817901360c341e940a1897a16340bc801d08fe147c0de83d304b2056404dcd55010a3b2204ac01d02f2002c25e84bb0eae17f41a886ff0a463d940dc826503b202a41f380370a0e04642ef84b9014d024600e8007001604bc0b1408b803a002c291851f0b7e2e9a03bc95301f101a6029801d05962004206405380160242025c01d192602ec6468c8b073e20ea024c26d02f900d63fd87f306221fd2016c08518d5009601f80b6803b05e40258283004a00b400e8035202e0294049800b09760f8c1ef83e50092141c00a84b90bb6177c2ad82f9024205b42528b1280970a0c012802d003a00d480b80a50126002c25d82ad1f8e177418e855b024205e41f2801502e212942d19043011500d601a80c9033a05e4024c02d07be)) (q (ReplayFast.packedGroup 5 0x740038fc1037a0f4c000801080070074001883b0fd219045db83a11775000e00e80430ee61fdc0028b8703562e5a000c1bd003a000c00a8171051a129439587f70002010c59f4003830206f400e800b000605c4146872b0fee000402181a90176340c0248cba800700740bc83e706ca0ccc1e48003132e158c019817b03be007c0b784eb05ee004c124819905ca096c00d81d500ce14b2008c01d001e001c7e081bd001a0f4c0048179001612ec0088171002a0f9c01b8507018612e47d7803d1ca6133c789400d801617f416d800c8023003c00e80071f8206f40048179001612ec00884a5002e0f9c01b8507010e01c409785fd07a619f40e9805f01d21cc2008c00902f2265c007801d000e3f040de8011025e00340914011837a007400585fd07a62cfc5c38b71174a2e5c5e8826d035620cc71e8083105d003e0bc801d000e002c25d851f0a46301416c9045001a003c09686ff1eca099401b85070bbe00f400840178ebe1cbc00287e6802338d42668f46801f007400581790a3e148c60290450012001c1f383eb1f8200540ba84a5001e02f48378018801f05e41f5800907ce00740038fc10a4600540ba84a50a3e002c602857d0866047c2e4814a801b002400581e8801305e400e80210012033c00683e707d20fac00b800f0a3e148c16c864a801f003c00e802102f200341f5805502b60fa41f381bd00e200441808383033a021c40f87b71026206c41387c901ea0cdc028401182f200341f58021003a01540de807102b60fa400480cb005a00ba007c179001a0f9c00483eb002e0074010805502b60fa40658007001612ec18f816707020e340ce894308da0fe472480bf0432040429180710096021c49e8814801b00240bc84bb02ca008400480cf002200741b280cb02f200347ca800f069a008c0de802f00e200b601883d3005900c60108007001617e42fe81b1045a03e405f843308d9008e00e80070016147c2918f6505b209fc13280f1006e0462006c01d06ca05e41f9806f001a008c28f852305b202a2011c01d005203d401188d511461fdc27380df01c5008e014801d065a008c01887f30f660cdc0228050806306f400e832d00621f1c1148045194a057c0254031866e139c02880450fb500a60de801d065a20ec42588350fd2139c011c19100463c041d08ef480470e9c1d28ee080230c340bc4009804205e400e80070016002400883ed07e20fa402a8365004600a4219846d01f203cc0298107054207bc13f82cf0a4a007402a84bb063a0cb409a8089006a03d2014c01d02f20fa41b2802307e2015425d83ed063a0cb4059800b097a00fc29985351562) (q (ReplayFast.packedGroup 4 0x5e400083f11f82002428c81f0800b05e400083f100120fb400a800302e21294299801d07d20d9425d831d065a1d8c3f48839106a30ec2ab84c1008d000e00e817900020fa41b2800707e23f0400483ed002a0cb40de8003000a1294005883b0af21fa2005c53b044d0016001801d000e05e400083f11f820fa41b283ed065a06f4017800d001200540f3816d0492093c00987d9004e07b45cf888c800705e400083f107da002400a8171003a001c0bc800107e23f040de83e906ca00241f68015065a129459f8bb71776000c1d08740800300240bc83c9003a001c25f84bb001e003400083ef07d60cb418e8365002e28c41e9800b1252001403a8171051a00ec0638029027e1e1c3fa88070fee204408f84490276121c3038499058a024c2d185731ec1002e00e800f001a005c1e98007146200040bc83eb06ca0fbc196800b097600ac008803900ea3ebc0b8828d158e00a467c80611d25005e000800f001200740de83af0049004625d8179000200ac004800f003a0fac1b283ef063a00444cb828d0fea1f9c11f89a30cf9004625d8179000200ac004800f001a00741f5836507de0c74196800b097a07940b8816f00de0bdc04980130492093c7ac85df0ad2267c05e8587018600f40208436800b05e41f584bb00b90006007800d0012) (ReplayFast.packedGroup 3 0x30002133c26d8ea7011a000426784db00090006000808d000d00060008008800f26b40038e16801338c42668e42800f000c26784db1d4d001677580018002407a001cf4d000305e400e80070976002400083ed07e20fa4196831d002a3f040b884a50016001400680030fe61cac3fb8043166e0cdc59a4003801a05e400083f100120fb400a801d000e3f041f48365000605c4252800b000a060c29984bb063a0cb404c84c111461cec44f804313010036005800502f200041f8800907da00540b884a5003a001c7e081f71705002e001801d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35866 : (runProg 6 (evenMask 217) (s35866,get4 s35866 0) p35866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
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
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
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
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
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
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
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
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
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
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [63] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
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
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h66 h67 h69 h75 h82 h83 h85 h89 h108 h110 h111 h116 h117
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s35866 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z4292,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨Z1317,Z5383,Z1317,Z1317⟩,⟨(R Z2135 u73 73),Z6937,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7558 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z405,Z4500,Z405,Z405⟩,⟨(R Z1515 u89 89),Z6194,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2360 48),Z7081,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3591,(R Z7666 u85 85),Z3591,Z3591⟩⟩,⟨⟨Z680,Z4698,Z680,Z680⟩,⟨(R u96 Z1655 96),(R Z6578 u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2780,Z7168,Z2780,Z2780⟩,⟨Z3866,(R Z7804 u116 116),Z3866,Z3866⟩⟩,⟨⟨Z1095,Z5144,Z1095,Z1095⟩,⟨Z1951,(R Z6811 u83 83),Z1951,Z1951⟩,⟨Z3035,(R Z7434 u89 89),Z3035,Z3035⟩,Z4118⟩⟩,⟨⟨⟨Z263,Z4342,Z263,Z263⟩,⟨Z1371,Z5658,Z1371,Z1371⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6963 u83 83),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3375,(R (R Z7587 u83 83) u89 89),Z3375,Z3375⟩⟩,⟨⟨Z501,Z4556,Z501,Z501⟩,⟨(R u96 Z1548 96),Z6342,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2457 48),(R (R Z7101 u83 83) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3656,(R Z7692 u89 89),Z3656,Z3656⟩⟩,⟨⟨Z740,Z4757,Z740,Z740⟩,⟨(R Z1763 u66 66),Z6723,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7223 u83 83),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3974⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5200,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1990,(R Z6832 u89 89),Z1990,Z1990⟩,⟨(R Z3101 u108 108),Z7473,(R Z3101 u108 108),(R Z3101 u108 108)⟩,Z4162⟩⟩,⟨⟨⟨Z309,Z4396,Z309,Z309⟩,⟨(R u32 Z1430 32),(R Z5973 u82 82),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2253 48),(R Z6989 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3439,(R Z7611 u83 83),Z3439,Z3439⟩⟩,⟨⟨Z565,Z4598,Z565,Z565⟩,⟨(R u32 Z1579 32),(R (R Z6401 u83 83) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),(R Z7117 u85 85),(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,⟨Z3733,(R (R Z7722 u89 89) u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4808,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1832,Z6745,Z1832,Z1832⟩,⟨(R Z2892 u116 116),Z7262,(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z4018⟩,⟨⟨Z1201,Z5241,Z1201,Z1201⟩,⟨(R Z2025 u111 111),Z6866,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z3156 u117 117),(R (R Z7503 u82 82) u85 85),(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z4206⟩⟩,⟨⟨⟨Z375,Z4442,Z375,Z375⟩,⟨Z1476,Z6110,Z1476,Z1476⟩,⟨Z2318,Z7030,Z2318,Z2318⟩,⟨Z3496,(R (R Z7635 u85 85) u89 89),Z3496,Z3496⟩⟩,⟨⟨(R u9 Z630 9),Z4650,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1629 32),(R (R Z6469 u85 85) u116 116),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u51 Z2638 51),Z7141,(R u51 Z2638 51),(R u51 Z2638 51)⟩,⟨Z3817,(R Z7770 u116 116),Z3817,Z3817⟩⟩,⟨⟨Z996,Z5007,Z996,Z996⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6794 u82 82) u85 85),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2989,(R Z7408 u82 82),Z2989,Z2989⟩,Z4064⟩,⟨⟨(R u96 Z1241 96),Z5288,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),(R Z6895 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3210 u110 110),(R Z7528 u82 82),(R Z3210 u110 110),(R Z3210 u110 110)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨Z160,Z4300,Z160,Z160⟩,⟨Z1329,Z5436,Z1329,Z1329⟩,⟨Z2145,(R (R Z6948 u82 82) u89 89),Z2145,Z2145⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7567 u83 83) u85 85) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4514,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1520 32),(R Z6294 u82 82),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2364 48),(R Z7085 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3614,(R (R Z7673 u85 85) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z697,Z4714,Z697,Z697⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6613,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2784 u117 117),(R (R Z7203 u82 82) u85 85),(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3875,Z7813,Z3875,Z3875⟩⟩,⟨⟨Z1102,Z5158,Z1102,Z1102⟩,⟨Z1960,(R Z6815 u83 83),Z1960,Z1960⟩,⟨(R Z3049 u115 115),(R (R Z7438 u89 89) u116 116),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4130⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4358,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1385 u11 11),Z5744,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2206,(R Z6969 u83 83),Z2206,Z2206⟩,⟨Z3388,(R Z7593 u83 83),Z3388,Z3388⟩⟩,⟨⟨(R Z508 u73 73),Z4564,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1558 96),(R (R Z6353 u82 82) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2461 48),(R Z7105 u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3670,(R Z7700 u89 89),Z3670,Z3670⟩⟩,⟨⟨Z748,Z4770,Z748,Z748⟩,⟨Z1796,Z6729,Z1796,Z1796⟩,⟨Z2841,(R Z7231 u85 85),Z2841,Z2841⟩,Z3984⟩,⟨⟨Z1154,Z5213,Z1154,Z1154⟩,⟨Z1997,(R Z6838 u89 89),Z1997,Z1997⟩,⟨Z3108,Z7482,Z3108,Z3108⟩,Z4174⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4404,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1444 96),(R Z5986 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2260 48),Z7004,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3456,(R Z7617 u83 83),Z3456,Z3456⟩⟩,⟨⟨Z591,Z4614,Z591,Z591⟩,⟨(R u96 Z1599 96),(R Z6418 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u51 (R u49 Z2576 49) 51),(R Z7123 u89 89),(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩,⟨Z3741,(R Z7728 u89 89),Z3741,Z3741⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4904,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1845,(R Z6751 u83 83),Z1845,Z1845⟩,⟨(R u113 Z2933 113),Z7275,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4030⟩,⟨⟨(R u32 Z1210 32),Z5253,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2030,(R Z6872 u116 116),Z2030,Z2030⟩,⟨Z3165,(R (R Z7509 u82 82) u85 85),Z3165,Z3165⟩,Z4216⟩⟩,⟨⟨⟨Z380,Z4458,Z380,Z380⟩,⟨Z1482,(R Z6118 u83 83),Z1482,Z1482⟩,⟨Z2340,Z7044,Z2340,Z2340⟩,⟨Z3519,(R (R Z7641 u85 85) u89 89),Z3519,Z3519⟩⟩,⟨⟨Z647,Z4662,Z647,Z647⟩,⟨(R u32 Z1639 32),(R Z6490 u85 85),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2648,(R Z7146 u116 116),Z2648,Z2648⟩,⟨Z3829,Z7775,Z3829,Z3829⟩⟩,⟨⟨Z1011,Z5066,Z1011,Z1011⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6798 u82 82),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2994,(R Z7416 u83 83),Z2994,Z2994⟩,Z4074⟩,⟨⟨(R u96 Z1247 96),Z5298,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),(R Z6903 u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3233,(R Z7539 u82 82),Z3233,Z3233⟩,Z4258⟩⟩⟩,⟨⟨⟨⟨Z187,Z4310,Z187,Z187⟩,⟨Z1352,Z5459,Z1352,Z1352⟩,⟨Z2162,(R Z6952 u82 82),Z2162,Z2162⟩,⟨Z3318,(R (R Z7571 u83 83) u85 85),Z3318,Z3318⟩⟩,⟨⟨(R u9 Z460 9),Z4530,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u32 Z1530 32),Z6315,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2405 48),(R Z7090 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3618,(R (R Z7677 u85 85) u116 116),Z3618,Z3618⟩⟩,⟨⟨Z718,Z4726,Z718,Z718⟩,⟨Z1723,(R Z6665 u116 116),Z1723,Z1723⟩,⟨Z2796,(R Z7208 u82 82),Z2796,Z2796⟩,⟨Z3879,Z7832,Z3879,Z3879⟩⟩,⟨⟨Z1119,Z5176,Z1119,Z1119⟩,⟨Z1969,(R Z6820 u85 85),Z1969,Z1969⟩,⟨Z3054,Z7453,Z3054,Z3054⟩,Z4142⟩⟩,⟨⟨⟨Z293,Z4374,Z293,Z293⟩,⟨Z1413,Z5759,Z1413,Z1413⟩,⟨(R u75 Z2230 75),(R Z6974 u85 85),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3395,(R Z7598 u83 83),Z3395,Z3395⟩⟩,⟨⟨(R u75 Z545 75),Z4574,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1570,(R Z6365 u82 82),Z1570,Z1570⟩,⟨(R u48 Z2469 48),(R Z7109 u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3677,(R Z7707 u89 89),Z3677,Z3677⟩⟩,⟨⟨(R u75 Z767 75),Z4779,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6736 u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2866,(R Z7241 u89 89),Z2866,Z2866⟩,Z3994⟩,⟨⟨Z1167,Z5224,Z1167,Z1167⟩,⟨Z2004,Z6844,Z2004,Z2004⟩,⟨Z3132,(R (R Z7491 u82 82) u83 83),Z3132,Z3132⟩,Z4188⟩⟩,⟨⟨⟨Z346,Z4414,Z346,Z346⟩,⟨(R u96 Z1451 96),Z6014,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2303,Z7018,Z2303,Z2303⟩,⟨Z3463,(R (R Z7621 u83 83) u116 116),Z3463,Z3463⟩⟩,⟨⟨(R Z617 u108 108),Z4626,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u96 Z1603 96),(R (R Z6428 u83 83) u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u51 (R u49 Z2586 49) 51),Z7128,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3760,Z7736,Z3760,Z3760⟩⟩,⟨⟨(R u51 Z943 51),Z4923,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6755,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2959,Z7284,Z2959,Z2959⟩,Z4042⟩,⟨⟨(R u32 Z1218 32),Z5263,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),Z6880,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3182,(R (R (R Z7516 u82 82) u89 89) u116 116),Z3182,Z3182⟩,Z4226⟩⟩,⟨⟨⟨Z389,Z4474,Z389,Z389⟩,⟨Z1486,(R Z6127 u89 89),Z1486,Z1486⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7069 u83 83),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3531,(R Z7648 u85 85),Z3531,Z3531⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4674,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1645 96),(R Z6506 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2750,(R Z7158 u116 116),Z2750,Z2750⟩,⟨Z3854,Z7781,Z3854,Z3854⟩⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z5071,(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨Z1931,(R Z6802 u82 82),Z1931,Z1931⟩,⟨Z2998,(R Z7424 u85 85),Z2998,Z2998⟩,Z4086⟩,⟨⟨(R u9 Z1260 9),Z5306,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u112 Z2076 112),Z6907,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3248,(R Z7548 u82 82),Z3248,Z3248⟩,Z4270⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4326,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1357 u82 82) u89 89),Z5492,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2182,(R Z6956 u82 82),Z2182,Z2182⟩,⟨Z3337,(R (R Z7580 u83 83) u89 89),Z3337,Z3337⟩⟩,⟨⟨Z475,Z4542,Z475,Z475⟩,⟨(R u32 Z1534 32),(R Z6326 u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2409 48),(R Z7097 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3635,(R Z7683 u85 85),Z3635,Z3635⟩⟩,⟨⟨(R Z723 u110 110),Z4736,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1749,(R Z6719 u85 85),Z1749,Z1749⟩,⟨Z2822,(R Z7212 u82 82),Z2822,Z2822⟩,⟨Z3883,(R Z7837 u116 116),Z3883,Z3883⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5186,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R Z1975 u110 110),(R Z6827 u85 85),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3078,Z7464,Z3078,Z3078⟩,Z4154⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4386,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1420 32),Z5895,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2243 48),(R Z6981 u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3433,(R Z7603 u83 83),Z3433,Z3433⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4584,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1575 32),(R Z6381 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2508 113),(R Z7113 u85 85),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3710,(R (R Z7718 u89 89) u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4800,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1822,Z6740,Z1822,Z1822⟩,⟨(R Z2887 u116 116),(R Z7247 u89 89),(R Z2887 u116 116),(R Z2887 u116 116)⟩,Z4006⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5232,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2010,(R Z6857 u116 116),Z2010,Z2010⟩,⟨Z3147,(R (R Z7497 u82 82) u83 83),Z3147,Z3147⟩,Z4196⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4426,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1458 96),(R Z6054 u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2312,(R Z7025 u116 116),Z2312,Z2312⟩,⟨Z3488,(R Z7628 u83 83),Z3488,Z3488⟩⟩,⟨⟨Z622,Z4638,Z622,Z622⟩,⟨(R u96 Z1607 96),(R (R Z6449 u85 85) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7135,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3764,(R Z7757 u116 116),Z3764,Z3764⟩⟩,⟨⟨Z990,Z4933,Z990,Z990⟩,⟨Z1871,Z6762,Z1871,Z1871⟩,⟨Z2979,(R (R Z7400 u82 82) u89 89),Z2979,Z2979⟩,Z4054⟩,⟨⟨(R u96 Z1232 96),Z5267,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2047 48),(R Z6888 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3193,(R Z7524 u82 82),Z3193,Z3193⟩,Z4236⟩⟩,⟨⟨⟨Z398,Z4486,Z398,Z398⟩,⟨Z1502,Z6159,Z1502,Z1502⟩,⟨(R u48 Z2350 48),Z7074,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3564,(R Z7660 u85 85),Z3564,Z3564⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4686,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1649 96),(R Z6530 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2774,Z7163,Z2774,Z2774⟩,⟨Z3861,Z7787,Z3861,Z3861⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5100,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1943,(R (R Z6807 u83 83) u89 89),Z1943,Z1943⟩,⟨Z3009,(R (R Z7428 u85 85) u116 116),Z3009,Z3009⟩,Z4102⟩,⟨⟨Z1313,Z5312,Z1313,Z1313⟩,⟨Z2110,Z6914,Z2110,Z2110⟩,⟨(R Z3258 u111 111),(R (R Z7553 u82 82) u116 116),(R Z3258 u111 111),(R Z3258 u111 111)⟩,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4294,Z141,Z141⟩,⟨Z1324,Z5385,Z1324,Z1324⟩,⟨Z2136,Z6941,Z2136,Z2136⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7560 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4502,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6209 u116 116),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2361 48),(R (R Z7082 u82 82) u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3595,(R Z7669 u85 85),Z3595,Z3595⟩⟩,⟨⟨Z692,Z4702,Z692,Z692⟩,⟨(R u96 Z1656 96),(R Z6580 u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2781 u117 117),Z7169,(R Z2781 u117 117),(R Z2781 u117 117)⟩,⟨Z3868,(R Z7806 u116 116),Z3868,Z3868⟩⟩,⟨⟨Z1096,Z5145,Z1096,Z1096⟩,⟨Z1953,(R (R Z6812 u83 83) u116 116),Z1953,Z1953⟩,⟨Z3044,(R Z7435 u89 89),Z3044,Z3044⟩,Z4122⟩⟩,⟨⟨⟨Z267,Z4346,Z267,Z267⟩,⟨Z1373,Z5720,Z1373,Z1373⟩,⟨Z2189,(R (R Z6965 u83 83) u116 116),Z2189,Z2189⟩,⟨Z3378,(R Z7589 u83 83),Z3378,Z3378⟩⟩,⟨⟨Z504,Z4558,Z504,Z504⟩,⟨(R u96 Z1549 96),Z6346,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2458 48),(R Z7102 u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3660,(R Z7696 u89 89),Z3660,Z3660⟩⟩,⟨⟨(R Z745 u11 11),Z4763,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1765,(R Z6725 u116 116),Z1765,Z1765⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7224 u83 83),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3976⟩,⟨⟨Z1148,Z5202,Z1148,Z1148⟩,⟨Z1992,(R (R Z6833 u89 89) u116 116),Z1992,Z1992⟩,⟨(R (R Z3103 u108 108) u116 116),(R Z7475 u116 116),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩,Z4164⟩⟩,⟨⟨⟨Z310,Z4398,Z310,Z310⟩,⟨(R u32 Z1431 32),(R Z5977 u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2254 48),(R Z6990 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3451,(R (R Z7612 u83 83) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R Z586 u11 11),Z4602,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u32 Z1580 32),(R (R Z6402 u83 83) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2553 113),(R Z7119 u89 89),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3735,(R Z7724 u89 89),Z3735,Z3735⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4811,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1834,Z6746,Z1834,Z1834⟩,⟨(R u113 Z2924 113),Z7265,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4020⟩,⟨⟨(R u32 Z1203 32),Z5242,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2027 u111 111),(R Z6869 u116 116),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z3157 u117 117),(R (R Z7505 u82 82) u85 85),(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z4210⟩⟩,⟨⟨⟨Z377,Z4446,Z377,Z377⟩,⟨Z1478,Z6111,Z1478,Z1478⟩,⟨Z2319,Z7032,Z2319,Z2319⟩,⟨Z3500,(R (R (R Z7637 u85 85) u89 89) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u9 Z631 9),Z4654,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1630 32),(R (R Z6470 u85 85) u116 116),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2645,Z7142,Z2645,Z2645⟩,⟨Z3826,Z7771,Z3826,Z3826⟩⟩,⟨⟨Z999,Z5058,Z999,Z999⟩,⟨Z1899,(R (R Z6795 u82 82) u89 89),Z1899,Z1899⟩,⟨Z2990,(R Z7410 u82 82),Z2990,Z2990⟩,Z4066⟩,⟨⟨(R u96 Z1242 96),Z5289,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),Z6896,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3211,(R (R Z7533 u82 82) u116 116),Z3211,Z3211⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨Z161,Z4302,Z161,Z161⟩,⟨Z1330,Z5440,Z1330,Z1330⟩,⟨Z2146,(R Z6949 u82 82),Z2146,Z2146⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7568 u83 83) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4518,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1521 32),(R Z6298 u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2402 48),(R Z7086 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3615,(R (R Z7674 u85 85) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z702,Z4716,Z702,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6630 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2785 u117 117),(R (R Z7204 u82 82) u89 89),(R Z2785 u117 117),(R Z2785 u117 117)⟩,⟨Z3876,Z7817,Z3876,Z3876⟩⟩,⟨⟨Z1105,Z5160,Z1105,Z1105⟩,⟨Z1962,(R Z6816 u83 83),Z1962,Z1962⟩,⟨(R Z3050 u115 115),(R Z7439 u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4134⟩⟩,⟨⟨⟨Z287,Z4362,Z287,Z287⟩,⟨(R u75 Z1396 75),Z5745,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R Z2212 u11 11),(R (R Z6971 u85 85) u89 89),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3392,(R Z7594 u83 83),Z3392,Z3392⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4566,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1559 96),(R (R Z6354 u82 82) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2464 48),(R Z7106 u83 83),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3671,(R Z7701 u89 89),Z3671,Z3671⟩⟩,⟨⟨(R Z749 u11 11),Z4771,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R Z1812 u115 115),Z6733,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2861,(R Z7233 u85 85),Z2861,Z2861⟩,Z3986⟩,⟨⟨Z1160,Z5214,Z1160,Z1160⟩,⟨Z1998,Z6839,Z1998,Z1998⟩,⟨Z3109,Z7484,Z3109,Z3109⟩,Z4178⟩⟩,⟨⟨⟨Z334,Z4406,Z334,Z334⟩,⟨(R u96 Z1445 96),Z5998,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),Z7005,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3458,(R (R Z7618 u83 83) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u75 Z593 75),Z4616,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u96 Z1600 96),(R Z6422 u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z7124 u89 89),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3756,(R Z7729 u89 89),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4910,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1848,(R Z6752 u85 85),Z1848,Z1848⟩,⟨(R u113 Z2936 113),Z7276,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4034⟩,⟨⟨(R u32 Z1212 32),Z5254,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2032 48),(R Z6873 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3179,(R (R Z7511 u82 82) u85 85),Z3179,Z3179⟩,Z4218⟩⟩,⟨⟨⟨Z382,Z4462,Z382,Z382⟩,⟨Z1483,(R Z6122 u85 85),Z1483,Z1483⟩,⟨Z2341,Z7049,Z2341,Z2341⟩,⟨Z3524,(R (R Z7642 u85 85) u89 89),Z3524,Z3524⟩⟩,⟨⟨Z648,Z4666,Z648,Z648⟩,⟨(R u32 Z1642 32),(R Z6494 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2734,Z7147,Z2734,Z2734⟩,⟨Z3830,(R Z7776 u116 116),Z3830,Z3830⟩⟩,⟨⟨Z1014,Z5068,Z1014,Z1014⟩,⟨Z1924,(R Z6799 u82 82),Z1924,Z1924⟩,⟨Z2995,(R Z7419 u83 83),Z2995,Z2995⟩,Z4078⟩,⟨⟨Z1250,Z5303,Z1250,Z1250⟩,⟨(R u112 Z2071 112),(R Z6904 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3234,(R Z7541 u82 82),Z3234,Z3234⟩,Z4260⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4314,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1354 u82 82) u89 89),Z5464,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2170,(R (R Z6953 u82 82) u116 116),Z2170,Z2170⟩,⟨Z3328,(R (R (R Z7572 u83 83) u85 85) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u9 Z462 9),Z4534,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨(R u32 Z1531 32),Z6318,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2406 48),(R Z7091 u82 82),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3619,(R Z7678 u85 85),Z3619,Z3619⟩⟩,⟨⟨(R Z719 u110 110),Z4730,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6714,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2797,(R (R Z7209 u82 82) u116 116),Z2797,Z2797⟩,⟨Z3880,(R Z7833 u116 116),Z3880,Z3880⟩⟩,⟨⟨Z1121,Z5183,Z1121,Z1121⟩,⟨(R Z1971 u110 110),(R Z6821 u85 85),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3066,Z7454,Z3066,Z3066⟩,Z4146⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4378,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1414 32),Z5797,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2231 75),(R Z6975 u85 85),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3397,(R (R Z7599 u83 83) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u75 Z548 75),Z4576,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1572,(R Z6370 u82 82),Z1572,Z1572⟩,⟨(R u48 Z2471 48),(R Z7110 u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3680,(R Z7708 u89 89),Z3680,Z3680⟩⟩,⟨⟨(R Z774 u111 111),Z4780,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1818,(R Z6737 u89 89),Z1818,Z1818⟩,⟨Z2869,(R (R Z7242 u89 89) u116 116),Z2869,Z2869⟩,Z3996⟩,⟨⟨Z1172,Z5227,Z1172,Z1172⟩,⟨Z2006,Z6846,Z2006,Z2006⟩,⟨Z3134,(R (R Z7494 u82 82) u83 83),Z3134,Z3134⟩,Z4190⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4416,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1452 96),Z6035,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2304,(R Z7022 u116 116),Z2304,Z2304⟩,⟨Z3464,(R Z7623 u83 83),Z3464,Z3464⟩⟩,⟨⟨Z618,Z4630,Z618,Z618⟩,⟨(R u96 Z1604 96),(R Z6429 u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u51 (R u49 Z2587 49) 51),Z7129,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,⟨Z3761,Z7737,Z3761,Z3761⟩⟩,⟨⟨(R u51 Z954 51),Z4926,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R Z1866 u108 108),(R Z6758 u116 116),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2962,Z7287,Z2962,Z2962⟩,Z4046⟩,⟨⟨(R u32 Z1219 32),Z5264,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2041 48),Z6884,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3184,(R (R Z7517 u82 82) u89 89),Z3184,Z3184⟩,Z4228⟩⟩,⟨⟨⟨Z391,Z4478,Z391,Z391⟩,⟨Z1488,Z6149,Z1488,Z1488⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7070 u85 85),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3533,(R Z7649 u85 85),Z3533,Z3533⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4678,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1646 96),(R (R Z6509 u89 89) u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2754,(R Z7159 u116 116),Z2754,Z2754⟩,⟨Z3858,(R Z7782 u116 116),Z3858,Z3858⟩⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z5072,(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨Z1934,(R Z6803 u82 82),Z1934,Z1934⟩,⟨Z2999,(R Z7425 u85 85),Z2999,Z2999⟩,Z4090⟩,⟨⟨Z1307,Z5307,Z1307,Z1307⟩,⟨Z2079,Z6909,Z2079,Z2079⟩,⟨Z3250,(R Z7549 u82 82),Z3250,Z3250⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨Z247,Z4330,Z247,Z247⟩,⟨(R (R Z1358 u82 82) u89 89),Z5506,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6957 u82 82),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3339,(R (R (R Z7582 u83 83) u89 89) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z478,Z4546,Z478,Z478⟩,⟨(R u32 Z1535 32),Z6330,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2410 48),(R Z7098 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3639,(R Z7684 u85 85),Z3639,Z3639⟩⟩,⟨⟨Z724,Z4737,Z724,Z724⟩,⟨(R Z1760 u66 66),(R Z6720 u89 89),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2823,(R Z7217 u83 83),Z2823,Z2823⟩,⟨Z3884,(R Z7838 u116 116),Z3884,Z3884⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5194,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R Z1976 u110 110),(R Z6828 u85 85),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3082,Z7466,Z3082,Z3082⟩,Z4156⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4390,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1424 32),Z5955,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2247 48),(R Z6983 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3434,(R Z7605 u83 83),Z3434,Z3434⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4586,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1576 32),(R Z6386 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2510 113),(R Z7114 u85 85),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3716,(R (R Z7719 u89 89) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4802,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1826,(R Z6742 u116 116),Z1826,Z1826⟩,⟨(R Z2888 u116 116),Z7253,(R Z2888 u116 116),(R Z2888 u116 116)⟩,Z4010⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5236,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2013,Z6859,Z2013,Z2013⟩,⟨(R Z3152 u117 117),(R (R Z7498 u82 82) u83 83),(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4198⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4430,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1463,(R Z6058 u89 89),Z1463,Z1463⟩,⟨Z2313,Z7027,Z2313,Z2313⟩,⟨Z3489,(R Z7629 u83 83),Z3489,Z3489⟩⟩,⟨⟨(R u9 Z624 9),Z4642,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1608 96),(R (R Z6450 u85 85) u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7138,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3810,Z7760,Z3810,Z3810⟩⟩,⟨⟨Z991,Z4935,Z991,Z991⟩,⟨Z1873,Z6784,Z1873,Z1873⟩,⟨Z2984,(R Z7403 u82 82),Z2984,Z2984⟩,Z4056⟩,⟨⟨(R u96 Z1235 96),Z5272,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),(R Z6889 u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3205 u110 110),(R (R Z7525 u82 82) u116 116),(R Z3205 u110 110),(R Z3205 u110 110)⟩,Z4238⟩⟩,⟨⟨⟨Z400,Z4490,Z400,Z400⟩,⟨Z1508,Z6174,Z1508,Z1508⟩,⟨(R u48 Z2351 48),(R Z7076 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3566,(R Z7662 u85 85),Z3566,Z3566⟩⟩,⟨⟨Z671,Z4690,Z671,Z671⟩,⟨(R u96 Z1650 96),Z6542,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2775,Z7164,Z2775,Z2775⟩,⟨Z3862,Z7792,Z3862,Z3862⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5104,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1946,(R Z6808 u83 83),Z1946,Z1946⟩,⟨Z3018,(R Z7429 u85 85),Z3018,Z3018⟩,Z4106⟩,⟨⟨Z1314,Z5332,Z1314,Z1314⟩,⟨(R Z2131 u73 73),(R Z6932 u82 82),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R Z3260 u111 111),(R (R Z7554 u82 82) u116 116),(R Z3260 u111 111),(R Z3260 u111 111)⟩,Z4286⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z4296,Z158,Z158⟩,⟨Z1327,Z5398,Z1327,Z1327⟩,⟨Z2141,Z6945,Z2141,Z2141⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7561 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4506,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R (R Z1518 u85 85) u89 89),Z6226,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2362 48),(R (R Z7083 u82 82) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3596,(R Z7670 u85 85),Z3596,Z3596⟩⟩,⟨⟨Z694,Z4706,Z694,Z694⟩,⟨(R u96 Z1658 96),Z6594,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2782 u117 117),Z7199,(R Z2782 u117 117),(R Z2782 u117 117)⟩,⟨Z3873,Z7808,Z3873,Z3873⟩⟩,⟨⟨Z1100,Z5146,Z1100,Z1100⟩,⟨Z1954,(R Z6813 u83 83),Z1954,Z1954⟩,⟨(R Z3046 u115 115),(R Z7436 u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4124⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4350,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1375,Z5733,Z1375,Z1375⟩,⟨Z2191,(R Z6966 u83 83),Z2191,Z2191⟩,⟨Z3380,(R Z7590 u83 83),Z3380,Z3380⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4560,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1556 96),(R (R Z6349 u82 82) u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2459 48),(R Z7103 u83 83),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3661,(R Z7697 u89 89),Z3661,Z3661⟩⟩,⟨⟨(R Z746 u11 11),Z4768,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1770,Z6726,Z1770,Z1770⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7227 u85 85) u89 89),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3978⟩,⟨⟨Z1149,Z5203,Z1149,Z1149⟩,⟨Z1993,(R Z6835 u89 89),Z1993,Z1993⟩,⟨(R (R Z3104 u108 108) u116 116),(R Z7478 u116 116),(R (R Z3104 u108 108) u116 116),(R (R Z3104 u108 108) u116 116)⟩,Z4166⟩⟩,⟨⟨⟨Z320,Z4400,Z320,Z320⟩,⟨(R u32 Z1432 32),(R Z5979 u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2255 48),(R Z6991 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3452,(R Z7614 u83 83),Z3452,Z3452⟩⟩,⟨⟨(R Z588 u11 11),Z4606,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1581 32),(R (R Z6404 u83 83) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2554 113),(R Z7120 u89 89),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3737,(R Z7726 u89 89),Z3737,Z3737⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4854,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1840,Z6749,Z1840,Z1840⟩,⟨(R u113 Z2927 113),Z7268,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4022⟩,⟨⟨(R u32 Z1206 32),Z5243,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2028 u111 111),(R Z6870 u116 116),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3158,(R (R (R Z7506 u82 82) u85 85) u116 116),Z3158,Z3158⟩,Z4212⟩⟩,⟨⟨⟨Z378,Z4450,Z378,Z378⟩,⟨Z1480,(R Z6114 u82 82),Z1480,Z1480⟩,⟨Z2338,Z7034,Z2338,Z2338⟩,⟨Z3515,(R (R Z7638 u85 85) u89 89),Z3515,Z3515⟩⟩,⟨⟨Z634,Z4658,Z634,Z634⟩,⟨(R u32 Z1631 32),(R Z6478 u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2646,Z7143,Z2646,Z2646⟩,⟨Z3827,Z7772,Z3827,Z3827⟩⟩,⟨⟨Z1001,Z5060,Z1001,Z1001⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6796 u82 82),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2991,(R (R Z7412 u83 83) u89 89),Z2991,Z2991⟩,Z4068⟩,⟨⟨(R u96 Z1244 96),Z5293,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),Z6897,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3222,(R Z7534 u82 82),Z3222,Z3222⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨Z184,Z4306,Z184,Z184⟩,⟨Z1333,Z5441,Z1333,Z1333⟩,⟨Z2156,(R Z6950 u82 82),Z2156,Z2156⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7569 u83 83) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4522,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1522 32),(R Z6302 u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2403 48),(R Z7087 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3616,(R (R Z7675 u85 85) u116 116),Z3616,Z3616⟩⟩,⟨⟨Z703,Z4718,Z703,Z703⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6646,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2787,(R Z7205 u82 82),Z2787,Z2787⟩,⟨Z3877,(R Z7819 u116 116),Z3877,Z3877⟩⟩,⟨⟨Z1112,Z5163,Z1112,Z1112⟩,⟨Z1963,(R Z6817 u83 83),Z1963,Z1963⟩,⟨(R Z3051 u115 115),(R Z7442 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4136⟩⟩,⟨⟨⟨Z288,Z4366,Z288,Z288⟩,⟨(R u75 Z1405 75),Z5746,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2214 u11 11),(R Z6972 u85 85),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3393,(R Z7595 u83 83),Z3393,Z3393⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4568,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1560 96),(R (R Z6357 u82 82) u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2466 48),(R (R Z7107 u85 85) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3672,(R Z7704 u89 89),Z3672,Z3672⟩⟩,⟨⟨(R u75 Z761 75),Z4773,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6734 u82 82),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2864,(R Z7235 u85 85),Z2864,Z2864⟩,Z3988⟩,⟨⟨Z1161,Z5217,Z1161,Z1161⟩,⟨Z2001,Z6840,Z2001,Z2001⟩,⟨Z3115,Z7485,Z3115,Z3115⟩,Z4182⟩⟩,⟨⟨⟨Z335,Z4408,Z335,Z335⟩,⟨(R u96 Z1446 96),(R Z6005 u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2295,Z7011,Z2295,Z2295⟩,⟨Z3460,(R (R Z7619 u83 83) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u75 Z594 75),Z4618,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u96 Z1601 96),(R (R Z6425 u83 83) u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z7125 u89 89),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3758,(R Z7731 u89 89),Z3758,Z3758⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4916,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1851,(R Z6753 u89 89),Z1851,Z1851⟩,⟨Z2946,(R Z7280 u116 116),Z2946,Z2946⟩,Z4036⟩,⟨⟨(R u32 Z1215 32),Z5256,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2035 48),Z6878,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3180,(R (R Z7513 u82 82) u89 89),Z3180,Z3180⟩,Z4220⟩⟩,⟨⟨⟨Z383,Z4466,Z383,Z383⟩,⟨Z1484,(R Z6123 u85 85),Z1484,Z1484⟩,⟨(R (R Z2342 u110 110) u111 111),Z7050,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3525,(R Z7645 u85 85),Z3525,Z3525⟩⟩,⟨⟨Z654,Z4668,Z654,Z654⟩,⟨(R u96 Z1643 96),(R Z6498 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2748,Z7148,Z2748,Z2748⟩,⟨Z3831,Z7777,Z3831,Z3831⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5069,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1929,(R (R Z6800 u82 82) u116 116),Z1929,Z1929⟩,⟨Z2996,(R Z7421 u83 83),Z2996,Z2996⟩,Z4080⟩,⟨⟨Z1255,Z5304,Z1255,Z1255⟩,⟨(R u112 Z2073 112),(R Z6905 u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3235,(R Z7545 u82 82),Z3235,Z3235⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4318,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5476,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2171,(R Z6954 u82 82),Z2171,Z2171⟩,⟨Z3333,(R (R Z7576 u83 83) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z471,Z4538,Z471,Z471⟩,⟨(R u32 Z1532 32),Z6322,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2407 48),(R Z7092 u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3620,(R Z7679 u85 85),Z3620,Z3620⟩⟩,⟨⟨(R Z720 u110 110),Z4732,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6717 u82 82),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2807,(R Z7210 u82 82),Z2807,Z2807⟩,⟨Z3881,(R Z7834 u116 116),Z3881,Z3881⟩⟩,⟨⟨Z1137,Z5184,Z1137,Z1137⟩,⟨(R Z1972 u110 110),(R (R Z6823 u85 85) u116 116),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3075,(R Z7455 u116 116),Z3075,Z3075⟩,Z4150⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4382,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1418 32),Z5800,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u75 Z2235 75),(R Z6977 u85 85),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3399,(R Z7600 u83 83),Z3399,Z3399⟩⟩,⟨⟨(R u75 Z557 75),Z4578,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1573 32),(R Z6373 u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2485 112),(R Z7111 u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3684,(R Z7711 u89 89),Z3684,Z3684⟩⟩,⟨⟨Z777,Z4781,Z777,Z777⟩,⟨Z1820,Z6738,Z1820,Z1820⟩,⟨Z2876,(R Z7243 u89 89),Z2876,Z2876⟩,Z3998⟩,⟨⟨Z1184,Z5230,Z1184,Z1184⟩,⟨Z2007,(R Z6850 u116 116),Z2007,Z2007⟩,⟨Z3135,(R (R (R Z7495 u82 82) u83 83) u116 116),Z3135,Z3135⟩,Z4192⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4418,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1456 96),Z6042,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2305,(R Z7023 u116 116),Z2305,Z2305⟩,⟨Z3465,(R Z7625 u83 83),Z3465,Z3465⟩⟩,⟨⟨(R u9 Z619 9),Z4634,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1605 96),(R Z6434 u83 83),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z7132,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,⟨Z3762,(R Z7754 u116 116),Z3762,Z3762⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4929,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6759,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2965,Z7288,Z2965,Z2965⟩,Z4050⟩,⟨⟨(R u32 Z1221 32),Z5265,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2044 48),Z6886,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3189,(R (R Z7520 u82 82) u89 89),Z3189,Z3189⟩,Z4230⟩⟩,⟨⟨⟨Z392,Z4482,Z392,Z392⟩,⟨Z1489,Z6154,Z1489,Z1489⟩,⟨(R Z2346 u110 110),(R Z7071 u89 89),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3540,(R Z7655 u85 85),Z3540,Z3540⟩⟩,⟨⟨(R Z667 u73 73),Z4680,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1647 96),(R Z6514 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7160 u116 116),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3859,(R Z7783 u116 116),Z3859,Z3859⟩⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z5091,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨Z1937,(R Z6804 u82 82),Z1937,Z1937⟩,⟨Z3005,(R Z7426 u85 85),Z3005,Z3005⟩,Z4094⟩,⟨⟨Z1309,Z5308,Z1309,Z1309⟩,⟨Z2083,Z6912,Z2083,Z2083⟩,⟨Z3252,(R Z7551 u82 82),Z3252,Z3252⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨Z261,Z4334,Z261,Z261⟩,⟨Z1360,Z5537,Z1360,Z1360⟩,⟨(R (R Z2184 u108 108) u110 110),(R Z6958 u82 82),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨Z3341,(R (R Z7584 u83 83) u89 89),Z3341,Z3341⟩⟩,⟨⟨Z497,Z4550,Z497,Z497⟩,⟨(R u96 Z1546 96),Z6334,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2411 48),(R Z7099 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3641,(R Z7688 u89 89),Z3641,Z3641⟩⟩,⟨⟨Z738,Z4740,Z738,Z738⟩,⟨(R Z1761 u66 66),Z6721,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2833,(R Z7220 u83 83),Z2833,Z2833⟩,⟨Z3885,Z7851,Z3885,Z3885⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5197,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1977,(R Z6829 u89 89),Z1977,Z1977⟩,⟨(R (R Z3099 u108 108) u116 116),Z7467,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩,Z4158⟩⟩,⟨⟨⟨Z300,Z4392,Z300,Z300⟩,⟨(R u32 Z1425 32),Z5958,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2248 48),(R Z6987 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3436,(R Z7607 u83 83),Z3436,Z3436⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4590,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1577 32),(R Z6389 u82 82),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2519 113),(R Z7115 u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3719,(R (R Z7720 u89 89) u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4804,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1827,Z6743,Z1827,Z1827⟩,⟨Z2890,Z7254,Z2890,Z2890⟩,Z4012⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z5237,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2019,Z6860,Z2019,Z2019⟩,⟨(R Z3153 u117 117),(R (R (R Z7501 u82 82) u85 85) u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4200⟩⟩,⟨⟨⟨Z353,Z4434,Z353,Z353⟩,⟨Z1466,Z6065,Z1466,Z1466⟩,⟨Z2314,Z7028,Z2314,Z2314⟩,⟨Z3491,(R (R Z7633 u85 85) u89 89),Z3491,Z3491⟩⟩,⟨⟨(R u9 Z625 9),Z4644,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1627 32),(R Z6458 u85 85),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u51 Z2633 51),(R Z7139 u116 116),(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3813,Z7763,Z3813,Z3813⟩⟩,⟨⟨Z992,Z4945,Z992,Z992⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6787 u116 116),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2985,(R Z7404 u82 82),Z2985,Z2985⟩,Z4058⟩,⟨⟨(R u96 Z1236 96),Z5280,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),(R Z6890 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3207 u110 110),(R Z7526 u82 82),(R Z3207 u110 110),(R Z3207 u110 110)⟩,Z4240⟩⟩,⟨⟨⟨Z403,Z4494,Z403,Z403⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6177 u82 82),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2352 48),Z7078,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3572,(R Z7663 u85 85),Z3572,Z3572⟩⟩,⟨⟨Z676,Z4694,Z676,Z676⟩,⟨(R u96 Z1652 96),Z6549,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2776,Z7166,Z2776,Z2776⟩,⟨Z3863,Z7799,Z3863,Z3863⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5140,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1948,(R Z6809 u83 83),Z1948,Z1948⟩,⟨Z3031,(R Z7430 u85 85),Z3031,Z3031⟩,Z4110⟩,⟨⟨Z1315,Z5368,Z1315,Z1315⟩,⟨(R Z2133 u73 73),(R Z6934 u85 85),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R Z3261 u111 111),(R (R Z7555 u82 82) u116 116),(R Z3261 u111 111),(R Z3261 u111 111)⟩,Z4288⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z4298,Z159,Z159⟩,⟨Z1328,Z5432,Z1328,Z1328⟩,⟨Z2144,(R (R Z6946 u82 82) u83 83),Z2144,Z2144⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7562 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4510,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨Z1519,(R Z6293 u82 82),Z1519,Z1519⟩,⟨(R u48 Z2363 48),(R (R Z7084 u82 82) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3613,(R Z7672 u85 85),Z3613,Z3613⟩⟩,⟨⟨Z695,Z4710,Z695,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6606 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2783 u117 117),(R (R Z7202 u82 82) u83 83),(R Z2783 u117 117),(R Z2783 u117 117)⟩,⟨Z3874,Z7809,Z3874,Z3874⟩⟩,⟨⟨Z1101,Z5147,Z1101,Z1101⟩,⟨Z1956,(R Z6814 u83 83),Z1956,Z1956⟩,⟨(R Z3047 u115 115),(R Z7437 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4126⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4354,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1383 u11 11),Z5743,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2203,(R Z6967 u83 83),Z2203,Z2203⟩,⟨Z3384,(R (R Z7591 u83 83) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4562,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1557 96),(R (R Z6350 u82 82) u83 83),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2460 48),(R Z7104 u83 83),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3668,(R (R Z7699 u89 89) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R Z747 u11 11),Z4769,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u51 Z1773 51),Z6727,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨Z2840,(R Z7228 u85 85),Z2840,Z2840⟩,Z3982⟩,⟨⟨Z1151,Z5211,Z1151,Z1151⟩,⟨Z1996,(R Z6836 u89 89),Z1996,Z1996⟩,⟨Z3105,Z7480,Z3105,Z3105⟩,Z4170⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4402,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1440 96),(R Z5982 u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2259 48),Z6996,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3455,(R Z7615 u83 83),Z3455,Z3455⟩⟩,⟨⟨(R Z590 u11 11),Z4610,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1582 32),(R Z6416 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2556 113),(R (R Z7122 u89 89) u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3739,(R Z7727 u89 89),Z3739,Z3739⟩⟩,⟨⟨Z894,Z4861,Z894,Z894⟩,⟨Z1843,(R Z6750 u82 82),Z1843,Z1843⟩,⟨(R u113 Z2930 113),Z7274,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4026⟩,⟨⟨(R u32 Z1209 32),Z5245,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2029 u111 111),(R Z6871 u116 116),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3163,(R (R Z7508 u82 82) u85 85),Z3163,Z3163⟩,Z4214⟩⟩,⟨⟨⟨Z379,Z4454,Z379,Z379⟩,⟨Z1481,(R Z6115 u82 82),Z1481,Z1481⟩,⟨Z2339,(R Z7042 u89 89),Z2339,Z2339⟩,⟨Z3517,(R (R Z7639 u85 85) u89 89),Z3517,Z3517⟩⟩,⟨⟨(R u9 Z637 9),Z4660,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1634 32),(R Z6481 u85 85),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2647,Z7145,Z2647,Z2647⟩,⟨Z3828,Z7774,Z3828,Z3828⟩⟩,⟨⟨Z1005,Z5062,Z1005,Z1005⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6797 u82 82),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2993,(R Z7415 u83 83),Z2993,Z2993⟩,Z4070⟩,⟨⟨(R u96 Z1245 96),Z5296,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),Z6899,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3232,(R Z7536 u82 82),Z3232,Z3232⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨Z185,Z4308,Z185,Z185⟩,⟨Z1349,Z5455,Z1349,Z1349⟩,⟨Z2159,(R Z6951 u82 82),Z2159,Z2159⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7570 u83 83) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z459,Z4526,Z459,Z459⟩,⟨(R u32 Z1523 32),(R Z6306 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2404 48),(R (R Z7089 u82 82) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3617,(R (R Z7676 u85 85) u116 116),Z3617,Z3617⟩⟩,⟨⟨Z705,Z4722,Z705,Z705⟩,⟨Z1712,(R Z6660 u116 116),Z1712,Z1712⟩,⟨Z2795,(R Z7206 u82 82),Z2795,Z2795⟩,⟨Z3878,(R Z7820 u116 116),Z3878,Z3878⟩⟩,⟨⟨Z1114,Z5173,Z1114,Z1114⟩,⟨Z1966,(R (R Z6818 u85 85) u89 89),Z1966,Z1966⟩,⟨Z3052,(R Z7443 u89 89),Z3052,Z3052⟩,Z4138⟩⟩,⟨⟨⟨Z289,Z4370,Z289,Z289⟩,⟨(R (R Z1408 u83 83) u89 89),Z5757,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2229,(R Z6973 u85 85),Z2229,Z2229⟩,⟨Z3394,(R Z7597 u83 83),Z3394,Z3394⟩⟩,⟨⟨(R u75 Z544 75),Z4570,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1561 96),(R (R Z6358 u82 82) u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2467 48),(R Z7108 u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3675,(R Z7705 u89 89),Z3675,Z3675⟩⟩,⟨⟨(R u75 Z762 75),Z4776,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6735 u83 83),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2865,(R Z7238 u89 89),Z2865,Z2865⟩,Z3990⟩,⟨⟨Z1164,Z5222,Z1164,Z1164⟩,⟨Z2002,(R Z6842 u116 116),Z2002,Z2002⟩,⟨Z3121,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3121,Z3121⟩,Z4186⟩⟩,⟨⟨⟨Z336,Z4410,Z336,Z336⟩,⟨(R u96 Z1450 96),(R Z6007 u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2302,Z7017,Z2302,Z2302⟩,⟨Z3462,(R (R Z7620 u83 83) u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u75 Z599 75),Z4622,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1602 96),(R (R Z6426 u83 83) u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z7127 u89 89),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3759,(R Z7735 u116 116),Z3759,Z3759⟩⟩,⟨⟨Z941,Z4922,Z941,Z941⟩,⟨Z1857,Z6754,Z1857,Z1857⟩,⟨Z2958,Z7283,Z2958,Z2958⟩,Z4038⟩,⟨⟨(R u32 Z1216 32),Z5260,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2038 48),Z6879,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3181,(R (R Z7515 u82 82) u89 89),Z3181,Z3181⟩,Z4222⟩⟩,⟨⟨⟨Z386,Z4470,Z386,Z386⟩,⟨Z1485,(R Z6126 u89 89),Z1485,Z1485⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z7068 u82 82),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3528,(R Z7647 u85 85),Z3528,Z3528⟩⟩,⟨⟨Z660,Z4670,Z660,Z660⟩,⟨(R u96 Z1644 96),(R Z6502 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2749,Z7154,Z2749,Z2749⟩,⟨Z3832,Z7778,Z3832,Z3832⟩⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z5070,(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨Z1930,(R Z6801 u82 82),Z1930,Z1930⟩,⟨Z2997,(R Z7422 u83 83),Z2997,Z2997⟩,Z4082⟩,⟨⟨(R u9 Z1257 9),Z5305,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u112 Z2074 112),(R Z6906 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3236,(R (R Z7546 u82 82) u116 116),Z3236,Z3236⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4322,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1356 u89 89),Z5491,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2172,(R Z6955 u82 82),Z2172,Z2172⟩,⟨Z3335,(R (R Z7579 u83 83) u89 89),Z3335,Z3335⟩⟩,⟨⟨Z472,Z4540,Z472,Z472⟩,⟨(R u32 Z1533 32),Z6324,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2408 48),(R (R Z7096 u83 83) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3632,(R Z7681 u85 85),Z3632,Z3632⟩⟩,⟨⟨(R Z721 u110 110),Z4734,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6718 u83 83),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2821,(R Z7211 u82 82),Z2821,Z2821⟩,⟨Z3882,(R Z7835 u116 116),Z3882,Z3882⟩⟩,⟨⟨Z1141,Z5185,Z1141,Z1141⟩,⟨(R Z1974 u110 110),(R Z6825 u85 85),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3077,Z7460,Z3077,Z3077⟩,Z4152⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4384,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1419 32),Z5879,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6978 u85 85),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3432,(R Z7601 u83 83),Z3432,Z3432⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4582,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1574 32),(R (R Z6377 u82 82) u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 (R (R (R Z2487 u108 108) u110 110) u111 111) 112),(R (R Z7112 u85 85) u116 116),(R u112 (R (R (R Z2487 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2487 u108 108) u110 110) u111 111) 112)⟩,⟨Z3708,(R Z7717 u89 89),Z3708,Z3708⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4782,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1821,Z6739,Z1821,Z1821⟩,⟨Z2882,(R Z7245 u89 89),Z2882,Z2882⟩,Z4002⟩,⟨⟨Z1194,Z5231,Z1194,Z1194⟩,⟨Z2009,Z6852,Z2009,Z2009⟩,⟨Z3141,(R (R Z7496 u82 82) u83 83),Z3141,Z3141⟩,Z4194⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4422,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1457 96),(R Z6045 u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2311,(R Z7024 u116 116),Z2311,Z2311⟩,⟨Z3467,(R Z7627 u83 83),Z3467,Z3467⟩⟩,⟨⟨Z621,Z4636,Z621,Z621⟩,⟨(R u96 Z1606 96),(R Z6436 u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7133,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3763,(R Z7755 u116 116),Z3763,Z3763⟩⟩,⟨⟨Z989,Z4932,Z989,Z989⟩,⟨(R (R Z1870 u108 108) u116 116),Z6761,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2978,(R (R Z7399 u82 82) u85 85),Z2978,Z2978⟩,Z4052⟩,⟨⟨(R u96 Z1229 96),Z5266,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2045 48),(R Z6887 u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3191,(R (R Z7521 u82 82) u89 89),Z3191,Z3191⟩,Z4234⟩⟩,⟨⟨⟨Z395,Z4484,Z395,Z395⟩,⟨Z1490,Z6155,Z1490,Z1490⟩,⟨(R u48 Z2349 48),Z7073,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3563,(R Z7659 u85 85),Z3563,Z3563⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4682,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1648 96),(R Z6526 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7161 u116 116),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3860,(R Z7785 u116 116),Z3860,Z3860⟩⟩,⟨⟨Z1044,Z5093,Z1044,Z1044⟩,⟨Z1941,(R Z6805 u82 82),Z1941,Z1941⟩,⟨Z3006,(R Z7427 u85 85),Z3006,Z3006⟩,Z4098⟩,⟨⟨Z1312,Z5310,Z1312,Z1312⟩,⟨Z2084,Z6913,Z2084,Z2084⟩,⟨Z3255,(R (R Z7552 u82 82) u116 116),Z3255,Z3255⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨Z262,Z4338,Z262,Z262⟩,⟨Z1362,Z5603,Z1362,Z1362⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6961 u83 83),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3372,(R (R Z7586 u83 83) u89 89),Z3372,Z3372⟩⟩,⟨⟨Z498,Z4554,Z498,Z498⟩,⟨(R u96 Z1547 96),Z6338,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2456 48),(R Z7100 u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3654,(R (R Z7691 u89 89) u116 116),Z3654,Z3654⟩⟩,⟨⟨Z739,Z4753,Z739,Z739⟩,⟨(R Z1762 u66 66),Z6722,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7221 u83 83) u116 116),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3886⟩,⟨⟨(R Z1145 u85 85),Z5198,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1989,(R Z6830 u89 89),Z1989,Z1989⟩,⟨(R Z3100 u116 116),Z7472,(R Z3100 u116 116),(R Z3100 u116 116)⟩,Z4160⟩⟩,⟨⟨⟨Z308,Z4394,Z308,Z308⟩,⟨(R u32 Z1426 32),Z5963,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2249 48),(R Z6988 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3437,(R Z7608 u83 83),Z3437,Z3437⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4594,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1578 32),(R Z6397 u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2520 113),(R Z7116 u85 85),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3721,(R (R Z7721 u89 89) u116 116),Z3721,Z3721⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4806,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1828,Z6744,Z1828,Z1828⟩,⟨(R Z2891 u116 116),Z7258,(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z4014⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z5239,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2022,(R Z6863 u116 116),Z2022,Z2022⟩,⟨(R Z3155 u117 117),(R (R Z7502 u82 82) u85 85),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4202⟩⟩,⟨⟨⟨Z354,Z4438,Z354,Z354⟩,⟨Z1471,Z6081,Z1471,Z1471⟩,⟨Z2315,Z7029,Z2315,Z2315⟩,⟨Z3495,(R (R Z7634 u85 85) u89 89),Z3495,Z3495⟩⟩,⟨⟨Z628,Z4646,Z628,Z628⟩,⟨(R u32 Z1628 32),(R Z6465 u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u51 Z2635 51),Z7140,(R u51 Z2635 51),(R u51 Z2635 51)⟩,⟨Z3816,Z7769,Z3816,Z3816⟩⟩,⟨⟨Z993,Z4957,Z993,Z993⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z6793 u82 82) u83 83),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2988,(R Z7406 u82 82),Z2988,Z2988⟩,Z4062⟩,⟨⟨(R u96 Z1238 96),Z5287,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),Z6892,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3208 u110 110),(R Z7527 u82 82),(R Z3208 u110 110),(R Z3208 u110 110)⟩,Z4242⟩⟩,⟨⟨⟨Z404,Z4498,Z404,Z404⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6185 u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2359 48),Z7080,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3589,(R Z7665 u85 85),Z3589,Z3589⟩⟩,⟨⟨Z678,Z4696,Z678,Z678⟩,⟨(R u96 Z1653 96),Z6574,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2777,Z7167,Z2777,Z2777⟩,⟨Z3864,Z7801,Z3864,Z3864⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5143,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1950,(R Z6810 u83 83),Z1950,Z1950⟩,⟨Z3032,(R Z7433 u85 85),Z3032,Z3032⟩,Z4114⟩,⟨⟨Z1316,Z5379,Z1316,Z1316⟩,⟨(R Z2134 u73 73),(R Z6935 u89 89),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R Z3262 u111 111),(R Z7557 u82 82),(R Z3262 u111 111),(R Z3262 u111 111)⟩,Z4290⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35866 ok35866)
