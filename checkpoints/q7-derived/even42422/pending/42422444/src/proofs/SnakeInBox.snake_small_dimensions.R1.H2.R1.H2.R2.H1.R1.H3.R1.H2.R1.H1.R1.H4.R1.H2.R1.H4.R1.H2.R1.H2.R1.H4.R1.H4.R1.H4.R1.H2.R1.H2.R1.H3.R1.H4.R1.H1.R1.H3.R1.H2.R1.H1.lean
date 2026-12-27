import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s29069 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 1035923583082487942) (lf 9371729710346070769708) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128107132035209) (lf 1107970178647597082) (lf 128107132035209) (lf 128107132035209)) (node (lf 137454927306954) (lf 7453367401470543560740) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 112709673787531) (lf 1135039060579942512) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403519221927) (lf 9371927869829187059758) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436448841) (lf 1044946175029739594) (lf 5436448841) (lf 5436448841)) (node (lf 139104664461493) (lf 130855440597066) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 679963) (lf 8855419023669752184856) (lf 679963) (lf 679963)) (node (lf 1564855) (lf 9372026963314640552008) (lf 1564855) (lf 1564855)) (node (lf 14564368585) (lf 5682236762817187397644) (lf 14564368585) (lf 14564368585)) (lf 1144052860663316666)) (node (node (lf 981886983952621706) (lf 9150485867354883948574) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8523341855) (lf 945830697196208136) (lf 8523341855) (lf 8523341855)) (node (lf 14966972575) (lf 137448483930126) (lf 14966972575) (lf 14966972575)) (lf 3490077))) (node (node (node (lf 13221798021) (lf 3195245) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824421) (lf 9298086849239174463532) (lf 97318121824421) (lf 97318121824421)) (node (lf 129207314784459) (lf 1157552658589745188) (lf 129207314784459) (lf 129207314784459)) (node (lf 1648386740299874350) (lf 9076707901557701165092) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1171471) (lf 6862900443329807499280) (lf 1171471) (lf 1171471)) (node (lf 3288670225) (lf 9372026952319524274228) (lf 3288670225) (lf 3288670225)) (node (lf 50033618231379) (lf 1157562558757945448) (lf 50033618231379) (lf 50033618231379)) (node (lf 69826975031351) (lf 135256305746036) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 116560313417860) (lf 6862972507520915324956) (lf 116560313417860) (lf 116560313417860)) (node (lf 8120639513) (lf 9372081008709192351820) (lf 8120639513) (lf 8120639513)) (node (lf 121510733373595) (lf 8560027917512914272268) (lf 121510733373595) (lf 121510733373595)) (lf 115457138711704186634616894)) (node (node (lf 10551960982613844549646) (lf 7527046293573482151976) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1564861) (lf 1157536164304470028) (lf 1564861) (lf 1564861)) (node (lf 1777825) (lf 9076870019049658892302) (lf 1777825) (lf 1777825)) (lf 3457321))) (node (node (node (lf 92919001325703) (lf 3211639) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118009301034107016) (lf 7379517380278345973806) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5167947789) (lf 1157555957258895398) (lf 5167947789) (lf 5167947789)) (node (lf 1974385) (lf 134151559610406) (lf 1974385) (lf 1974385))) (node (node (lf 113811198697607) (lf 9371720687753653223440) (lf 113811198697607) (lf 113811198697607)) (node (lf 12483739828) (lf 8043699252721969889338) (lf 12483739828) (lf 12483739828)) (node (lf 14564368595) (lf 8559928836122088685576) (lf 14564368595) (lf 14564368595)) (node (lf 66528440393833) (lf 9224471046013926146158) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1253401) (lf 8855401011470265925660) (lf 1253401) (lf 1253401)) (node (lf 12685107355) (lf 9372062999808240975958) (lf 12685107355) (lf 12685107355)) (node (lf 9224371956382669815962) (lf 137448349712396) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105597)) (node (node (lf 1351717) (lf 8855274917277769089064) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 882794047180668942) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 7748380193164053757978) (lf 16443547813) (lf 16443547813)) (lf 3350935))) (node (node (node (lf 10403029131) (lf 3416479) (lf 10403029131) (lf 10403029131)) (node (lf 846773498580074636) (lf 9298077843139431333934) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405666967755) (lf 1157562556342026308) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727597867123) (lf 127556503011396) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 82209907429036952849072140) (lf 9371864802941729341456) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16443154597) (lf 9372026955618059157562) (lf 16443154597) (lf 16443154597)) (node (lf 14564384979) (lf 111059801817096) (lf 14564384979) (lf 14564384979)) (lf 68727731871803)) (node (node (lf 3959676955) (lf 6715398556030482104350) (lf 3959676955) (lf 3959676955)) (node (lf 12685107381) (lf 1157502079175065608) (lf 12685107381) (lf 12685107381)) (node (lf 14832738461) (lf 9002749776382260445198) (lf 14832738461) (lf 14832738461)) (lf 3293453)) (node (node (lf 1026915284316102788) (lf 9150548923247225389096) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8412670172896167502018) (lf 747682203089248282) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1621361844068098088) (lf 137449289236506) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 8043618180232095678508) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874296242312) (lf 747687708901818404) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8389238829) (lf 9224254832549881741348) (lf 8389238829) (lf 8389238829))) (node (node (lf 112709673787525) (lf 6420151563962208682000) (lf 112709673787525) (lf 112709673787525)) (node (lf 131404458745999) (lf 9298276001523035996206) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436416017) (lf 1107996569813041226) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982748852) (lf 127557442535506) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14295474329) (lf 6715326497336932417564) (lf 14295474329) (lf 14295474329)) (node (lf 2023607) (lf 8043708269816829296716) (lf 2023607) (lf 2023607)) (node (lf 1794139) (lf 7748272099076415275020) (lf 1794139) (lf 1794139)) (lf 8389615733)) (node (node (lf 85837127663781805736280076) (lf 8855364983772758523934) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325179) (lf 1157560353292206088) (lf 17114325179) (lf 17114325179)) (node (lf 729121) (lf 9002920913168100835342) (lf 729121) (lf 729121)) (lf 3195173))) (node (node (node (lf 1171591) (lf 3211631) (lf 1171591) (lf 1171591)) (node (lf 128104984289447) (lf 8855419034664868462636) (lf 128104984289447) (lf 128104984289447)) (node (lf 129207314768011) (lf 1125990077601628196) (lf 129207314768011) (lf 129207314768011)) (node (lf 132507191861423) (lf 9224416962136467374116) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 43433863667727) (lf 8043492064049366286352) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702697) (lf 8855337975369133785142) (lf 11879702697) (lf 11879702697)) (node (lf 12470512453668972429395) (lf 1157562559160598638) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 13798732086116386258998) (lf 9002956974950468698186) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 12282175623) (lf 8855220867485170778140) (lf 12282175623) (lf 12282175623)) (node (lf 16711622839) (lf 9150666037728258162766) (lf 16711622839) (lf 16711622839)) (node (lf 138003676356811) (lf 7748380185467472363532) (lf 138003676356811) (lf 138003676356811)) (lf 140204578824415)) (node (node (lf 12819095695) (lf 6715398561528040243240) (lf 12819095695) (lf 12819095695)) (node (lf 2105535) (lf 1071945231396356108) (lf 2105535) (lf 2105535)) (node (lf 2900082) (lf 7231862351899992031258) (lf 2900082) (lf 2900082)) (lf 3195179))) (node (node (node (lf 110510650499205) (lf 3408249) (lf 110510650499205) (lf 110510650499205)) (node (lf 19998818348) (lf 9150404811357684154414) (lf 19998818348) (lf 19998818348)) (node (lf 112713566560397) (lf 1157562554328760358) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192074449) (lf 9076707902657212792870) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7600842263877932630150) (lf 7600842263873569800208) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482805) (lf 8855364999165921312826) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 7748326140072920563720) (lf 14295916741) (lf 14295916741)) (lf 113643749955258445145505848)) (node (node (lf 1253513) (lf 9371927859933582409756) (lf 1253513) (lf 1253513)) (node (lf 16845889723) (lf 9372026973210245202010) (lf 16845889723) (lf 16845889723)) (node (lf 8389369941) (lf 9003056020057410568204) (lf 8389369941) (lf 8389369941)) (lf 3219847)) (node (node (lf 160532187643941) (lf 7527172394363048755240) (lf 160532187643941) (lf 160532187643941)) (node (lf 46734412161093) (lf 1157536164438687758) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 107762474844186) (lf 16577798375) (lf 16577798375)) (lf 3473729))) (node (node (node (lf 13624369291) (lf 3383707) (lf 13624369291) (lf 13624369291)) (node (lf 103365704188044) (lf 8855364992568851546158) (lf 103365704188044) (lf 103365704188044)) (node (lf 122609439694991) (lf 14094180434) (lf 122609439694991) (lf 122609439694991)) (node (lf 64329148440629) (lf 137452107808836) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 97316511015053) (lf 9372080975723843518480) (lf 97316511015053) (lf 97316511015053)) (node (lf 12685058213) (lf 9150503904843137646664) (lf 12685058213) (lf 12685058213)) (node (lf 1108007568621101266) (lf 134149546344456) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 13946306041455445950522)) (node (node (lf 87421711769739) (lf 8855220868584682405918) (lf 87421711769739) (lf 87421711769739)) (node (lf 12685058221) (lf 1157509775756574728) (lf 12685058221) (lf 12685058221)) (node (lf 6376087583) (lf 107761669537806) (lf 6376087583) (lf 6376087583)) (lf 3440913)) (node (node (lf 30239724216359) (lf 9372026945722454507560) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172895966150788) (lf 10805788698) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474212521) (lf 9076743924857162055706) (lf 128108474212521) (lf 128108474212521)) (lf 3195219)))) (node (node (node (node (lf 1122437) (lf 3228003) (lf 1122437) (lf 1122437)) (node (lf 26940786663433) (lf 9298059827641410191404) (lf 26940786663433) (lf 26940786663433)) (node (lf 50033081294923) (lf 11006148641) (lf 50033081294923) (lf 50033081294923)) (node (lf 200119438377004) (lf 130852890460196) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 112711552835717) (lf 6715317483540607893520) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071961176731410574) (lf 8043618184630142189620) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948559) (lf 1157552661676752978) (lf 16174948559) (lf 16174948559)) (node (lf 9298276040562678857908) (lf 137453047332946) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12147990661) (lf 9297870667660967264284) (lf 12147990661) (lf 12147990661)) (node (lf 3825655849) (lf 8855401037858544992332) (lf 3825655849) (lf 3825655849)) (node (lf 67626072694859) (lf 6125012663782550487052) (lf 67626072694859) (lf 67626072694859)) (lf 114852675792889672658288700)) (node (node (lf 103914386186381) (lf 9298140884738121613342) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819226783) (lf 1157509776025010188) (lf 12819226783) (lf 12819226783)) (node (lf 2105567) (lf 9002956941965119864846) (lf 2105567) (lf 2105567)) (lf 3326245))) (node (node (node (lf 22541666230281) (lf 3342703) (lf 22541666230281) (lf 22541666230281)) (node (lf 128105521160357) (lf 9150666019036560490540) (lf 128105521160357) (lf 128105521160357)) (node (lf 8634058123378647646346) (lf 11141390374) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407143362735) (lf 8781532975879558823974) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 87420906365067) (lf 9150341744470226436112) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879686289) (lf 9371900852629469298742) (lf 11879686289) (lf 11879686289)) (node (lf 119861130453186) (lf 5239505895649074839560) (lf 119861130453186) (lf 119861130453186)) (node (lf 140204310192311) (lf 9224416983027188301898) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14429708423) (lf 8043618171436002656284) (lf 14429708423) (lf 14429708423)) (node (lf 12416524441) (lf 9372081009808703979598) (lf 12416524441) (lf 12416524441)) (node (lf 120410684874907) (lf 8560172032700990390284) (lf 120410684874907) (lf 120410684874907)) (lf 9445881521099197104318)) (node (node (lf 270367) (lf 9150368779262130241576) (lf 270367) (lf 270367)) (node (lf 2105533) (lf 1157560353560641548) (lf 2105533) (lf 2105533)) (node (lf 1925351) (lf 8560027925209495666714) (lf 1925351) (lf 1925351)) (lf 3326251))) (node (node (node (lf 110512261243017) (lf 3506553) (lf 110512261243017) (lf 110512261243017)) (node (lf 401453) (lf 8855274920576303972398) (lf 401453) (lf 401453)) (node (lf 990906280989769924) (lf 1157540566109143108) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1153054011328954544) (lf 9224317884044176670758) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1187857) (lf 7527091316375616405520) (lf 1187857) (lf 1187857)) (node (lf 11363716799950966136868) (lf 8855392020763685584954) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134705007206597) (lf 9224065665972369047560) (lf 134705007206597) (lf 134705007206597)) (lf 9445854497302006923448)) (node (node (lf 119309428007049) (lf 9372080982320913285148) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094124085) (lf 9372063014101892137072) (lf 4094124085) (lf 4094124085)) (node (lf 8389369885) (lf 6125012664882062114830) (lf 8389369885) (lf 8389369885)) (lf 3416479)) (node (node (lf 125905692598437) (lf 9298059825442386935848) (lf 125905692598437) (lf 125905692598437)) (node (lf 178126521466949) (lf 1157555955648282638) (lf 178126521466949) (lf 178126521466949)) (node (lf 16577781927) (lf 9002893898167406329882) (lf 16577781927) (lf 16577781927)) (lf 3178821))) (node (node (node (lf 42333143965709) (lf 900827139132686376) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449485359) (lf 8855392014166615818286) (lf 7449485359) (lf 7449485359)) (node (lf 999913480378728590) (lf 17248878696) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 68727329169461) (lf 9076743947946906239044) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114910844559503) (lf 6862900447727854010392) (lf 114910844559503) (lf 114910844559503)) (node (lf 65425170161703) (lf 9150512912042392404040) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973385241) (lf 9002920909869565952008) (lf 5973385241) (lf 5973385241)) (lf 140204713140443)) (node (node (lf 120409073885339) (lf 7379535385880762466334) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091037) (lf 9127075848) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 9002893891570336563214) (lf 8523603999) (lf 8523603999)) (lf 3408153)) (node (node (lf 161631833538599) (lf 6715398563727063498796) (lf 161631833538599) (lf 161631833538599)) (node (lf 57729259970569) (lf 1157536165243994138) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579048063176) (lf 9076843004048964386842) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391829)))) (node (node (node (node (lf 11074117765) (lf 3178857) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 9150503889449974857772) (lf 57727112224777) (lf 57727112224777)) (node (lf 181425459019851) (lf 909817295487451172) (lf 181425459019851) (lf 181425459019851)) (node (lf 62129856700463) (lf 7748542328248197529636) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7527046280383705464964) (lf 8043483056850111528976) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719401) (lf 8855364995867386429492) (lf 3288719401) (lf 3288719401)) (node (lf 14027432081) (lf 1157562557281550418) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511223) (lf 137454523727976) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 98966516727940) (lf 6862963500321660567580) (lf 98966516727940) (lf 98966516727940)) (node (lf 3825639449) (lf 9298239989218691383372) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357961242) (lf 9002704739286475030540) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1153060609204125884)) (node (node (lf 34636696870927) (lf 9372026940224896368670) (lf 34636696870927) (lf 34636696870927)) (node (lf 516145) (lf 882794047046451212) (lf 516145) (lf 516145)) (node (lf 2105565) (lf 9003056021156922195982) (lf 2105565) (lf 2105565)) (lf 3260711))) (node (node (node (lf 1188972293469110281) (lf 3506545) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 8560118009301034123428) (lf 9372062976718496792620) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5167996997) (lf 945847192018108454) (lf 5167996997) (lf 5167996997)) (node (lf 8855513644349823500462) (lf 111061815083046) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 96217938911371) (lf 7527046280379342618640) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174686353) (lf 9372080996614564446262) (lf 16174686353) (lf 16174686353)) (node (lf 64327672045637) (lf 8781280757807751200776) (lf 64327672045637) (lf 64327672045637)) (node (lf 1144050661371592886) (lf 9076897078030818508882) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 117658348617862) (lf 9371783744745506291740) (lf 117658348617862) (lf 117658348617862)) (node (lf 8254906427) (lf 9372081013107238862932) (lf 8254906427) (lf 8254906427)) (node (lf 8191345281055680184474) (lf 127552744914956) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1056893)) (node (node (lf 1319071) (lf 9150404808059149271080) (lf 1319071) (lf 1319071)) (node (lf 1450145) (lf 738678859104550926) (lf 1450145) (lf 1450145)) (node (lf 16443580645) (lf 9224110711864247484442) (lf 16443580645) (lf 16443580645)) (lf 3359035))) (node (node (node (lf 7379454317793297612932) (lf 3244411) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 368653) (lf 8855337970971087274030) (lf 368653) (lf 368653)) (node (lf 990904631520952460) (lf 1157555959272161348) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8255365235) (lf 9224471006431507546150) (lf 8255365235) (lf 8255365235))) (node (node (lf 26939175854089) (lf 7600959357463881646096) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685058213) (lf 9298140900131284402234) (lf 12685058213) (lf 12685058213)) (node (lf 1761367) (lf 7748380183268449107976) (lf 1761367) (lf 1761367)) (lf 69827377979483)) (node (node (lf 50029859676187) (lf 6420241643651337650206) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074909) (lf 141300800765985) (lf 4094074909) (lf 4094074909)) (node (lf 14832853149) (lf 8559982882616152113166) (lf 14832853149) (lf 14832853149)) (lf 3547567)) (node (node (lf 125906229502117) (lf 9371864816135868874792) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 1107963582316724238) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642281) (lf 127553684439066) (lf 66528037642281) (lf 66528037642281)) (lf 3342661))) (node (node (node (lf 1207006484530069517) (lf 981891933633462330) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 7449600047) (lf 9371909855430677545006) (lf 7449600047) (lf 7449600047)) (node (lf 1071978770998050958) (lf 16778535034) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936101522781667380) (lf 9224471022924181962820) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 7674566190327676371080) (lf 7600842268271616311320) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639143) (lf 8855419050058031251528) (lf 12416639143) (lf 12416639143)) (node (lf 14564384981) (lf 9224317867551502254088) (lf 14564384981) (lf 14564384981)) (lf 140204578660539)) (node (node (lf 837756402579759242) (lf 9150422816960100646942) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8523341883) (lf 909815644542287880) (lf 8523341883) (lf 8523341883)) (node (lf 14967070879) (lf 127552879132686) (lf 14967070879) (lf 14967070879)) (lf 3522841)) (node (node (lf 127005875314855) (lf 7895990184446622285868) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455598217) (lf 1157540563290570778) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052578913616040) (lf 9224470999834437779482) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359067))))) (node (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 1035927981128999046) (lf 9371765739143089799212) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1044953874766045380) (lf 1107970179386490906) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 8389533773) (lf 8781532974780047196196) (lf 8389533773) (lf 8389533773))) (node (node (lf 95118293049483) (lf 1144046259834699888) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403519221903) (lf 9150666020136072118318) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965261) (lf 1157552661139882058) (lf 7583965261) (lf 7583965261)) (node (lf 139104664330421) (lf 134153975529546) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 18388500506) (lf 9372026936926361485336) (lf 18388500506) (lf 18388500506)) (node (lf 16577454263) (lf 9298276015816687157320) (lf 16577454263) (lf 16577454263)) (node (lf 16711885013) (lf 6051171644292049518604) (lf 16711885013) (lf 16711885013)) (lf 1135045110511911098)) (node (node (lf 1286173) (lf 7600977379558972555294) (lf 1286173) (lf 1286173)) (node (lf 12819325111) (lf 1157552656710696968) (lf 12819325111) (lf 12819325111)) (node (lf 778329) (lf 7748542316153569624078) (lf 778329) (lf 778329)) (lf 3359007))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (node (lf 101716168335525) (lf 9371873825534146887724) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410282221707) (lf 1157555957124677668) (lf 120410282221707) (lf 120410282221707)) (node (lf 140203907735783) (lf 9224281854147646013476) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 25840603766799) (lf 7379409277394614468624) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583703081) (lf 9372080995515052818484) (lf 7583703081) (lf 7583703081)) (node (lf 63228026200147) (lf 1099009161767583854) (lf 63228026200147) (lf 63228026200147)) (node (lf 13798732086666477846614) (lf 137455329034356) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 10671562887) (lf 7527055294175667142684) (lf 10671562887) (lf 10671562887)) (node (lf 12416639157) (lf 8855392031758801862734) (lf 12416639157) (lf 12416639157)) (node (lf 138003542139035) (lf 8781388846397831544844) (lf 138003542139035) (lf 138003542139035)) (lf 115457138711704186097745982)) (node (node (lf 10671579279) (lf 8043555127638289121320) (lf 10671579279) (lf 10671579279)) (node (lf 1564857) (lf 945844441829752844) (lf 1564857) (lf 1564857)) (node (lf 2105553) (lf 9076897040647423164430) (lf 2105553) (lf 2105553)) (lf 3506473))) (node (node (node (lf 110512261111943) (lf 3252619) (lf 110512261111943) (lf 110512261111943)) (node (lf 3959808045) (lf 7527091332868290822190) (lf 3959808045) (lf 3959808045)) (node (lf 114912724082885) (lf 1157559255793827878) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211049) (lf 135251071254566) (lf 7584211049) (lf 7584211049))) (node (node (lf 113811198828687) (lf 6715398548333900709904) (lf 113811198828687) (lf 113811198828687)) (node (lf 1491124) (lf 8855355991966666555450) (lf 1491124) (lf 1491124)) (node (lf 121510330785989) (lf 9002650693891923230728) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440295481) (lf 9224480056511715786868) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1261056277933719577) (lf 8855419025868775440412) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 16845873339) (lf 9372081014206750490710) (lf 16845873339) (lf 16845873339)) (node (lf 6241869901) (lf 8560235083095773691916) (lf 6241869901) (lf 6241869901)) (lf 2105593)) (node (node (lf 1315079681447624741) (lf 9150422822457658785832) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1663171) (lf 10805690382) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 8560036932408750424090) (lf 15369543845) (lf 15369543845)) (lf 3375425))) (node (node (node (lf 13624254603) (lf 3441021) (lf 13624254603) (lf 13624254603)) (node (lf 103365905588388) (lf 9371864819434403758126) (lf 103365905588388) (lf 103365905588388)) (node (lf 114912858300559) (lf 13557309514) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528306159701) (lf 130855037943876) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 82209907429036952849072136) (lf 7896134284241535614992) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 2007221) (lf 9298276008120105762874) (lf 2007221) (lf 2007221)) (node (lf 14967038163) (lf 115457848393736) (lf 14967038163) (lf 14967038163)) (lf 69827243696219)) (node (node (lf 6107160603) (lf 7379481342685233922078) (lf 6107160603) (lf 6107160603)) (node (lf 12685107373) (lf 639585916092006408) (lf 12685107373) (lf 12685107373)) (node (lf 16980353181) (lf 9224110705267177717774) (lf 16980353181) (lf 16980353181)) (lf 3211535)) (node (node (lf 1026919682362613892) (lf 8855419032465845207080) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7822338331541218279556) (lf 1157516374034399258) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621357445551554600) (lf 8560235090792355086362) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3244363)))) (node (node (node (node (lf 1597579) (lf 3539297) (lf 1597579) (lf 1597579)) (node (lf 31338833174565) (lf 9297996777246626889772) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044953874766045320) (lf 1157516374705487908) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 200119438671948) (lf 111061680865316) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 95118293082253) (lf 6715299469142098378768) (lf 95118293082253) (lf 95118293082253)) (node (lf 855780697969049742) (lf 9372062977818008420398) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965201) (lf 1157560357721391178) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982617780) (lf 130855977467986) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 12147957893) (lf 6862900449926877265948) (lf 12147957893) (lf 12147957893)) (node (lf 16577454263) (lf 8855365009061525962828) (lf 16577454263) (lf 16577454263)) (node (lf 51133398278219) (lf 8559928838321111941132) (lf 51133398278219) (lf 51133398278219)) (lf 68727732084797)) (node (node (lf 10478164998020239958028) (lf 9371873817837565493278) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819292335) (lf 725157614727577612) (lf 12819292335) (lf 12819292335)) (node (lf 106390194915959185433296928) (lf 9076707889463073259534) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3227941))) (node (node (node (lf 11208351879) (lf 3244399) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402121) (lf 9150566939844758159404) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634058124478226456770) (lf 1157562554194542628) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 131407411798191) (lf 107763280150566) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1215997190170869775) (lf 6346436645261274316816) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 11879702673) (lf 9150485880549023481910) (lf 11879702673) (lf 11879702673)) (node (lf 120410953392339) (lf 1157560360539963508) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204444672215) (lf 9224317903835385970762) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14429659271) (lf 9371729701549977747484) (lf 14429659271) (lf 14429659271)) (node (lf 12416622761) (lf 9298239990318203011150) (lf 12416622761) (lf 12416622761)) (node (lf 122610245001371) (lf 9076545758776975998988) (lf 122610245001371) (lf 122610245001371)) (lf 140204578824383)) (node (node (lf 14966579343) (lf 7379481348182792060968) (lf 14966579343) (lf 14966579343)) (node (lf 1548473) (lf 1157555955514064908) (lf 1548473) (lf 1548473)) (node (lf 1892581) (lf 90170288537626) (lf 1892581) (lf 1892581)) (lf 3244331))) (node (node (node (lf 110512261111941) (lf 3424633) (lf 110512261111941) (lf 110512261111941)) (node (lf 19998916652) (lf 7527109347266800336942) (lf 19998916652) (lf 19998916652)) (node (lf 121509793849485) (lf 13154656324) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192074417) (lf 9224281855247157641254) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7600842271574581174410) (lf 7895990169053459496976) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 64325255864357) (lf 9298086856935755857978) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443416787) (lf 8781343808202534502408) (lf 16443416787) (lf 16443416787)) (lf 113643749955257345633878072)) (node (node (lf 1777817) (lf 9150666010240467468316) (lf 1777817) (lf 1777817)) (node (lf 138001528610971) (lf 9298276025712291807322) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241820701) (lf 9003083041655174840332) (lf 6241820701) (lf 6241820701)) (lf 3252619)) (node (node (lf 160532187676709) (lf 7600959370658021179432) (lf 160532187676709) (lf 160532187676709)) (node (lf 1459212463857270853) (lf 945844441963970574) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 15638257831) (lf 7748515301152875118618) (lf 15638257831) (lf 15638257831)) (lf 3506497))) (node (node (node (lf 909811796654784651) (lf 3506559) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 846773498580074636) (lf 9150512897748741242926) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405532717199) (lf 14093918290) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867093) (lf 8560235113882099269700) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114908697059469) (lf 6862891440528599253016) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443154597) (lf 9298077857433082495048) (lf 16443154597) (lf 16443154597)) (node (lf 1777753) (lf 135249057988616) (lf 1777753) (lf 1777753)) (lf 13946297033705831219258)) (node (node (lf 102815008792731) (lf 7379517371482252951582) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685058205) (lf 738678858701897736) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 7748515294555805351950) (lf 6376054815) (lf 6376054815)) (lf 3490065)) (node (node (lf 1324087980348211239) (lf 9298275998224501112872) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1646665) (lf 10335821850) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 9224317877447106904090) (lf 136905372803273) (lf 136905372803273)) (lf 3227987)))) (node (node (node (node (lf 11074084997) (lf 3260771) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174537) (lf 7600977387255553949740) (lf 31338833174537) (lf 31338833174537)) (node (lf 1486237360290627659) (lf 11007172644) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1957999) (lf 134151425392676) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 6862891436130552741904) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959783715618958) (lf 7527172400960118521908) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448465) (lf 1157555960211685458) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 130857453863016) (lf 2023543) (lf 2023543))) (node (node (lf 14295474309) (lf 9371657643955939688476) (lf 14295474309) (lf 14295474309)) (node (lf 3825655833) (lf 8855419052257054507084) (lf 3825655833) (lf 3825655833)) (node (lf 50033349713947) (lf 84671790792716) (lf 50033349713947) (lf 50033349713947)) (lf 139105067245757)) (node (node (lf 121506572230797) (lf 9371927861033094037534) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325167) (lf 1157515273583230988) (lf 17114325167) (lf 17114325167)) (node (lf 1826977) (lf 9076743918260092289038) (lf 1826977) (lf 1826977)) (lf 3162407))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447385737) (lf 9298239971626505338924) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634058124478159274122) (lf 17248337958) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203773255855) (lf 9002893904764476096550) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 87420906365063) (lf 6420241635954756255760) (lf 87420906365063) (lf 87420906365063)) (node (lf 16174686381) (lf 9150666024534118629430) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 6124949611188743929864) (lf 1744981) (lf 1744981)) (node (lf 135805189939383) (lf 9224471026222716846154) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14429905055) (lf 8855274910680699322396) (lf 14429905055) (lf 14429905055)) (node (lf 16711622825) (lf 9150666041026793046100) (lf 16711622825) (lf 16711622825)) (node (lf 138003407855771) (lf 8781532961585907662860) (lf 138003407855771) (lf 138003407855771)) (lf 9445881518900173848766)) (node (node (lf 270365) (lf 9297942731852075089960) (lf 270365) (lf 270365)) (node (lf 1515697) (lf 1157562552583929868) (lf 1515697) (lf 1515697)) (node (lf 1892547) (lf 8781388854094412939290) (lf 1892547) (lf 1892547)) (lf 3391797))) (node (node (node (lf 6198790635083801870468) (lf 3539321) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3020201997) (lf 9297996778346138517550) (lf 3020201997) (lf 3020201997)) (node (lf 8117504253868195217548) (lf 1044942876494856260) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986913395) (lf 9076843010646034153510) (lf 7986913395) (lf 7986913395))) (node (node (lf 9346855575561) (lf 9150404794865009737744) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622757) (lf 8855401027962940342330) (lf 12416622757) (lf 12416622757)) (node (lf 14832804037) (lf 90169080578056) (lf 14832804037) (lf 14832804037)) (lf 9445854496202495295672)) (node (node (lf 1269787) (lf 6346436652957855711262) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 9372081028500401651824) (lf 4094124077) (lf 4094124077)) (node (lf 14832853205) (lf 7231817309306648477710) (lf 14832853205) (lf 14832853205)) (lf 3449251)) (node (node (lf 99517145063557) (lf 9371846801737359360040) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747322053) (lf 1157559254183215118) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365787996326) (lf 9076680874462378754074) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3195205))) (node (node (node (lf 42334217707533) (lf 927848737299611694) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228243495) (lf 9150539919346505515054) (lf 4228243495) (lf 4228243495)) (node (lf 1071971074416656526) (lf 17248927854) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13724936103172250681428) (lf 8781695121958818873412) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 97316510998665) (lf 8043492068447412797464) (lf 97316510998665) (lf 97316510998665)) (node (lf 1396149973103861798) (lf 9371873840927309676616) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 8120901705) (lf 8560235080896750436360) (lf 8120901705) (lf 8120901705)) (lf 139105067163867)) (node (node (lf 102815008776331) (lf 7600896314765679738910) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564735) (lf 10805641224) (lf 1564735) (lf 1564735)) (node (lf 14967070935) (lf 9076680867865308987406) (lf 14967070935) (lf 14967070935)) (lf 3424537)) (node (node (lf 100617059377319) (lf 6862972516317008347180) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101460473106039078920) (lf 945840589646340122) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 9150666052579048063144) (lf 9003083049351756234778) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424597)))) (node (node (node (node (lf 13221601413) (lf 3211625) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999369) (lf 9298077842039919706156) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410416455883) (lf 1157536165915082788) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438094895) (lf 8560199067492894195748) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7527046286980976582794) (lf 9371648630159615164432) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719377) (lf 8855392017465150701620) (lf 3288719377) (lf 3288719377)) (node (lf 16174948553) (lf 1157555961688080488) (lf 16174948553) (lf 16174948553)) (node (lf 66528440148023) (lf 134156391448686) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 116558702772356) (lf 7527046286976412385308) (lf 116558702772356) (lf 116558702772356)) (node (lf 8120639541) (lf 9372026965513663807564) (lf 8120639541) (lf 8120639541)) (node (lf 121510733439179) (lf 6125057699778824273932) (lf 121510733439179) (lf 121510733439179)) (lf 2089087)) (node (node (lf 52228882915343) (lf 9372062969021915398174) (lf 52228882915343) (lf 52228882915343)) (node (lf 1056831) (lf 1157532865769537548) (lf 1056831) (lf 1056831)) (node (lf 1810593) (lf 9076842997451894620174) (lf 1810593) (lf 1810593)) (lf 3309863))) (node (node (node (lf 1188989886728962057) (lf 3178869) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8560081976655523119240) (lf 9372080991117006307372) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 42336231399437) (lf 1157540564095877158) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372026984762365821102) (lf 115459861659686) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 113810124955787) (lf 7600833256674315042832) (lf 113810124955787) (lf 113810124955787)) (node (lf 8855234388183685070992) (lf 8043681238323460374586) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12544200349672429731908) (lf 5682236760618164142088) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1117028512710705334) (lf 9224471030620763357266) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 117659959279768) (lf 9371864809538799108124) (lf 117659959279768) (lf 117659959279768)) (node (lf 67624193450011) (lf 9150666042126304673878) (lf 67624193450011) (lf 67624193450011)) (node (lf 9224371956933029675162) (lf 130851279847436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056889)) (node (node (lf 1319069) (lf 9371765736944066543656) (lf 1319069) (lf 1319069)) (node (lf 2105521) (lf 1157515273717448718) (lf 2105521) (lf 2105521)) (node (lf 15638241477) (lf 7231871359099246788634) (lf 15638241477) (lf 15638241477)) (lf 3391803))) (node (node (node (lf 7379454317793767399558) (lf 3277179) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3020201997) (lf 9150485876150976970798) (lf 3020201997) (lf 3020201997)) (node (lf 990906280989720716) (lf 1098986072023400516) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7986896979) (lf 9224480013630762303526) (lf 7986896979) (lf 7986896979))) (node (node (lf 44531361898505) (lf 9150485859658302554128) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548469) (lf 9371927876426256826426) (lf 1548469) (lf 1548469)) (node (lf 65426915254355) (lf 9076545756577952743432) (lf 65426915254355) (lf 65426915254355)) (lf 69827377979451)) (node (node (lf 3959660571) (lf 6715389548831227346974) (lf 3959660571) (lf 3959660571)) (node (lf 8389107765) (lf 141304022384673) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 9002704740385986658318) (lf 14832804045) (lf 14832804045)) (lf 3383707)) (node (node (lf 125906229436549) (lf 8855364989270316662824) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 1157560353694859278) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129453998121) (lf 130852219371546) (lf 62129453998121) (lf 62129453998121)) (lf 3457353))) (node (node (node (lf 1207006484530167821) (lf 1117004870861127756) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 7449468943) (lf 8855419035764380090414) (lf 7449468943) (lf 7449468943)) (node (lf 1712209) (lf 17249026170) (lf 1712209) (lf 1712209)) (node (lf 139104933028053) (lf 9224480030123436720196) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674638256168252850316) (lf 9371765728147973521432) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515703) (lf 9150566955237920948296) (lf 1515703) (lf 1515703)) (node (lf 14564384969) (lf 9076897037348888281096) (lf 14564384969) (lf 14564384969)) (lf 138004481663163)) (node (node (lf 981871590655615114) (lf 9297996769550045495326) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4228309039) (lf 1157536164036034568) (lf 4228309039) (lf 4228309039)) (node (lf 14967038159) (lf 130851414065166) (lf 14967038159) (lf 14967038159)) (lf 3375389)) (node (node (lf 127004935774343) (lf 8043564137036567134252) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107668906181) (lf 1157552657918656538) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846282987) (lf 9224480007033692536858) (lf 16846282987) (lf 16846282987)) (lf 3490139))))) (node (node (node (node (node (lf 1597573) (lf 3473761) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 7527109346167288709164) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972891882211803272) (lf 1157560354500165658) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8389533741) (lf 9002893903664964468772) (lf 8389533741) (lf 8389533741))) (node (node (lf 112710479093899) (lf 1144050657881211000) (lf 112710479093899) (lf 112710479093899)) (node (lf 131404458746023) (lf 9298239972726016966702) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436448785) (lf 1157555959674814538) (lf 5436448785) (lf 5436448785)) (node (lf 134705544077493) (lf 135253487173706) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10537345157) (lf 9372080980121890029592) (lf 10537345157) (lf 10537345157)) (node (lf 1499303) (lf 9372062992111659581512) (lf 1499303) (lf 1499303)) (node (lf 14564368537) (lf 6124958620587021942796) (lf 14564368537) (lf 14564368537)) (lf 1144052309766652090)) (node (node (lf 33537051025421) (lf 9371864810638310735902) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325103) (lf 1157555955245629448) (lf 12819325103) (lf 12819325103)) (node (lf 761937) (lf 8560199055398266290190) (lf 761937) (lf 761937)) (lf 3408159))) (node (node (node (lf 1122439) (lf 3309933) (lf 1122439) (lf 1122439)) (node (lf 92919941079177) (lf 8855392013067104190508) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314800843) (lf 1157559255659610148) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203907735759) (lf 9224317882944665042980) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 43432789811215) (lf 7526983229984559317008) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703057) (lf 8043618185729653817398) (lf 7583703057) (lf 7583703057)) (node (lf 6107603027) (lf 1157559260625666158) (lf 6107603027) (lf 6107603027)) (node (lf 13798732086666477846582) (lf 137455463252086) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 12282224793) (lf 7600842270470639566876) (lf 12282224793) (lf 12282224793)) (node (lf 12416639145) (lf 9150548944137946316878) (lf 12416639145) (lf 12416639145)) (node (lf 122610245066955) (lf 7231871351402665394188) (lf 122610245066955) (lf 122610245066955)) (lf 115457138711701987074490430)) (node (node (lf 14966579355) (lf 8855211866882985787432) (lf 14966579355) (lf 14966579355)) (node (lf 1564849) (lf 1157540562351046668) (lf 1564849) (lf 1564849)) (node (lf 1712289) (lf 9224470993237368012814) (lf 1712289) (lf 1712289)) (lf 3522857))) (node (node (node (lf 84122371432581) (lf 3277175) (lf 84122371432581) (lf 84122371432581)) (node (lf 163831125229612) (lf 7600878309163263246382) (lf 163831125229612) (lf 163831125229612)) (node (lf 114912724082829) (lf 1107976778603741222) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584161841) (lf 137450094542886) (lf 7584161841) (lf 7584161841))) (node (node (lf 6420178585566483398790) (lf 7379481334988652527632) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1523892) (lf 9298077849736501100602) (lf 1523892) (lf 1523892)) (node (lf 14832804051) (lf 9224011622776840503304) (lf 14832804051) (lf 14832804051)) (lf 66528306077753)) (node (node (lf 10330573028833030774792) (lf 9150566931048665137180) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 138001394393243) (lf 9150666044325327929434) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369947) (lf 9002956940865608237068) (lf 8389369947) (lf 8389369947)) (lf 2105585)) (node (node (lf 1315079681447624741) (lf 9297996775047603634216) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1728707) (lf 17248141326) (lf 1728707) (lf 1728707)) (node (lf 1099005867796758692) (lf 9076545766473557393434) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3408193))) (node (node (node (lf 10403045515) (lf 3506557) (lf 10403045515) (lf 10403045515)) (node (lf 96768634421388) (lf 7896134300734210031662) (lf 96768634421388) (lf 96768634421388)) (node (lf 131405666967695) (lf 17248632906) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727329415253) (lf 134153572876356) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 82209907429036952849055752) (lf 9372026932528314974224) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622757) (lf 9372062984415078187066) (lf 12416622757) (lf 12416622757)) (node (lf 16577650899) (lf 127552476479496) (lf 16577650899) (lf 16577650899)) (lf 69827243696187)) (node (node (lf 50031738740763) (lf 7600842271570151194654) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 725157614459142152) (lf 12685107357) (lf 12685107357)) (node (lf 6376087631) (lf 91268994875406) (lf 6376087631) (lf 6376087631)) (lf 3293455)) (node (node (lf 1026919682631049348) (lf 9150566937645734903848) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412634141899923931268) (lf 1157532866709061658) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1621361843598065704) (lf 8781596019677272358938) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3293515)))) (node (node (node (node (lf 106661890015364) (lf 3162467) (lf 106661890015364) (lf 106661890015364)) (node (lf 22542605918217) (lf 9371783753541599313964) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 882795697723179044) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 200119438671916) (lf 115459727441956) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 112710479126669) (lf 5829873768000938803216) (lf 112710479126669) (lf 112710479126669)) (node (lf 1071961176731410598) (lf 9372080992216517935150) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027448525) (lf 1157562556744679498) (lf 14027448525) (lf 14027448525)) (node (lf 1117027413064843444) (lf 134154512400466) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 14295441541) (lf 7600770212876601507868) (lf 14295441541) (lf 14295441541)) (node (lf 16577388711) (lf 9298086866831360507980) (lf 16577388711) (lf 16577388711)) (node (lf 67626206978075) (lf 9002650696090946486284) (lf 67626206978075) (lf 67626206978075)) (lf 8389615709)) (node (node (lf 10537361549) (lf 8855419026968287068190) (lf 10537361549) (lf 10537361549)) (node (lf 12819292319) (lf 1157503178955145228) (lf 12819292319) (lf 12819292319)) (node (lf 1827037) (lf 8560235084195285319694) (lf 1827037) (lf 1827037)) (lf 3260709))) (node (node (node (lf 1368199) (lf 3260783) (lf 1368199) (lf 1368199)) (node (lf 97318121808009) (lf 9298140892434703007788) (lf 97318121808009) (lf 97318121808009)) (node (lf 8043708269824413548682) (lf 882796797234806822) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203773452495) (lf 7748515307749944885286) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1216014783430656015) (lf 6420223621556246741008) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16174686383) (lf 9371846809433940754486) (lf 16174686383) (lf 16174686383)) (node (lf 117661972979906) (lf 1157562559563251828) (lf 117661972979906) (lf 117661972979906)) (node (lf 140204444672183) (lf 9003056054142271029322) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14429905049) (lf 9371765730346996776988) (lf 14429905049) (lf 14429905049)) (node (lf 12416622745) (lf 9372026966613175435342) (lf 12416622745) (lf 12416622745)) (node (lf 138003676356763) (lf 107761535320076) (lf 138003676356763) (lf 138003676356763)) (lf 140204310388927)) (node (node (lf 8191210140627843104910) (lf 7600842277067709333544) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548465) (lf 1157559254048997388) (lf 1548465) (lf 1548465)) (node (lf 1925349) (lf 7453223280784909303834) (lf 1925349) (lf 1925349)) (lf 3260715))) (node (node (node (lf 110511187435657) (lf 3449251) (lf 110511187435657) (lf 110511187435657)) (node (lf 19998916654) (lf 7600896323561772761134) (lf 19998916654) (lf 19998916654)) (node (lf 114912724033677) (lf 17248583748) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507191877809) (lf 8560235097389424853030) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7600842271574581174406) (lf 8855220860888101011472) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 64325524299813) (lf 9371873833230728282170) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704738771141) (lf 9002704737087451774984) (lf 134704738771141) (lf 134704738771141)) (lf 9445854497302812360920)) (node (node (lf 12416393353) (lf 9298239962830412316700) (lf 12416393353) (lf 12416393353)) (node (lf 16845856923) (lf 9372063002007264231514) (lf 16845856923) (lf 16845856923)) (node (lf 8389369933) (lf 9224470992137856385036) (lf 8389369933) (lf 8389369933)) (lf 3318163)) (node (node (lf 1315079681447624741) (lf 8043681228427855724584) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 178125984563269) (lf 1157540562485264398) (lf 178125984563269) (lf 178125984563269)) (node (lf 16577847527) (lf 8560172040397571784730) (lf 16577847527) (lf 16577847527)) (lf 3522881))) (node (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 9298086850338686091310) (lf 1433647) (lf 1433647)) (node (lf 131406606491791) (lf 17248698450) (lf 131406606491791) (lf 131406606491791)) (node (lf 68727597867061) (lf 8781596042767016542276) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 97316511015049) (lf 8043483061248158040088) (lf 97316511015049) (lf 97316511015049)) (node (lf 1499191) (lf 9371864833728054919240) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 137448081276936) (lf 8120901719) (lf 8120901719)) (lf 13946306040905085960250)) (node (node (lf 102814874558603) (lf 9150404802561591132190) (lf 102814874558603) (lf 102814874558603)) (node (lf 16980091061) (lf 747686057956655112) (lf 16980091061) (lf 16980091061)) (node (lf 8523604047) (lf 8560172033800502018062) (lf 8523604047) (lf 8523604047)) (lf 3358995)) (node (node (lf 161631296618535) (lf 9372062974519473537064) (lf 161631296618535) (lf 161631296618535)) (node (lf 44535120437257) (lf 17248239642) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803241) (lf 8781695098869074690074) (lf 136905372803241) (lf 136905372803241)) (lf 3277139)))) (node (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 8043699245025388494892) (lf 57727112241161) (lf 57727112241161)) (node (lf 181424653697099) (lf 11006910500) (lf 181424653697099) (lf 181424653697099)) (node (lf 69826572574799) (lf 135250937036836) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6346382602072256233604) (lf 7600761199080276983824) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071961176664227982) (lf 8855355988668131672116) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027432137) (lf 1157559258746617938) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511283) (lf 134155988795496) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 14295670941) (lf 6346436651858344083484) (lf 14295670941) (lf 14295670941)) (node (lf 8120639543) (lf 9298140910026889052236) (lf 8120639543) (lf 8120639543)) (node (lf 67626072694811) (lf 7748326142271943819276) (lf 67626072694811) (lf 67626072694811)) (lf 1153060609606975676)) (node (node (lf 12684861581) (lf 9150666011339979096094) (lf 12684861581) (lf 12684861581)) (node (lf 17114325151) (lf 747686058225090572) (lf 17114325151) (lf 17114325151)) (node (lf 1810649) (lf 9224317870850037137422) (lf 1810649) (lf 1810649)) (lf 3211559))) (node (node (node (lf 40134926016521) (lf 3457393) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104984289417) (lf 9372026947921477763116) (lf 128104984289417) (lf 128104984289417)) (node (lf 1679437) (lf 909818394999078950) (lf 1679437) (lf 1679437)) (node (lf 9372026984762366017742) (lf 9076680881059448520742) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113809185431687) (lf 6715389541134645952528) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879653521) (lf 9372026953419035902006) (lf 11879653521) (lf 11879653521)) (node (lf 64327135158341) (lf 76974940848136) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050661371723990) (lf 9003056058540317540434) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14429905031) (lf 9150422815860589019164) (lf 14429905031) (lf 14429905031)) (node (lf 1531963) (lf 9298239993616737894484) (lf 1531963) (lf 1531963)) (node (lf 138003407790235) (lf 111060070252556) (lf 138003407790235) (lf 138003407790235)) (lf 2105473)) (node (node (lf 270361) (lf 7379517376979811090472) (lf 270361) (lf 270361)) (node (lf 1515681) (lf 725164211931660302) (lf 1515681) (lf 1515681)) (node (lf 1925315) (lf 9002749782979330211866) (lf 1925315) (lf 1925315)) (lf 3424565))) (node (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 368677) (lf 9371783754641110941742) (lf 368677) (lf 368677)) (node (lf 936861435992506508) (lf 1157552660737228868) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8255348851) (lf 9003083055948826001446) (lf 8255348851) (lf 8255348851))) (node (node (lf 26939175854093) (lf 9371765723749927010320) (lf 26939175854093) (lf 26939175854093)) (node (lf 1515701) (lf 8855419042361449857082) (lf 1515701) (lf 1515701)) (node (lf 16443416773) (lf 7748371176069194350600) (lf 16443416773) (lf 16443416773)) (lf 2056315)) (node (node (lf 2080612379) (lf 6715371534432717832222) (lf 2080612379) (lf 2080612379)) (node (lf 8389107771) (lf 9372081032898448162936) (lf 8389107771) (lf 8389107771)) (node (lf 14832853197) (lf 84671925010446) (lf 14832853197) (lf 14832853197)) (lf 3482023)) (node (node (lf 125906229469349) (lf 8855355982071061905448) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840344261) (lf 1107963581577830414) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 111061009776666) (lf 1908841) (lf 1908841)) (lf 3227973))) (node (node (node (lf 42334217805837) (lf 927848737836482614) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154436111) (lf 9298113871936450363438) (lf 3154436111) (lf 3154436111)) (node (lf 8781650092566125297806) (lf 17248977012) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724936103172250681396) (lf 9003083072441500418116) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 114910844559501) (lf 7527046284777389129752) (lf 114910844559501) (lf 114910844559501)) (node (lf 1396180759832100919) (lf 9150548940839411433544) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 5973286937) (lf 8781596009781667708936) (lf 5973286937) (lf 5973286937)) (lf 139105067032763)) (node (node (lf 120409073901723) (lf 8043618172535514284062) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341807) (lf 9127862280) (lf 4228341807) (lf 4228341807)) (node (lf 14967070927) (lf 9224254820455253835790) (lf 14967070927) (lf 14967070927)) (lf 3473689)) (node (node (lf 96218610196615) (lf 7527055302971760164908) (lf 96218610196615) (lf 96218610196615)) (node (lf 99135754527527676485861384) (lf 945844442769276954) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8855486620552901755048) (lf 9076870025646728658970) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473749)))) (node (node (node (node (lf 1351813) (lf 3260777) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678582280) (lf 9371864818334892130348) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 129206509478091) (lf 945846092506480676) (lf 129206509478091) (lf 129206509478091)) (node (lf 1648386740367253550) (lf 8781559996377811468324) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 7527046286980775231620) (lf 6346391609265000529936) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7583703087) (lf 8855419039062914973748) (lf 7583703087) (lf 7583703087)) (node (lf 14027399313) (lf 1157559260223012968) (lf 14027399313) (lf 14027399313)) (node (lf 69826975260759) (lf 135255903092846) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 116560313417880) (lf 9371720694350722990108) (lf 116560313417880) (lf 116560313417880)) (node (lf 3825541145) (lf 9298276018015710412876) (lf 3825541145) (lf 3825541145)) (node (lf 138003542139091) (lf 7231862344203410636812) (lf 138003542139091) (lf 138003542139091)) (lf 69827243729007)) (node (node (lf 52231030431771) (lf 9372080983420424912926) (lf 52231030431771) (lf 52231030431771)) (node (lf 466993) (lf 10805673996) (lf 466993) (lf 466993)) (node (lf 1777873) (lf 9224416950041839468558) (lf 1777873) (lf 1777873)) (lf 3326247))) (node (node (node (lf 92918464454791) (lf 3228021) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560118005452542083208) (lf 7600869301964008489006) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6241755211) (lf 1157552658723962918) (lf 6241755211) (lf 6241755211)) (node (lf 9372026984762097385646) (lf 127554489745446) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 113811198697611) (lf 7895981161854204739600) (lf 113811198697611) (lf 113811198697611)) (node (lf 12550856885) (lf 8855337977568157040698) (lf 12550856885) (lf 12550856885)) (node (lf 12544308438262711230532) (lf 78074452492296) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1144050110474928310) (lf 9224480037820018114642) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 117659959230598) (lf 8043708243428550230044) (lf 117659959230598) (lf 117659959230598)) (node (lf 8254873627) (lf 9372026971011221946454) (lf 8254873627) (lf 8254873627)) (node (lf 9224371956933029609626) (lf 134149814779916) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056881)) (node (node (lf 1319065) (lf 7379535391378320605224) (lf 1319065) (lf 1319065)) (node (lf 2105505) (lf 747686058359308302) (lf 2105505) (lf 2105505)) (node (lf 15638241445) (lf 91269800181786) (lf 15638241445) (lf 15638241445)) (lf 3440955))) (node (node (node (lf 7379454317793767399556) (lf 3375485) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390243469) (lf 9371846805035894243374) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1157559257807093828) (lf 1695823) (lf 1695823)) (node (lf 8255332435) (lf 111063828348996) (lf 8255332435) (lf 8255332435))) (node (node (lf 44533509398537) (lf 7600977371862391160848) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443220149) (lf 9150666026733141884986) (lf 16443220149) (lf 16443220149)) (node (lf 65427317907539) (lf 107761266884616) (lf 65427317907539) (lf 65427317907539)) (lf 68727732068443)) (node (node (lf 6107144219) (lf 6862963501421172195358) (lf 6107144219) (lf 6107144219)) (node (lf 4094009373) (lf 137449759055994) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 90169483231246) (lf 16980353237) (lf 16980353237)) (lf 3293449)) (node (node (lf 810742502202318980) (lf 9150512894450206359592) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 125907840311429) (lf 1157562552718147598) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500509225) (lf 134150754304026) (lf 66527500509225) (lf 66527500509225)) (lf 3539273))) (node (node (node (lf 86321394720907) (lf 1117005970372755534) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049777679) (lf 9150566940944269787182) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465225) (lf 945866983227408458) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028021) (lf 115462277578826) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674638256168252850312) (lf 8043618169236979400728) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16577405111) (lf 9150666034429723279432) (lf 16577405111) (lf 16577405111)) (node (lf 16711885015) (lf 9224470989938833129480) (lf 16711885015) (lf 16711885015)) (lf 1144052860663447770)) (node (node (lf 981886983952629915) (lf 9371783745845017919518) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228309023) (lf 945830694041690120) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 134149948997646) (lf 17114587351) (lf 17114587351)) (lf 3391773)) (node (node (lf 127005875364007) (lf 8855220876281263800364) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502109321) (lf 1157555956453589018) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 91270471270436) (lf 16040943819) (lf 16040943819)) (lf 3318163))))) (node (node (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 7600896322462261133356) (lf 1384489) (lf 1384489)) (node (lf 1044949476249731208) (lf 1157562553523453978) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7583932461) (lf 9076680879959936892964) (lf 7583932461) (lf 7583932461))) (node (node (lf 112711552835723) (lf 1144052856904466556) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384938639) (lf 9372026949020989390894) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965257) (lf 1157559258209747018) (lf 7583965257) (lf 7583965257)) (node (lf 1135043461982748884) (lf 137452510462026) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12147990681) (lf 6346391615862070296604) (lf 12147990681) (lf 12147990681)) (node (lf 16577388711) (lf 9372081006510169096264) (lf 16577388711) (lf 16577388711)) (node (lf 16711885001) (lf 78074720927756) (lf 16711885001) (lf 16711885001)) (lf 2072701)) (node (node (lf 10478164998020239958042) (lf 8043708244528061857822) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819325087) (lf 1157559253780561928) (lf 12819325087) (lf 12819325087)) (node (lf 729169) (lf 8781559984283183562766) (lf 729169) (lf 729169)) (lf 3178789))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402149) (lf 9298113870836938735660) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410416439435) (lf 1157560355171254308) (lf 120410416439435) (lf 120410416439435)) (node (lf 140203907735727) (lf 8781695104366632828964) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 43433863553039) (lf 7895918111459421437968) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702701) (lf 8855274924974350483510) (lf 11879702701) (lf 11879702701)) (node (lf 7718215763) (lf 1157560360137310318) (lf 7718215763) (lf 7718215763)) (node (lf 13798705064518622036022) (lf 8560235117180634153034) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 14429708441) (lf 7895990175650529263644) (lf 14429708441) (lf 14429708441)) (node (lf 12416639129) (lf 9371927887421373104206) (lf 12416639129) (lf 12416639129)) (node (lf 138003676356819) (lf 91268860657676) (lf 138003676356819) (lf 138003676356819)) (lf 140204578889967)) (node (node (lf 122606218076303) (lf 9150359772062875484200) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564833) (lf 1157552656979132428) (lf 1564833) (lf 1564833)) (node (lf 9445732885817342951584) (lf 9224480000436622770190) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3162411))) (node (node (node (lf 92918464454789) (lf 3375481) (lf 92918464454789) (lf 92918464454789)) (node (lf 163831125229612) (lf 7896026214343152943150) (lf 163831125229612) (lf 163831125229612)) (node (lf 121509793849541) (lf 1157560355305472038) (lf 121509793849541) (lf 121509793849541)) (node (lf 111225898279995991730552880) (lf 7748542329347709157414) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7600770206283894702214) (lf 7527055287578597376016) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1523894) (lf 8043708259921224646714) (lf 1523894) (lf 1523894)) (node (lf 134704470319301) (lf 84671522357256) (lf 134704470319301) (lf 134704470319301)) (lf 113643749955258445950812216)) (node (node (lf 10330573028833030774792) (lf 9298140883638609985564) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325083) (lf 9298239996915272777818) (lf 12819325083) (lf 12819325083)) (node (lf 6241869853) (lf 9224317869750525509644) (lf 6241869853) (lf 6241869853)) (lf 3187075)) (node (node (lf 160531650773029) (lf 9371783751342576058408) (lf 160531650773029) (lf 160531650773029)) (node (lf 1613893) (lf 909815644944941070) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 9224119719063502241818) (lf 16040927463) (lf 16040927463)) (lf 3440961))) (node (node (node (lf 13624270987) (lf 3359103) (lf 13624270987) (lf 13624270987)) (node (lf 103365905588364) (lf 8043708253324154880046) (lf 103365905588364) (lf 103365905588364)) (node (lf 131406606491851) (lf 14093533217) (lf 131406606491851) (lf 131406606491851)) (node (lf 68727329415221) (lf 135253084520516) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 79724190736521) (lf 9372062961325334003728) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025317) (lf 8855355999663247949896) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577716439) (lf 130851011411976) (lf 16577716439) (lf 16577716439)) (lf 69827243499579)) (node (node (lf 6107389979) (lf 8043564129339985739806) (lf 6107389979) (lf 6107389979)) (node (lf 16980091067) (lf 1157503178686709768) (lf 16980091067) (lf 16980091067)) (node (lf 8523604059) (lf 7748380186566983991310) (lf 8523604059) (lf 8523604059)) (lf 3408145)) (node (node (lf 1368103) (lf 9298239969427482083368) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 10335035418) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608430249) (lf 9002956948562189631514) (lf 128108608430249) (lf 128108608430249)) (lf 3342667)))) (node (node (node (node (lf 9463472261) (lf 3195235) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 7527172396562072010796) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 1157532867380150308) (lf 1663051) (lf 1663051)) (node (lf 200118633070636) (lf 127554355527716) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 112711552868493) (lf 6420169578360718196752) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071953480082833550) (lf 9371765743541136310324) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027448521) (lf 1044950573076250706) (lf 14027448521) (lf 14027448521)) (node (lf 1135041811574325428) (lf 135254024044626) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14295670937) (lf 8043492070646436053020) (lf 14295670937) (lf 14295670937)) (node (lf 3825655861) (lf 9371900864724097204300) (lf 3825655861) (lf 3825655861)) (node (lf 67626341195803) (lf 6051225687487578062860) (lf 67626341195803) (lf 67626341195803)) (lf 8389615677)) (node (node (lf 12684861595) (lf 9150566932148176764958) (lf 12684861595) (lf 12684861595)) (node (lf 17114325175) (lf 725164211797442572) (lf 17114325175) (lf 17114325175)) (node (lf 1827025) (lf 8781596013080202592270) (lf 1827025) (lf 1827025)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 9371927868729675431980) (lf 101716168319113) (lf 101716168319113)) (node (lf 8634004080183119200394) (lf 1157532867514368038) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203773452463) (lf 8560172046994641551398) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1216014783430770703) (lf 6715371526736136437776) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11879686313) (lf 9371864823832450269238) (lf 11879686313) (lf 11879686313)) (node (lf 119860996235458) (lf 1157562559697469558) (lf 119860996235458) (lf 119860996235458)) (node (lf 136905775308983) (lf 9076843030437243453514) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12282224775) (lf 7600896313666168111132) (lf 12282224775) (lf 12282224775)) (node (lf 16711622837) (lf 9372062995410194464846) (lf 16711622837) (lf 16711622837)) (node (lf 138003407855819) (lf 7748515293456293724172) (lf 138003407855819) (lf 138003407855819)) (lf 9445881521099733975230)) (node (node (lf 1318945) (lf 8855220874082240544808) (lf 1318945) (lf 1318945)) (node (lf 1548449) (lf 1107974028415385612) (lf 1548449) (lf 1548449)) (node (lf 1876163) (lf 7748371185964799000602) (lf 1876163) (lf 1876163)) (lf 3309867))) (node (node (node (lf 110512261177481) (lf 3473785) (lf 110512261177481) (lf 110512261177481)) (node (lf 1417261) (lf 8043618181331607306286) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 1157536168062566468) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153054011731607728) (lf 9002956955159259398182) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7600842271574514024582) (lf 7379517363785671557136) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1387141674337476644) (lf 8043735281518988918842) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 14564368581) (lf 9076491713382424199176) (lf 14564368581) (lf 14564368581)) (lf 9445854497302812229816)) (node (node (lf 12416393353) (lf 9372026939125384740892) (lf 12416393353) (lf 12416393353)) (node (lf 1126004373065261210) (lf 9298276037806919712880) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241755165) (lf 6051225688587089690638) (lf 6241755165) (lf 6241755165)) (lf 3350935)) (node (node (lf 99517413531813) (lf 8855337967672552390696) (lf 99517413531813) (lf 99517413531813)) (node (lf 178126521434181) (lf 1157552657113350158) (lf 178126521434181) (lf 178126521434181)) (node (lf 16040911015) (lf 8781532969282489057306) (lf 16040911015) (lf 16040911015)) (lf 3547567))) (node (node (node (lf 24740957921293) (lf 927848735823216664) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719399) (lf 9371873826633658515502) (lf 3288719399) (lf 3288719399)) (node (lf 1071978771065200842) (lf 15570575464) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 66528305913909) (lf 9002956971651933814852) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114908697059465) (lf 6715326495137909162008) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424767508519) (lf 8855365006862502707272) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901717) (lf 7748542312855034740744) (lf 8120901717) (lf 8120901717)) (lf 140204713140459)) (node (node (lf 120407060603019) (lf 9371765731446508404766) (lf 120407060603019) (lf 120407060603019)) (node (lf 12684992669) (lf 882794046778015752) (lf 12684992669) (lf 12684992669)) (node (lf 6375989279) (lf 8781532962685419290638) (lf 6375989279) (lf 6375989279)) (lf 3375385)) (node (node (lf 161631833489447) (lf 9372080988917983051816) (lf 161631833489447) (lf 161631833489447)) (node (lf 48933166948361) (lf 909815645750247450) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835670185) (lf 9003056027753991962650) (lf 136904835670185) (lf 136904835670185)) (lf 3293523)))) (node (node (node (node (lf 1155205) (lf 3342691) (lf 1155205) (lf 1155205)) (node (lf 57727649128485) (lf 8855355984270085161004) (lf 57727649128485) (lf 57727649128485)) (node (lf 181425459003467) (lf 17248321572) (lf 181425459003467) (lf 181425459003467)) (node (lf 69826572574767) (lf 137449960325156) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7526974222789667537028) (lf 7895909104260166680592) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719405) (lf 9371864822732938641460) (lf 3288719405) (lf 3288719405)) (node (lf 16174948557) (lf 1157560358258262098) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511255) (lf 135255500439656) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14295670917) (lf 6420241642551826022428) (lf 14295670917) (lf 14295670917)) (node (lf 3825639465) (lf 9150666036628746534988) (lf 3825639465) (lf 3825639465)) (node (lf 67626072629275) (lf 8559982881516640485388) (lf 67626072629275) (lf 67626072629275)) (lf 1153060609606779068)) (node (node (lf 8117414157133615939724) (lf 9298239963929923944478) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516153) (lf 1157516373094875148) (lf 516153) (lf 516153)) (node (lf 1810641) (lf 8781695092272004923406) (lf 1810641) (lf 1810641)) (lf 3227943))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 9298276000423524368428) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436448843) (lf 1157536166049300518) (lf 5436448843) (lf 5436448843)) (node (lf 9372026984762366017710) (lf 9224254833649393369126) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 113810124972175) (lf 6862963493724590800912) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686377) (lf 9372062982216054931510) (lf 16174686377) (lf 16174686377)) (node (lf 64327403610181) (lf 7748263089678137262088) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144050661371723958) (lf 9224416987425234813010) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 100066162573446) (lf 9297996768450533867548) (lf 100066162573446) (lf 100066162573446)) (node (lf 67624059232283) (lf 9372026969911710318676) (lf 67624059232283) (lf 67624059232283)) (node (lf 9224371956933029675210) (lf 115458116829196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056895)) (node (node (lf 270353) (lf 8855256902879259574312) (lf 270353) (lf 270353)) (node (lf 2105529) (lf 1157509776159227918) (lf 2105529) (lf 2105529)) (node (lf 128658297356482) (lf 9076536759274302636058) (lf 128658297356482) (lf 128658297356482)) (lf 3359031))) (node (node (node (lf 7379454313395251101828) (lf 3219847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 499757) (lf 7600959373956556062766) (lf 499757) (lf 499757)) (node (lf 990906280989769868) (lf 1071964474259128388) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7852679251) (lf 9076897053841562697766) (lf 7852679251) (lf 7852679251))) (node (node (lf 44531361898509) (lf 8043618164838932889616) (lf 44531361898509) (lf 44531361898509)) (node (lf 16443187381) (lf 9150566947541339553850) (lf 16443187381) (lf 16443187381)) (node (lf 9003002018649834406084) (lf 91268592222216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 69827377979507)) (node (node (lf 32437673631771) (lf 9150341752166807830558) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074925) (lf 141300398063649) (lf 4094074925) (lf 4094074925)) (node (lf 16980353243) (lf 7748326143371455447054) (lf 16980353243) (lf 16980353243)) (lf 3514795)) (node (node (lf 125905424130181) (lf 9298077839840896450600) (lf 125905424130181) (lf 125905424130181)) (node (lf 125908377215173) (lf 1107974028549603342) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642313) (lf 115459056353306) (lf 66528037642313) (lf 66528037642313)) (lf 3293509))) (node (node (node (lf 1206988891270283277) (lf 1144021519950659638) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 7449468967) (lf 9150548926545760272430) (lf 7449468967) (lf 7449468967)) (node (lf 1071978771065200782) (lf 17248993398) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 13724918087124272185396) (lf 9076897070334237114436) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 114910844559497) (lf 6715398552731947221016) (lf 114910844559497) (lf 114910844559497)) (node (lf 11437512784544570728486) (lf 9371909869724328706120) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 8120901657) (lf 9002956938666584981512) (lf 8120901657) (lf 8120901657)) (lf 140204578791611)) (node (node (lf 120409073868939) (lf 8855274911780210950174) (lf 120409073868939) (lf 120409073868939)) (node (lf 4228341791) (lf 17248092168) (lf 4228341791) (lf 4228341791)) (node (lf 17114587355) (lf 115458251046926) (lf 17114587355) (lf 17114587355)) (lf 3490073)) (node (node (lf 127005338443943) (lf 7600842279266732589100) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107132035269) (lf 945840592800858138) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579047833768) (lf 9076897047244492931098) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490133)))) (node (node (node (node (lf 1613957) (lf 3178861) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678565896) (lf 8855364991469339918380) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 113813212455051) (lf 1157540563961659428) (lf 113813212455051) (lf 113813212455051)) (node (lf 1648379043718479918) (lf 9002920925262728740900) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7527046286980976582788) (lf 6420178585559972954128) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3288702993) (lf 9150666023434607001652) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 1157560359734657128) (lf 1728595) (lf 1728595)) (node (lf 69826975260727) (lf 137454926381166) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 116560313385092) (lf 6715398554930970476572) (lf 116560313385092) (lf 116560313385092)) (node (lf 8120639529) (lf 9372062994310682837068) (lf 8120639529) (lf 8120639529)) (node (lf 121510733439131) (lf 90169349013516) (lf 121510733439131) (lf 121510733439131)) (lf 69826975227967)) (node (node (lf 10551960982613844549658) (lf 6420241649148895789096) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 96718788214909369626001440) (lf 17248124940) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105561) (lf 9003083042754686468110) (lf 2105561) (lf 2105561)) (lf 3424553))) (node (node (node (lf 110510650499207) (lf 3277173) (lf 110510650499207) (lf 110510650499207)) (node (lf 8560118009301034123400) (lf 8043591159733843034158) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5167996941) (lf 1071947981584711718) (lf 5167996941) (lf 5167996941)) (node (lf 9372022478413690945710) (lf 130853024677926) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 113810124955783) (lf 8043555114444149587984) (lf 113810124955783) (lf 113810124955783)) (node (lf 12483739828) (lf 9150485882748046737466) (lf 12483739828) (lf 12483739828)) (node (lf 119311307530437) (lf 7748272096877392019464) (lf 119311307530437) (lf 119311307530437)) (node (lf 2039929) (lf 9224471042715391262824) (lf 2039929) (lf 2039929))) (node (node (lf 117659959279750) (lf 8043744272225569259548) (lf 117659959279750) (lf 117659959279750)) (node (lf 11585104751533025091610) (lf 9298276023513268551766) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9224362949183415074970) (lf 135249326424076) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2105599)) (node (node (lf 1319057) (lf 8043618178033072422952) (lf 1319057) (lf 1319057)) (node (lf 9445588753034933305504) (lf 1157516373229092878) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16443547845) (lf 7453232287984164061210) (lf 16443547845) (lf 16443547845)) (lf 3506491))) (node (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 8855355985369596788782) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197556239) (lf 1157560357318737988) (lf 61028197556239) (lf 61028197556239)) (node (lf 2007157) (lf 115461874925636) (lf 2007157) (lf 2007157))) (node (node (lf 82208726765350394861289480) (lf 7896125277042280857616) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1482917) (lf 9298239979323086733370) (lf 1482917) (lf 1482917)) (node (lf 135804250415315) (lf 8781532959386884407304) (lf 135804250415315) (lf 135804250415315)) (lf 68727732068411)) (node (node (lf 50031738724379) (lf 7527046288075924013086) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107741) (lf 725156514947497992) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 8781388847497343172622) (lf 14832803997) (lf 14832803997)) (lf 3178765)) (node (node (lf 1026919682631073957) (lf 8043744278822639026216) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125908377182341) (lf 1157515274522755098) (lf 125908377182341) (lf 125908377182341)) (node (lf 1621361844068098120) (lf 135250265948186) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3162443))) (node (node (node (lf 95117487743115) (lf 1144027568137027662) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318524477583) (lf 9298140893534214635566) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465169) (lf 1157540566511796298) (lf 5436465169) (lf 5436465169)) (node (lf 136905641074869) (lf 127556905664586) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252833928) (lf 9371864807339775852568) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819292327) (lf 9298239987019668127816) (lf 12819292327) (lf 12819292327)) (node (lf 14564384921) (lf 9224479997138087886856) (lf 14564384921) (lf 14564384921)) (lf 1144052860663447738)) (node (node (lf 981886983818403978) (lf 7600959365160463040542) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228243487) (lf 945844441561317384) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 135249460641806) (lf 14967038111) (lf 14967038111)) (lf 3440925)) (node (node (lf 819750800968704134) (lf 9297942734051098345516) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128106595131529) (lf 1157559254988521498) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250187) (lf 107763145932836) (lf 16846250187) (lf 16846250187)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p29069 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9543d582469e270ec41dd826304ee27fc7898f5984aa3092789c7450e7e3c4c5004f0f8b72170408083b10776098c1db81e704721d145ef8f0f17f53c4e4fe861513ea106c4fb4f079d9216642c886fb0a720f0c0f585b69dbb07ac2cc85910df614e476e83c31d9216da76ec1eb0df616642c8853907863b2478987410e7e1bfc19a85bb0b7e3c1c64e8edd19353c1e19a85c307620eec13181e707520a342df8f59194a195c76b8f069eb316ec1db83bb03ce170c11c87450e86190c13b8a83135e27fc2ee8a5f07aa2962789c1e70e8a0eec1db83b1192616dc2e185bb183e08e41318c911e1f083c12a864313493b2637d81eb03ce1d0439f83bb075216ac37f8335051a3c3c64982771d921eac3a588111e2232547ac8f1319213d662e48eda9ea70f0c00d844907d13c3e0f587410e7e1bfc2d587431e1e3d4a7abc25503963d5679287a69ea73d4c32b810117fd3d4e19a85a910221d2c3d581011dfa09327a8c4b507a1045e08b800c9e9f009400647ef8ffa1fba3f6c5a9102620bc3f64f4d84ee09227a5c5a91e931e5442b880e9e8f083c0e44f4584fa07c27a1ccab096a317a37dc1eb0e821cfc29786fb0dfd3d0600d800c9e7f00740904f3d887e3c8a79dc4c70d0d3c9642a87868ebf21543af4f239e6e105a53eca7d0fc53c8601f80fc8df71bec6394f1781ce008c4d9c05f01911bee37d83350a1226ca76fc6a115152a2618486b893673b7c2d589b314e6079c1d483bb051a2a242e4827718e231d4789c6431e452a262d589b31e2e29ce3a1874105c21a2251fc8151e3610624d9c5ab03ce0ea41dd828d04ee3b243d5874b102228fc78985c91e7226ca51fcec90f5e1d343f2827707620eec13181e707520a3420b89ff8e8a1d0479089fe8df70ea40f383bb051a0cd41e285090b4616642db86fb14e616f42dd845115123c941d883bb04c61d143a08a3f18353c967648a751e3f1ebc78dc7fd0fc92a261d883bb04c61d143a08c0f147f09dc51f4a7383ce0ea41dd828d0a123c6c54482771d921eac3d7874b0e9a20443f28f3914ea3c942df8a731e3d3ce660d820f19053c96607820f18a92a2628485c10b8609dc76487ab0f5e1d2c3a688110fca29cc6438c5d14eb10e420b4a738e861d0439f8ef514e62a242d48f250cc61ad42558a7494e71d0c39f8f390b523c9433286b5095629ca79cc6610b513c8e3a287430e823c8a79bc7e50b521d3440a49b383ce0ea41dd828d0e8a1d041db83b104c608e413b89af136618144cf4f1f984a083c64e46fb878a16dc64283350a121d0c39f8f1f0df5269e073840a8df7079c3a183bb076e0ec465386fb082e10e462c85c30b7e16ec1318c230472329464d82550d82083c4d346fb994e1f8c3f2874b0e9a20443d78ef51e0e170465241eb8e821cfc2ff86fb03d61c02793c7490f2a3b9e79482c683d707ac28481e707520eec14685b10b5a3c9c40788110e921d2c3ca87ab0fc6105c79b82771e5a3b9a79bcf2104913cd621c8f33882e0f44798c7df1e5721543e84f2783d616642c885390a12079c1d483bb051a16d42d885ad1e563cb479384170fc21d243ca8ee783ce0ea41dd828d0e8a1d0c2d18591076211bc773827517a207bc10385f31936083c10a8c23170a008c00981e104ce3cbe02f80e701913c9e3a1873f086a10e421f8c591756006c1f484ab098e1ad46528ef5194d3b9e7738f269e5b0bb41634f2b8a120b1c13b8f270e921e54794c2ed03e13c9e3d487e10492105c790c7450e82181c3048a8483d716642c8853903ce0ea41dd828d0b6216b43a1873f190a09dc0f58f131e3f139435a4f139e26322a0f5c80f10221d243a587950f560924127825504b2306c5d08019058e0784176820703d53c4e3a287430e82168c2cc83bb07623bd464386870d12131c22882e11836098c51fc25513ea27fe4ff860313f91bee2ff86fb0b5a0cd41d485b10e7e1d0c51f86b703ce0eec14687451e263c7c13b8ec91e361eac103874b0be620447908f258e8a1d0c3a08cab193e190c791c5a9150619845424f219dea31d278fc3350b5a32946538ef510221d2c3d5824b1e0e093c12c8bab00323c7616f81e49e3709dc7648f198f521d243ca81ec9e2f31d477a8c769e2b00a40064f138b5a3c463a187411e1f0b8c3444f0d801e16d4785c05f1e13008c0064f079d92092c782c25518453c0e02f800c9e0310e41e84ef784aa072a77ac6530b513ba6766824c947f16b43a0874307520af434482ed066a079c1dd828d0b6a168c2c88a3f1dd23bd41848ef7096204cc09a846f04ee09d46538bd10ca6033c2d4805f10222eac3a582591dff1eac1254efd84ee2ff277bc2771ded3bee2d48ed504993be642187aa9def2ff4642851319253bd617683351d9f3b3c1264ef383e21d2c3cb4ef185da0cd47694eef8ca63bb63a58eeb902216a251ec7430e8228f4535866d14d93ba67698ca49dcf1d243ca81f0947f16b43a087430d1228fa772c259087e285251fcc7503ce0ea41dd828d147e3b8e13b8c729dc3181c3048b469dbf20443a587ab1d9128fe3a18741147d3b7676486571dad3b6e64a8c971926194c76ccec91daf16a476ac7ab14fb210c4084a3f94fa29fc3368a3e9da709dc768cec91d9f07c4766c7a91d97215c3ca4ec984ee0932763c27719353b1664982771875) (q (ReplayFast.packedGroup 6 0x13bc0cdc6cb1092212c3a887530efa1da4401818901c2162c0a9819b01423f144b747a18e7e1d0455c900b0e862adc39a83c707a62ac433584ef0a921e842ea86cb10921d443f884bc8f431a4401785a30b3e102a348c73f0e862adc3a28ab50e822ae42d1859f07760edc3d085d50bb226ec7cb840d0482181430185c314062abc0e783d3151e1a443368b869f2f1cfc7cb8aaf0e7e1d1455a87410c062ae27cbc73f0e8a2ad43a18ab70f4217644dd804f11aa014447d804b0086402480388770b4616641de83b12022116c22b83d307aa3e5c7cc8a0300de24b480ac197202701a40064f978e821cfc55c8743156e2ac43358745156a0eec1d88bad0c0a1a447cb8a02a0231cfc3a28ab509161d0c55b84f7036a01b4807c0e5201b1da43a990058ee605123d0c73f0e8a2ad43a08ab90b461664302860314062abc80587a1200a116c036808f0126235449681b7054a15441af90010ece1d443be818aa0171cfc3a28ab50e822ae43018aaf0c0a280c3a18ab710ee0eec1db83b1063e0c8418d9009137623ec54781cf1f96042c135802d010e00323d0c73f0e862adc5588741157219ac3d08b83170e16e434347a18e7e1d0c55b8ab109de1d0455c866b0e6a1b2c42787550f42212c3a987690e8a2ad43018aaf0c0a280c2d1859907760ec4803900108b609ac1ea83ff0382327410f8691039e26ea800c06d011e23540db9000a0130c7c19089bb00a223ea803c2a3054a26ec02788d4a00b1cfc3a28ab50e822ae41e990038c062aba800c48b01c93ffe28b8c7e9ffb1dc40a1485f90c2217a7fdced704953fe62d183bd0776023c07f4ff79fee0f423a3c7470f0e072a7fbc7d91d8a072a7fac79303dd3fce3c78f638ffa1f5a3c8c7911ec60f427ccc73f0e862adc3a28ab50bae2ab42ec89bb00a23e6408f47798eb21de27f8c0651e293fbe0af86e1180d3fb62a8818a9fd716a43e8863d90aa203231dc63d0b6218ea7f4c34d058d3f9e32c85a89fcb17045394fe380ca06027f0c3090d6d3f7e2e686349fbb0d340bc4fdb834605ea7ecc06100193f5e2d1859f0036003c2064fd580060f14257811302f53f4e3a0873f0dfa14cc0f54fd187760ea4016802905153f3e032800c9f9b15640b7819682e70e1c0b981ac9f970abc0e782369f7712547dd4fc99f46062a7d5c5910e7e3eaa7e3c48f001a0f042024fc5875216440d6486782da0032390c58b0e42219c3ff4fc38f660b427e0c1bb06ca0e0c1df4fbf8b7a078a7dec2a704cd3eee1e984049f730aa4030800d02f23ede1c28fa08ca31d1424d8650973707d411b4b9997322e6c1df4fb58e8a19427d9c7c5073d3b562d48ed5049125fe321861e92c725fc05380a512c525fe4bf80a314ad3ec611b82410b9608127d7c3c107cd3eb60e782409f5711c423b85fd0c6d3ea630085b69f4f018404a480b8eb2202a7d2c75310953e8e2c5877d10c220027d0c1f505153e7e0dd85610126065a403c757100e162a433c86910cd389671285131c45141e28386d09f3b303c60683be9f3716ec1f342ff86920bfc16345ef8bde1b4a7ccc2af06d23e5e0e78260985330a461583be9f2b062c168877f1f2721343da4f918b8611427c7c72b0c6d3df61e08f7c9f1b0b7c08c4f1f882a3c7c1254f8b85fe0efa3f4c7e90f293d262d48f4903d93e0e1af8f829f1317342db4f878e4e173435e47b990d21ee27c2c5fb0b6d1c9639b87249f071ce42a8839f03161f147c0c8610ef91f2639e8647073e20d441b87c89eff1ce439e860c9efb13242574f7b908621623fcc58b0ff221a43ff4f798b8216da7bbc7a7103f215440f4f759e3e105a7b9c747103e182a7b8c7450e821cfc598861716553dbe3a089ff14c1298e3a287410e7e2a34543860314c53d8632a85a893870eec1d485fd051927062d18599004a003400a800f08b526f61dd83b10042006c135474d8e8a1d0c4e189bd0bae27020f5c1e70e8a1d0439f83bb075207ac2fd86fd0dfe142419a8f610c6a18dc22e826d051611ac12687af0e9a1f9420c8c649dff20443a5c74b1dfd3db6136824c9ed709d41264f699dea2ffa3a4c7450e7e1ea43d787490e9a1e543f281ed083209b422e863a9ecf0b7c0f147939e4a1e4a7b2c14902353b2602f8f408f631d143a18ec88e9f1d3c3d84f638e9e1f627b0c1eb0bf61d0439f86ff0b8e31c42e68c770b560cd437e85091ec209343d487ab0e921d2c3ca881103da3bd41078c7514e6305a7b0c5cd18ee16ac3a2873f04da09d431d8bc508ba11ac63284190fc61f943a5874d10221ebc77a824b18ea29cc7afc255182d3d7620c8f1f04993d6e3a7879c8ec7215c3b14f29840e08541078b89184e3c3e00981e09e0f171c2f84efd802a003276ec01d00193b6e3a287430bb617745594ec98bb6177459d4a71802a3c223f4c8570fd128fe51f85a88df7210c3f141eb8e821cfc0f586fd03d61d0439f86fb1d923b7478386ff14e22ff40808c929d8b1d3c3c84a71866a29c40f38ec507520eec1468745076e3b6c2dc85c1192208e460f8643041e26ba76dc1e71d8a09343d487490f2a1d0c39f8edb1e521ada538c1e707520eec14683350b32164429c87450b3e3c3c26b8efd0b7a09dc0808bff17ca2fec25a864314e13c4e0808bde9dfb079c1d483bb051a3c4c32b85a90202204477e8bdf0e96) (ReplayFast.packedGroup 6 0x6c418a837d09da15ac34d88e50aa20d7c7c18fc901ba2e22179c06d002e1d1439f874116a6220c3a18b510b4616641de800d00be018403189d91f8a253c4cc81b30aa240243bf87530fe61e04179901500823f0c0968451167a0f1c26a84ed097a2cda3c0c7410e7e1d145a9874316a219ac3368b37021e2a823adc27b18810bce3a0873f0e8a2d4c1af855103661cd42cc859106fa0bcc0c4877b0f021d6c3ab878310ca067c38885690daa14f45a442f386fa1cfc3a1874516a20c543a08b5306be154439a85990b2205645a4853d0daa07ac38882f310ba1ede43487b6a02b1d0439f874516a60d7c2a883bd1f8a26643a18b510e6a16642c88bff17a605640cc8b490a7a1b540f5871118862174182875b00821edc18a82f282131d0439f874516a61d0c5a88109156a2cdc335873f0e861d145a881290256010435c8b3d0d3632aa4ecc7410e7e1d145a98085010627640704fa39f460622808c7450e7e168c2cc83bd07760ec4229842300ce01a420f8b4901f6065c7e28b2d11ca253c4cc80a502b22eda806c8510eef20243bb4ec79d8e30f2771cee31865402e033892c9563176c558430d861a1ada804c35f03152a5e54b8c4c963f17c402185f295db1d1439f8aed0bae2c7a576c7450e7e2bb45804fad87760edc7d650078b320ef41d890150235400e3b9884d1005400643487829ffb162c3ff875b0f06067a7fcc14912093fce0a388770315210642b88409fdb0b8c7e5c30505853f0e0708fe5109628727ccc0611f893e560a4813c952f2ddc1f88c70943b1d143a0873f143a2a5c5a94f0980322d0e031800c963f17744f44b1b8b82078a587cc5f0872322a576c5d913a52ad63a187410212041c3454ab1806a2e0a557c7430e821cfc5aa869b16852ab63a0873f0e8a2d4c1dd83b104d62a5e3038a3a943b1d1439f860313b3182451a493b8e8a1d0c2d1859f07760edc11b84050b9617c247fc3ff07c923861e88ff303911d9e3a287430b9608ac2f9435b808e01242fc40e181c2212c55a40e185be1d0c39f8b1f0e8a2c6c07089d90bb2280c00c874116422a5c0f1866d0b8216f464e40e183821cfc3a18b1f0e822c843a28b1b0e6a038457684f30bae181450e81cf152e19b41ad831b0d9621243a88fc281c31cfc3a08b210e8a2c6c558873f01c2014447f804f11c21d0c58f8741164219b478440e19406006439f8743163e1d0459080e10cda19ac54b8b0f039e04542d183bd0776027c04e805f01f90386501801900da07043a1873f163e1d0459085a3077a0eec07088e101fa017c3b3893b013a15441af81cf152e0c6c4c2c1b31f291d9e501873f0e822c843a28b1b01162ab2070c73f0e822c843a28b1b155e1d1439f8b1b09160a940db8a0300da07043a18b1f0e822c8439a8a9706b60c6c78488ff05a21ecc3da87510ea61d9c3e2877f01c20e7c4c28fed1275261605087430e821cfc1de818d02123f14345898503322ffa784c7430e7e2c7c27b831b0e822c841ad81b703820b443d987511ff92ade2d1859f0086102a55ac73f0e8a2c6c3a08aad16412ac654b8aaf839e2ab63028a1c951f168c1de83bb009e03fa53ec5bd0e8a1d0c2e582270be5280e1d883bb0e7e1d1458d8741164218141338a1c937716a453e8414925b00ac00648fb879a23567f981c690ef1df443087708eab1d5441a484b87760ec413147dd8e8a1d0c2f980510be117e62fc85ab0bed1f6e41b87da8f4b0064006475987821d1439f83bb076e17543d285d70bba1d644f447a58baa0f043a287430e7e0eec1db8b510bb627b43acc3f500560034348c021090f005412043f587760edc11c823f0337004c78440418e7e1d1455a8741157221dc39f8745156a1d0455c90030e7e1d0c55b804111f60c840da8691155a13cc3a28ab503360fd404788d5054a403480043f583361cfc3a18ab70e822ae4425866d151e010447d83210e8a2ad43488aad0bae13cc24385a30b320eec1d8845b04d60f1c0e081cf07ea26ec3ee82a3043e1d643d2484b8e7e1d0c55b804111f60c843a28ab50d222ab42eb84f3090e1d0455c87350b4616643658603109e2abc3aa87db03360fd442583c708b5066e39f804111f61a44556802f00663fe446a404180821cfc3a28ab50e862adc3488aad0bae13cc3a08ab90e6a0eec1d88ab11406043c0848a8f125a0d6c18d86cb03362124135875103823f0a501c0410e7e1d0c55b874114062ae2558c73f0e8a2ad43a088771571280e336810f151d21de3028a02909701b439f8745156a1d0c55b8691155a175c27984870e6a0c84365884b0ea6066c0da8769125a022c46a82a501c9066e036873f0e8a2ad43a18ab70d222ab42eb84f30e822ae40cd860311aa023c55740418e7e1d1455a8743156e1a4455685d70e822ae443b8ab10cd6010400f896f87ce3e6c2df8c9c80831d0439f8ab90e862adc5588745156a1a4455685d710ee168c2cc83b70c062abc228845b00c601b43028a03011e024404988d5125a25bc18f8321063626ec47d8a8f001a01040168fca8d231cfc3a28ab50e822ae434890029f2f007c1f447a1802e0032348c691005e168c2cf87a10809066e3a0873f15720d7c2a88745156a122c15281b70e862adc39a83bd033525be3a0873f15720d7c2a88745156a122c15281b70e862adc39a83bd0cd6))) (q (q (ReplayFast.packedGroup 6 0xfa0fac4770526244a01fc0d50e821cfc3a18b55007e2c1c2eb8c710e7e1d042d183bb077a03f4474803f0e8a1d0c2c883a90bf2179c23b891303ea0a4a489c7410e7e2cc406a8a8d0c3225222f3c7450e86179c2fc403f8e8a168c2cf8913007e009420585c71f561d143a185a30b3e0eec1d4840b080a16ec7d085f292271cfc3a0891d11d22cc44898fd112931d0439f8b310e8a2a3431d80a717a124e641c892b90121daa48ec3bd0b460eec79049138e821cfc06a83bb0752184c30c8a8d005a0a4a01fc5a30b2211da01ec7450e860ef42d183bb01fa00fc01e85f8828b06d40a2490381020032472c44108b62c82460c0110019226e085800c910716e42e485b690ef02944ce486381aa1d0439f85a30b3e0eec1db8241081627bc5588b0690bb0954610484980c21e823f9c01f00191fc606a87410e7e181403789508fa3166422d47c58b7e21da3dac1b5064213dc0a1900d0d951df63be894912720594489477d8efa25f40ac8ada8f672ff43218bfa8f0b0b8c162478182ca301a3bfc0d50e861cfc57285d9138d1df60af815713251dc62df85b68b071cfc2c1892a8ea731245f18751867a092a2c1c7410e7e2a345408fef14a915260af8c06890b0cf452a43e783d230f206ec0dd113601d446040dd80e201cc48e40d587ce00941d880dd0b320ef439f874501aa253c1f38011032e220c168c2d100190f9e24280dd07ce1d4c5d643e78b0603742cc87410e86168c1f3868b09aa116a1f3c7450e7e03742cc80d5129e045459b85490ee21d0c5a88ab512060c8427b8583090a220c39a85a30b3e116c1e385bf097a0f9c3f8840b0ea2175442486ca8ee31d0c3a0811102261a2a3a9c5830e7e1d142d183bb077a037407f88e5090a16645c380d317a61d4c00f845a8ea71cfc3a283bd01ba16641d880d5129e065c03288831e29160e06e83bd0e7e1d147e18485175a168c1dd80ff11ca2e1c0698bd30b06062a242c73f0e8a03544a7874116a61d0c5a8866b0cda12122c1c59901ba0ec41de873f0e8a03544a7819700ca220c1dd826b003a3c52276c01300190e765f8843f172103663e883d081af0ec41d485ff069d035606a87510efa035c39f874501ba0ec41dd80d904d6096451a439987760ec4070826b14390dde2e183e685a3168c2cc83bb076201a40d0c26708ae062e50e80e081b3070406a87510f661d0439f874516a60d7c3a18b5101b20b7c55040df89ca2a2206dc06700190366336831b05a1035e39f87450e822d4c1af85510366062a06ac73f0e8a06cc3a18b510ee2035448184f70642050a06ac0dd0e7e1d142d183bd07760354472814901fd035639f87430e8a2d4406f8b3d09da20043c2874116a615440d980dd0e6a03541cb8315008204940a489990ad6162c0d080db01ae2d8206ac8490e7e1d1406a8aa10e862d4406f8b3d09da03643e2874116a60d7c0d98735073e1e04363869b008204944cc8377057a2b8206cc7450e7e0e74150829f13d228d439f87430e8a2d4439a87810292036436540df8e7e1d1406a8aa110921f143a08b5306be06cc06e874316a21cd42d183bd0776049c096899900820c541be839f0f02052408780ff166e239427782a1053e1b2c4f48a3501b317547d640d58f8a1e143b887410e7e1d145a9835f036603743a18b510e6a168c1de83bb0636037c48187530b0613b459e8127025a2664020837d073e068405080fb11ca03643a2873f073203540d081271331036639f87450e862d443a984f3160213b459e85830ee2037c481831b0f8a1e143a08b5306be06cc06e8735024e04b44cc804106fa0e7c0d082a101b227a40288b608ea71cfc3a1874516a20c6c3a08b530cda1cd442486cb0ee2037c481880110ba175439f87430e8a2d4418d874116a619b4164835f0aa206cc0c180dd11061cd42d185990b220ef41dd83b7029203fc4728071140626145808aed091208fc120858b005a070400e8f3f001a0b4480887b509921d4c3bf8863030e1c440a9850f0fe526162d1859f081a007c1e9812090bb175439f87430e8a2d4418d874116a619b41af855101ba0eec1db8985029207045b08241043227a206fc31b036613dc0a140dd8e821cfc3a28b530e862d4403680dd120606d427b832110ba1cfc3a2801701be220c4ec800c96932fec3608c04965b1d0c39f85d106192a1e0da8ff28a931d0439f874516a615442a4894f022a2cda43bc7430e823cea432c84d0ee51fde3fb87a090bb253c2a8900910ee050a3e3c7c7073d1fde1de805f1f311fce36a853b1691037e06f80290b460ef41dd802501f9037e01280de8f071d1439f85a31f5618ea06fc73f0e8a239406e890301be2c040198b768bcf1d143a1873f07760edc2e385f10b5a16f45cd863681bf00a43a280df0b462adc2f383bb07521e0c7d08faa8f07037c39f874511ca2cb40848a87014e2f12084c3bb07523e8206fc73f0e8a239406e8903036a01b44f48031054200943c187530ed2039406f80a102111e0e018873f0e861d145a8832109ee06d48024757836a403a242cb37022a2a82179c7570fed042639f87450b460eec1de80fd11ca167c2c8847f091212145968b0101c211c4224840481bb01b43a0873f0e8a2d4c3a18b510e6a168c1de83bb05e6048c0128129025600a4084899900821ae459e80fd129e) (ReplayFast.packedGroup 6 0x1cfc1de85a30b320eec1d883a900ba0a445e88bc900c601a407d8b8d032e240c12c80dd129e1bf4211818b0eea285a4a7cbb70e7e0ec41d48bdd069e0cf44f98a0d0c36281a06ec7450e7e03744ff861b0c2e287a481c3b100c60eec13347f58b621d143a0873f0b4616642078903178a017c22b894f0fea1bfc37e83350a12259407084170fca1ff43d7824b049a25f430d8617161525f612c8baa92cb10fc5cf4951844a07823fbc43f17551fd64a7859907620ef402f8065032e168c20784570b220eec1d4834f0a7a25440708965114a1fd446c861b051a02e42e887f68feb1d042d1840f0b32115c07087f5106d2596070874516262b045848615110d254620785990b2214f41d883bd032e1d1439f8905073a0cf428b8ac715aa24c456d8a090c2a01d45d5494f80ca017c2d887450e821cfc2e785cd0c7609b405c87f703d61bfc37e8b97066a142421f8f7504991fde2078599076206842d184570e8216441d4834f0a7a1fdc4948949129e1b643738ac4929f1d143a08b130c0a2c524a4ca050dce2852494c40f0b32164429e85a308ae2ecc6038ee504b228140b2895e8fef103c2cc85910a7a1d143a089050fee0e7419e8517123b2b543028ad88fef103c2cc85910a7a1d0412487ab1086204448984110fee145c43b491394121b6c5164905887e2eca481c8ff00be2f1247fc3bb0762099a474cf750495239620785990b2214f420b8415114a236646c88dd8c36186406a48d98e8a160c30a8a5112521b9c2a448a597fa145c654488797fa0cf46544877980e30142888ef517f21f145ff4863918e237405488a490731df42e8871d191520de5d985a30b32115c21f87a2906b1d1439f898b1312185c4b247f78a2e2e443a085a30b32114c5f2843b01c21fd636c8b0c8fe316c43a0873f0dfe05dc37e47d1962a2c4c3028a148f4703843a2874116161dd630a8a130c0a2c323b9c5b10b461644238805c8ed7295c579861715dd1b2e4b188d880bb1d1439f83bb075218ec31a85cf0515016e02e800100b5051e0d9831d028d0a7e019829f00de1d5a323c5770e65179e5248edf14ed053e0a7811e88130c041638387026d101e203859d0811161e1b887168b0b12542aa85a689df1cf432344bb802a16ec47f43998b1a163c22b42d189f615ec24785a6854700a4062422b803a3efa10ec3c5099612ba0fac32109ee162c8018142811b008c076822d00ad00fe01f8029011a005c01f805f0e821cfc443800c811b0eec1d8808d04ce062a046c5a30fa200fc00f808d00be019c0d0c5a30b320eec1d881a0811b00fc3a0873f110e3c52040c45707c501fe16f8fca80fb005c08f40519e9607ba024c8170b5100fe028873f0e82168c1dd83bd009203f447487450e8601f443185bb00fe172c040803f0be102061dd83a90e7e1d042d183bd009203f4474859108ee0a44489403f8e8a1cfc3a085a307760ef402480fd11d201f443180510b761d0c03f85cb0be617541e3803f01aa122c15281b716aa1cd42cf85910c261e0c32381f3106a2ae441b83150732213c3ba87f51f762ce427786c90d961a4c557866f09d22a8c24f8143097624142a5810712a101fe028873f0e82168c1dd83bd009203f447488630b761d143a183b703ea08dc2e385f280fb1cfc3a085a307760ef402480fd11d2167c1d4807d081629f40fa85c705161e0a03ec03f0e7e1d042d183bb077a012407e88e90e862d5406a8b070bae01f45e78b8301a62e9a03ec0510b861cfc3a085a307760ef402480fd11d21d143a18a7d00f9014601f873f0e82168c1dd83bd009203f447487450e86167c2028051160e2a5c53e85bd00fb3c1c0fa40518b461d0439f859908b62ab4590403f807e1d0439f888700a21fdc4ce4051807e1d0439f8887002e2d0c3a0873f0b460eec1de804901fa23a42c88471166202945e2404d8892018c04b40498e821cfc3a18b5501aa00bc02485d70bb22c1c4f782a300a2013c48288e9036a0c8427b848b201e1cfc3a080d50e862d5402485d7160e17644f7804f11d2014402585a30b3e1754201803f009a01b43a0873f110e01f44a887f100e228ec59081cf07a6047a03ec3bd0b320ec41688196809b01b406a873f0e821d0c5aa80490bae2c1c2ec89ef009e23a42458051120a13dc19081b50096168c2cf85d508060a8c017803f110e0ef42cc85910762051c3b9884d0ed2038c026800d0236401c0cb847102d221dc598404d80da1d0439f83bb07620f4c03e404981020a8c63883ff011a1cfc3a0804911d206dc017804d10121dac072806d0e821cfc2d1859911ca313203ec26b164201cc51d404d8e7e1d0402488e9010231c404682a3005e1d0c5aa80d50e6a1e8c41c86470c2607d40f3822b13de0c7c10e4049810200bc01f87410e7e1d0c5aa83bd0b460eec02480fb009e01344f78905063e1cfc3a0858516421d0c5aa84f700da221c006807d00fe254451d854f0bcd16163a0873f110e240a046c02f0e821cfc3a18b5501aa0ef42d183bb0b0e1614245848311d22c8407d804f009a023c046806d13de241451d8951063e179e1ae8a86854703543a0873f05460a944f7804f11d102063a0873f01023fe20fac5a30b220eec1d481f481031d0439f803f110e05040088055001a168c1dd83bd01f61d0439f808100fe2874590403f804a)) (q (ReplayFast.packedGroup 6 0x168c1d883a9069e1dcc05c81a1083e114421a84150fc6210c4088c7b0fca1ff43d785910a7a0eec1db824302ee0cf43a9823917be2fec43b820f1345107e2cc85910a7a15242c18c7b0fe231943c0841e8fe31d040708ac50db22b023c0c745073a145c3038ad48b0716642c8853d048631ec19e8bf117ca10e44a480e08a9301ac2d985ab0b46167c00d83e5134e02620bbc26d0e8a1cfc31d845d0b9a16ac0bb41a1849e09b43a2873f0c7611742e681a118f6107c64586591ff5107e78f824b0f5e1eac3fe88430fca204420c851710ee0e7621c8be483430ec41dd826304da1d1439f863b08ba17342d58a73107220543fe87e518f60cf45f88bff08321c24373803e82ef29cc41c88150ffa1f9420a8c8d067a2fc205cc5990762164429e83a9069e1d143a085a30776099c22b81a10172090c0bb839d0db22b7c3038ac4873b1d1456a8607158105de12c8bb28173168c2cc84570b2214f43a080b91412282c50289990db2323205cc5a30b32115c1d883bd032e164429e80b9073a253c19e8c8c8173252450a8549123501ae2d887450e821cfc1de85a30b220eec1d883a90172028420f829100d61bfc37e817302ee018c213842301f6099c0c588b70e8216c439f806b0dfa05dc29780630fe207ac37f8335083e25f46208c93049617443d58ca71086196c775417782ee3192035c3bb017202841d4841f052205dc3a285a30b3201ac030806917420374642827b0b06115c5318259106d160e47f806b8172028420f85a30b221e0403584770b320ec41de8063032e02841dd85a301f60ea41a78fc505221d143a088350846246413d88d90b0620dc4648925149a280c0378bb2923316641d883bd032e2ff4443897d123225740ac8a08906b0ec41de80a10776168c07d83a9069e3f1414887450e82062c41a88b784f620dc45b88cd94d2181453648b78c2a23340528968906f27f430a89f6906b16641d883bd032e221c5d5897d140a246403888b680d71e041d883a9069e0eec05c80a1083e0a440bb8bf101ba3214646806b04f6261419e89ff010a292a3c0c0b901420eec1d88781106e03723c0c99d07620ea41a783bd017202847e283bb083e0a443a08599138e018c0cb89e90b06262446c883514da299c3c08a4c93131d046548887131123662c1874511b2185453d49e9849e107c05c827b04ea32a44438c41049617443d58ca71086276632c8eea938f0ec41d4834f077602e4050841f052205dc642806b010626124cec5990b220eec1d8853d106f018c133441f817202842d887450e821cfc1dd83b10752173c3b9805d0c62018c034841f084e1bf4133834f031620dc4c98275133a29443028a52933b02e42e780a10ee6018c3a085b100ba107c3188069084e1cfc37e83bb0762099c1d4834f031620dc4c9827508ba0b1c17681f10f361ff43b280af133a05943738c06933b1d143a08a7b0c0a29fa4c9c259172d20de41b827513fe27d241bc741189226745f14177817202843a0873f07760ea420789930ee60a444e380610fe205dc4f489d90fee25f413d883714de29b436c8a668fef1cfc3fb8a2282ef02e405083bb138e01843f883a9081e1dcc14889930e8205dc4f481a113b21fdc4be8837140609ec5264a0384861b6c53647f78b46103c2cc84570e8a284c50f89f70c2e1fda4ecc40f017202843b989d893d3271c47fc06111fd271e05c80a1081e1dcc4c985b10e821cfc4e386ff0dfa0cd428489d908321f943fe87af049a09ec63949d988be31ca4e3c3bb01420ea4148840f0b3216441d8834f0a7a271c4ec8a4d158e09ec45249d9881e16642c8853d077a02847e2845f114a25d40548a4e938f103c2cc85910a7a0ef40508fc50e821cfc443827b08be20d45378a6d14ce1e0636d878081731d0439f83bd0b3216441d883a90172264c4ec805f00ca019c05d819717422fc44f78c3703d60d3c29e8c8d13d2271c3be49ef8b4616442e7846e93d3276402f88fe93b302e44c985b10e821cfc1dd83b107522f240318069083e109c5c68bb70dfa099c5ee834f0316271e12c899d867a244c36c8a0a9327168c2c8840f01ba017c03280bb017a11bc2d887410e7e173c47f892903d61bfc37e8b97066a14244c5c43f04b223a2494c40f0b320ec40d085a308ae1d143a0859107520d3c29e898b1252264c4cc8ac30c0a2b124ccc40f073a145c48249938e8a1d0448e49299316168c207859908ae1d04121894f14c21b6c494498b881e16642c8853d0e82262c1ce89050a2e244a4c5c40f0b32164429e85a308ae2524494494f881e0e7419e890490731fd419e8caf1dea32b23facf69180903762d185910ee611d205cc5b10e8a1d0c3a0873f0fea037402f806500ce2e8441c8259129e321405c81eb0dfe30dc19a85cb0ba2092c6418c8b0f56190c42180d51462204434a85a89073019c032805f0b6216ac3a0873f07760ec41278261129e02e40f586ff186e0cd42e8824b14e6322c3d58eef190d02e60338c8500ca2fc42cc83b1077a017c0cb873f0b220eec1d4834f0a7a32344c2828d017220e24c2cbf1191a0cf42cc85910a7a1d044c2871d1916174461b82771313293c36c8a52930b1cfc06a85830c322b324a7cbf10e8a1cfc1d883a90b9e18ec61b826d03d60d3c6468903867a093479387a881bb1fd42d887450e82) (ReplayFast.packedGroup 6 0x1d0443b4045808a0c14022835b00d616cc1618bc50056042c00645e78e861cfc06a8aed0d36176c58245498d3227843d88af48217068c08540b980223ec2022c54906b6011405c83090bcd25a62ec85db14b5232654189af0bba296205ccbd1177e09dc18485c9179e0b1c19a8ee9119207b2022c3bb07521524146835b017201ac2d983bd0b46167c2c88bc5034600a4151800d12d213a4022813892d314c47ea495d8b6614c425845e7834600a42f3494f834604fa1adc3b107520d3c242835a925b197464b49038e8a1d0c56e8699060a2a9a1adc35b07620ea41a786e586120b1a276c277101d010e11c823f008613b2310c8dd0e8a1cfc564861715990d6e2a4835b0baa174a1adc3b107520d3c1ad8485860a0b1a1adc35b0b9231c21adc3bb0752152414686e507620d3c05c873f18f624b41ad8ee30c4231045f18485188d188622e873f12060b1c176862114aa1c746394621910e1c743108ef31055240e4818c04925b1cfc64d8bfb1d8e327c242c71d09090d6e03585b30b621d143a183bd0b460eec217802901920034044835b01fd247606a803f0c060382372c3b107520d3c2a4873f07762f745e88291179e2edc2e585c9067a2efc5ed82770e3a29522a4c5cd017201ac2d985b10b3e16445e2846b08661b94298854909d205d448e4813902616a248ec06b0b660ef42d183bb005204e400680c7008b005c02280fe8faf1d143a1891d1db62aa42ec8aaa8dcb16c42d9806b08d6173c3a2873f0c7609b421785cd07620ea41a782c705da00a400686e518922f8c623833d0cb23bea372c5c7086a07c43cd879d0f2a1ff43e088570fae205c3d486e50022007c6308a97079924763a28743136e26e42eb89b49233171c47fc06b0b66168c2cf84030816239600a8f4e91b3173c2e3806b0b660eec1db8239047e074c7a748c980d616cc107821517762d9c45bc0131e9d179e2d9806b001a0b0c085c10b026d05de19a82c6817302e40bb806b0b4616441dd83a90bce1744146846f0efe2f12452c7410e7e29bc53687f58db61b647ae47ab93b627742eb89ca8d371d0c39f8aed13d9179e05c8bc50bce27bc34d8c770fea07f41638335049a1eac42188111fce31ea414c71d0c41041608281368feb27bc035877e80831d0c39f80408fc71d143a18a6b14d2175c52b469b80d609b43bf45e7817205dc5e2806b0b4616441dd83a9051a11bc3bf40418bce010434c8697148d010639f87430bce010434d8a788eff00a40d180ce8dcb1b9412643f590ae20a20cdc45d083105de2e385cf0b9a1dcc1fa826d02ee323461b8c8b0cb2066c7a4417787ea09b43b985cd02ee1dfc12687ab108620443f147499956325c3e28c5e82ef17342e785c707760edc1d883a91942312465787490fea0cd40bb824c8e93173c62485cd195e171c65085b10b560eec1db83b1075214242a48335049a1eac3a48843041e20446148ef514e632b22a4c06b0b661522407cf4b03e10fd61fa8c648fcb203c2d4419b990601ac2d98f39042a066c5bd477f80d616cc19a8549858a00a40d1800d022205e21fac7450e7e18ec22e87730b9a173c2e3806b0b6631ec3bf83f50a921f8c40a88110ffa210c3f287ab082a092c41c87450e861d04304860710ef2d3c4f385dd15fd20e603585b30b46167c2018a7108151f8e2d487818cb231da2a4c7811dfe15223bfc335106a10643f187e510861ff440887af0efd20d637386e1007d1fd603581a303011dfe2d985c700d6173c1fa85c70dca092c12787810b521dfc2e685cf0b561d0432c86d7188e3ca44e24781849e16ac12c8255174e308400c81e08dcb16a436fc6e50dbe00fa2a4cfe7193d02e605c841f98f6107c2cc85910a7a0ec41d4834f034209343d58843102216a439f83bb0752196463b85d1051a293c3718a54883f16ac2e385cf0b9a107c6468bf1186e322c19e824d0f521eac42b88430f2a20440f68ef51e7229cc643441f8b32164429e8c7b0b9a173c2e383b107520d3c3a287410f0209343d787ab0ffa210c3f288110a92145c20f84168f0301ac2d9833d17f62f8c2a4880f1022215c42187950f5607b4124821504b22da45c88583801e3d3a0bbc7a90f56215c4218795102207b477a820f195a3f9461440b987620ea41a780b902ee16642c8853d191a2fc4642833d04ee237461b89ef0b0505de05c85990b2214f41d883a9069e168c0bb8c7b03421e0446e846f0b051e063a28741114a247450447538b6616ac00d83e48b071d0439f8ac7159a1b6456541a1867a2fb20bbc0b904da16642c8853d07620ea41a783bb049e099c131801902ee068412587af0f561ff442187e51022160c4728f9f0fe1160e2c18419114a144428b827717f20e745f187c50ba21fd22c1c7450e82104420fcad50c062b620d0c7450e861d04443833d04ee3f945f18bff0b9617443848b490f662d3a0bbc0b900d616cc5ee8ca904ee24b462440b9817209b43a2873f0c7611743b985cd0b8e0ec41d4834f0e861d042d185990342107c2288177191a2fc46418c8b067a040463f87c5190e1c243608ae282ef16641d883a9069e171c2e6877304da1d1439f863b08ba02e40d0841f086a164429e8741082a1f8c421881118f605dc2a4851715b62b6436b85a88a933f9c60241778b8e173c2e6826d0e8a1cfc31d845d0b32)))) (q (q (ReplayFast.packedGroup 6 0x1cfc40b41a18ffa1d920bbc0410e8a1d0c2d1859f07760edc11b84050bed037e0088f4e80d71964024405d87760edc0ea8238808b168c2cf83d70805010e2de85b68083017403585b307760edc02085cb03f607e400682c303a60044120404181be010402280a100d616cc2d885a30b2211dc02187c1186625a44d688390341010e02280df0eb616442d180a108ee0ea41dd82930082017403585b30b620edc0bb89ad06b6107c2ea80430fc50d6e2d887410e7e0d3437f4177808a037c3ad85910b46028423b83a907760a4c0bb88cd13ed05de1d883a9008a037c3ad8177069e0b1402e81cf109505de02085b10e821cfc37f86fd1fa625a41ad40df80ba171c2e787b080bb01742c885a3008a02842e784770b96274c06f89690f821eac63840df80ba274c1dd83a9008a02842e782910b96037c2a48c7081bf01742e785cb008a037c13d8c9a81bf017402089d30b22168c02280a10b9e11dc2e8806b0b6616c41de83b10752179c3d587c1015223744d68887194e3f141a789030e9a176c4b8405d80ba010402280a100d616cc2d887410e7e168c2c880df08ee05dc4d6841f0a661bf220fc5910b460114050847707760ea4145875b0f8231c42e4841f19162294657441f8b22168c02280a108ee1d0c5358735134e236420f8a65057a04b451e87b511f105de06f83a9076205dc4b4834f03430b1c17680450eb630cc0f8879510ae1ea463d81a10eb6093220fc7410e7e29bc5368a4d0db631ea0bbc04501be1d6c02085b10e821cfc3e081770dfe1bf47e9835b866a14247ae8c3682ef011406f875b083d037e02e85c718e10376176817680bb01041dd83a9008a0284145806b0b6616c42d1859101ba017423b875b1362246202ec05d0baa0eec1d4804501420a2c2e68c4704ea22da06ec5d501be0114050877312d20d6a02ec6930baa011405085b101ba01742e940dd808a028406e8969008217541dd83a9008a0284145806b0b660d6c4ae8531095e23fc2a488b10fae04cc09a817b11b7044c00647d78082175447f85e700d616cc2d88531086212bc3eb869911b627441ed89c1152d274603585b3008214c42578f4f09922a5a46dc7430e822c0c36c8afa86b717541dd83a9008a0284145806b0b660ef42d183b11f8a0d3c47f854911620d6c07e89dd1e9d22c613a8c4886b715243a1835b11b6175c2ed88b091b70d6c2f387430e82274446d49dd877a168c1dd80fd001e03ea4edc64318e5274e2e5806b0b66168c2cf84030816009c77e49d183fa176436d89d0939b1b0435347ab8e8a1eac4e685dd0bb22bba4e6c7450e862ca42ed8af081bf01043a1873f01be174a4e5c21503dd26c63e089ad8a6210ca4d3ca450e861cfc537869914d525a602085b112af1d0439f852f0df92116417884490b720bc42d48b192ae028c45849198e8a1d0c4d68a6b0bb229a246cc7430e7e29bc34b8a6a87cf14d40f54041808a02842cf859107760ea41f385cb0b9e1744274829118e231cc13d8c77008207e445bc8ff0a91229e05380a9114d15263a185488f571d143a187aa902f14d437e41fd8e8607f43a6479d840e3d22359c7430f390f9e02283e70b9a17243ad88170d660b1c19a8c330b6601ac6388ee903da08541078b77116e305a41cc3b1075207ac1a74817934e0f9a3e0c9cb18e50f9e1f38c768a9315244b489b10bae26aa3cec83913ca175c4e643e78b3e16442748045014216c42d587410e7e0eec1d4828b07ce1d6c02082ed18e630cc7a2879d0f2a1f0442b88170f523dac19a86ff11b229cc63d8f6118e923363a2874111991d6e13a875a87cf01142cf859109d2171c1f382ed0f6230cc13a81f10f2a215c3d488d9138e16ac19a82bd048a093c0ef48d99ebe09223d8c06b0b660eec1db8239116e08fa1f3c9190b8e0eec1d4804501420a2c02082c311b2274c3eb87b107cd274e13a8c3c9397117c63249c785be0b124e2c2df058526e63848c74930310e479148db9302296c05188da8f631d0c2f386990d421ec21f3c7430e7e26e42f383e713a526e634c86a115e91e1e0e5863d8b5218f43c349b78f16071a4dac9b51ffe2fe24dac5150a222fc24d7c7450e8203545a386db15a9204632a87090b521bac7bd8810934f1d0c39f8a888ed71d1439f876a9057210c415499d8cb21c7442c41178052045a3e9cecb0fa51bb632c871d0dd926267f583d0930b0fac10385f890b31bb47768858929f043c09d48c990223d8241cc7450e862be45a285dd13c515263a287431191073610781cc83fb176455f41f78052253a023cb2f14d6185c5944045808a011c2e88984808f01144c48047178902e63a1873f01aa2d042eb8af6808f167c2c8804709d200ac2e58743107226744d380b903fa07dc2f387d70d4215223d8c7b113c102e618285b300d600341dd83b7058607fc0e980b8934f1cfc2d887410dfe0d342e58c9102022fea4cec73f0b621d0437f834d180a011c0808c96808f1cfc2d887410dfe173c2e586fd066a168c2c8852f08de20e463b804704da07f40fb8c710bce1f5c34fc69f1df5011e2d9802b00d600341dd83b701920c1416181ff03a6011c7d84989808a26162d8873f0e821bfc1a6897d83d630ca34dc69b188121de22e826d0c751a6e1a681ea86b7179c3a2874302161b6c3a68add0bba2af2085c7450e86) (q (ReplayFast.packedGroup 6 0x38aa42ac4b307d11eee21c89ba86a317ec58043158e361aa4351831505da0dd436a81cb038e0d4414c833f10aa1eec7d94b018b8e2be251dc2170b8e17ec2d48f631e3628ec57dcaf91c55230628488c095f30f042dd85b6958705240088058901f3cc420a421793c2085c56187e51dd615247658ef91e4a2b34080880f05da3fa46d5480f901e09d457bc0291ab92b0e77585491df23c94707825510852ae677582751df20922524c20d1e91085e36a85fb15721f942d48eeb0a923b2c4208f631e363be440a8f25157e2b345618a490202085c7f4834d05da1aa438d87050a122bd620b8af3887237fa524cd1f1bfe10e420b8513149236aa561c7e51d963bac77c85491e4a2b342fd85a91e36205455f8101158636aa578c3351ed52bb62fd85a91e36205455f8d1f1232357413a8f6b15c303744074acd841e095423981c504960bb416482c1866a0b0210bcdab17d62f9c107825508e60714124821704952b0e7f489e705da11cc68f4ab98bf62ae456187e50b5221047b18f1b0202148c6e68acb88722b261e88ac5894a105a291cfe910c20d3417686a90e361c1437f852306da0b8c38c4ac389420d2a560cd39123235e255cc5fb0b523c6c7758ef9102a2afc2a48f2502022ae255fc259087e230455ec509082d2ae655c8db11a2e095412482751232356255cc8610592279c77b8d20956b0954558c27504912abe51d8e629183092c308833511812ab621a84d513712aae01085c3049e2aac10381e09497292c5294aab886a181c1f283eb0bc524ee01085c3086a26e41f284b307d624ea554c1011b912a9e2d78fd895471b0433b4aa183460a8a546c07f148d2a261a182c4869739846ec84390a263c8a1a2c345069529de1738223163512867308a770b523d8c78d84a094f311744dd48578b86215a1a5c34b077d29de21f84391a72279c7304a7385d20792537c335049529ae2e7828104420802533c2c903b9298e0698078948f291c5314a6584aa28f2531ca63020227dc6d94a639dd63be412a8a6193fa092a52dcded03960b244304a47805a291a52bc2e310c1294e2e7820504020bb4354871b0c7e18dc24882b71f69291e7758ef9148e292e13689fd049929264f38a3b1bfd291e2e789fe8faf1a942f0871b0fad28f610c81c6946b09547758ef9049209b42a48f25005a173c51a4a3b8872128625083d0946b080450ec207038d284e2848702941b01847a0480b84921054307826d1015282e102820304da081c1248a079eaa071a501c26d0c8218e24ffc305040927f619a848493ef0c147f449ef8faa27b640a861093d3071c124820704da08024f3c06100360f04006477187821dc24f1c6c10fca210435349e190d225bc4e849d386c6099a4e8c1011b79191632282510c1d270638386410c1526e62e183e893630e940fc826d066a09324d6c2e110c1269e1768fe892e3170c01083e88943128420b496f85be21824b4c02519ad257612c843f0c2124ee36086730c06177a434c83f1bf921861a682c490af00840f2430f80c206340bf421786f60c3c10b48559fd22f8210bc351067e1ee440b8217038d210e125882f866a20ba0cdc509033520fe12a883b9dd63be41258787066a0b24162482f858a0b240e54489831a005c090429f8a1223020fac489053d02061e08080836b06d40fa4823878225ba40dc0411f55202603489ac828f13c40a3414f8022053a3fec2af1f6d17be3a185ee8d931cec3644189836606220c3c1b3030d1c8e39b87228d8f1cec36340e5836e03920a1c1b502851c4639c87108ff720243fd47618ffa1d823aec7fd0eb91eee43087ba820721a40814819905e20fa40ac8431045201642b881a9007215441d480190aa20622d4c8150b51162e402858a8fff200c2c547cb9002162a3b6c7ff0b150e7e3e5839e82071db4081492d8e8a010439f863492330f04764419f8362067a071c1b701c5191e39f86468a0f1d0c28345878e82161a026c01b00990dde010837692070d8c7de408d802602323eec0410fb923fe1e08f968f0701043c148f983763f320b9c1b902e523661e08f9a919b23747b840ff837e03fa07cc1bf01f103f60df80fc87cb0f041f240fb837e03ea0cbc1bb032d10be1e1842e8c9f1d1432743e387820f8a1f4c3c107d112b61e284ac87c30f041f044af878a12ba215c3c3085510ce1e18432885b0f0c2164431878610c238cc7410e311b4e3a186d28e671cfc39946d18e861b42367c7430d9d1b363a186cc835b06e40d647318e7e1cc2397c73f0e5d1c5e3a087168e2b1d0438a44bb878212ea426c0251f291e7e426879e91831c1c381480b8c82117431c47cd873e162c40587cc916f083c458c2550bed2296080833e83d307a40e347c3873e0cfc3dc87c2902f1f0c1cf47cf873e1f3c3e6480d8346031a3f1c05f01ce02623ebc6410c6d1dfe0fc8daa88f30e946d54473841e07ba1d2c0650efd0a5623c858f08e50a3e14783a505291ed621c83cc8ecf29f402087450e8617cc3b3893a8f6316e44dc4795804623023b9c43918991d9600b845a8c7b196449645f78c7a071a2a4c80d0b5112c61e284b0883f142451f40d990aa03621ebc1ef05da0b0a1dec0410e861cfc7f0435b8e123272082c10502f50a4e6398c7718e231ec4ed871d01a907ee02085b683f3068c7f141d38e82) (ReplayFast.packedGroup 6 0x14625fece3b04ea35dc7978beb9706338a5f3c09f1dd63be416f8be58042170c5bb4be18b9e16da5dbcf2f19c52e5e5db8b97179f16a47b18eeb0df62b2c7314bb7972e2a344f082750422027c01083c1176d2f260a48054976f3f3c6bd4b97972e09b47758ef90df620545648bb712de04045ddc5a91ec60d2c6898dc90f7611747978b83198d25be4b7809e94eb35546b4851314e92ede77586fb0b523d8c5cb8a8d13c209d45d0cacb1ad12e5e54689e1013e09d47758ef90df620540808ac917422e5c48c8d1297433bac77c86fb102a2b2404f810117412eae1278f1c974300841e08d071fb23552597c3c1165d2e6e01085c30bf611743168415083210d428489b90e0a1bf419a83670aba092c38c824f0d0607925cbc3c100423f3a5c8c22704012e366c6893b1b212e0e1f887b496ef0794162824f14dd2d9e17082c28ca300842e18651056e0acc0f04b619ab224ec6ad4b539b2e24ec6cf4b2f804210d44dc84d51dba21240328d0d1276342a57dc43915f508c62de830f068a08c417281e295ef060c03d4af38fbe3cac7804a4b80323c0a04fca4b107e027c7758ef90df620ac57982490c3e117c57b4af384ee09ec6ae802b1bf92b3613b8b2e84f309e43f34a4b96a616a47b18eeb0df62b3441f8af31496105a579cb53107e2bca5a9c09f1dd620ac37d8ef9107e2d4c124825916c2187e20a86070c3d2d4e04f8eeb102a1bec41f827b16ce0c5412c8b5296cf10fc04f827b107e2d4a5b0c45f16a7357448c8d1e90631d3c4184af58a123df2576cd67123234a204fc83f013e3842138c3ff04e107a62ae8718813f2bb401681e9107e027c2d48f6315ea292e28484af0966292a57aceeb0df62bd2525cf011bfd027e0f484c9013d1f5e36087d6813f2bb42e781e90bf62be43f288411dd63be425684d91495026e04f800301352d462be873296931c0c37f838f0c8d2d0638286fd06ce1c6259ec1f314152ce61b68718966f0ca43674a358a1212ba0f4caed03d228d47064b3187d6081c47d4a35946a3a2a3ebc5cf0402081410382ed0fad1d2e3a5878a95db2b3477586fb15da10e420b85090b5227de7b189f695db20fc5768dfe960b017c3d04aed90d220fc57687e51d963bac77c802916063572576c83f1c2221a441f8eeb1df22bb2581c275160a3daa566c83f03d23832564c5fb157d2abe21c8a5b9dd616a437d8f63148f105c506c50913ef12bc25983d0936314cc25747db898a12ba3dec4d909611dfe1e2871f8bf61b0e2e385b68b171c6c79686a88b13207c2a4454d878a3e1226dc5fb09b61bfa26ec51d0a4e169a26dc7070c76190430644bd898e1a3a21ec4c3095d104626484ac8503142425841e983d20a0477585a90df63d8c564421b81d202520f4c21b107e07a2140c83f043610e40f4c28113ee07a2188c19102f10a060808da8843710440f4883f05020404016831104b23bac10d86fb102a0c5221bc1011b5510460f4802d087e20fc1e081011a3e21246d543118782347c5068daa85e717ec3b84281948e07a2114c5cb050208a410042cf82f606ec0c985a684a316e42db4217805a0802108c1011bb507a6179821113c207a410b82cf04a10bce10881e915e5094670184390f7616a4775845d1e363be420b85090a2636cc1288249049a096419a830f1a45094613a89b11abd07a64f082550fca16a4775854910823c6c77c88151e4a0924125833504a2105c30885090e0e1c0438d81e913c216a478d8eeb04aa3be412482771ec6084410b8aae84a309544f08eeb1df2092413b827504da152479284790b523c6c1088217087e10e46998d6f19be017c01180e70192031422e84190a26068c6e74211842e1b5443484370a9a084412882cf84ee086a128c3c704a1084613b8211043716a47758f1b1df2105420b824d08be142428983350efe3572109c6430fca16a477583f51e363be440a861d082e0934305871b0a120cd438387008423305460884dd09b609dc1e384350436383c25d8cd30fca3bac7a48ecb1df2084412482570425086e3f28eeb100a0fd477c8815043509e63a7824884a309dc7758ef90492095c128824d0b521fbc080854910061f941fa8ecb087a181c304861f04f21874208873709523d240f8833f06221a643df87bd0f720bcc7c98817059e162433a84bc8a9b384421bc2550b523bac2a48f1b1df23c94124826d04ea09dc23c8101086e04046bd8ce71bb612ec21a8b09082911e610681c6886f09547758ef9049209dc2a48f250fca3b2c5668a5a87e709ec1244271802a236210dc64304e209e41288257087a086a13cc2790e3e1872138c64304960924306860f06ea09c42a68355043710dc3e6858b0d861f6c2ef85e104360fca18ac4150c32183a10bc217062a2c0c23c4b2f849a2c1619a8ee688f311e4570ceeb1df22b841264479960a11e2590c7bb161311741d2447984da09d46ff8d5d0f76040422e8478960f09d40f84213887a10dc17881f103de09cc10987cc85e30bc417787cc960b171c2fd82550b523bac78d8ef9102a092c124833504da09d4405843902020d440cdcdc91ad207e40cd83a483d307a43544a3b803e0f9218ac21714760c546fe4b0386a2085a18ac5c70bf609541a887e51dd615244208ef9102a3c94080824b04923dfc1368b0308ba0c5431f4b038f76))) (q (q (ReplayFast.packedGroup 6 0xcd412183ef058a0b1c73a82c905da1b04353867709b212cc256424384523bac37d84170a12027c2e183350fca210477c80050486092412781e5095e12c426184c709b22ce42c5870084873bac37d8415082e159440a8005093e1b5412183750c2215141aa8167067e14643fd87be8453088c2a488030fca20147758ef903d2001404f8435087e2aac49d89b90492131c1368d4b194a328c11089191caa09d45a9422383d200145f38aaf1ce5088610082050446088412b8f8a83d300141e2809f0bf607a42de86c283d309bc00281e91dd63be41268ae1066a3bac37d88150fca21042d48f63045217ec14285cf05ce38aa142c3350fca21042d48f631dd6205437d85fb050a0b9e21c84170a121c14381871b0e0e182c25884af09b212cc35185d707950a1604f83c50bf63de419a87e5108208a412b82c7058a0c8c5d0873f0e561c4c3608e3318b629ac1df41e983d209bc57041e983d2173c71e41e984de00142fd83c5013e3de414284391dd63be437d824d082e0cd4284870304ae07a2142c0050452027c2fd826f1c5e29ac7758ef9049a0b9c142872b151a18fc2488fb485cf3154629833504ae0b9c162426f800a027c137801d0a0d1f5e37e81e983d212ba283ceeb0df616a47b184db078a141c13a8eeb0df63be440a8ac9045200346b4805f1a591c4e38d86a30d4a136417684b10df20b1a283ceeb0df63be440a8ac90b523d8c13682290bf60f1404f85070032004c38985cf0402075c2db47139a4a2e0c65945079dd61bec40a87e5108209b4114809f0e261f5c2e78e2b08721eec20b845d0a12141c38d84b109b223023ebc09f0e261f944208eeb0df609b42fd87d708721eec20b845d0a1218fc258871b09b2294c460c6a30d8239023ebc09f04521c4c3f28841100a09b42fd8e2b0fae3992389ceeb1df20fbe2e08aca84df00141f7826e8ceb0abc13345078bf618ec4e086fc87df027c00e822904ea3bac77c86fb102a2b242d48f6307de136e21c8a4687df0f146988f031ad909be0028e3d0b9e027c2fd826d1dd61bec3f28841078a16dc71e820114a6075426c82c50962142437c841908ba18fa118c3c51fb108a6118822904dd08c6114809f078a17ec2e185b700421a4c1f78eeb04623be43178249049a093c19a8ba103c90fbe17583ee897b0f147e743ef878a131c1bb80210b862c6c34683330a0d08a6136809f078a17ec2e185b70b9e010401086931dd61f9477c86fb102a20144208abf173608c413a84bd049e07841f7863b0e361cac5608aab082e142425884d90d461b0411444bd84da08c47758ef90fca3b2c125833509b6081c33a4229897a0cac1148d3d1afa3cbc4d980e9047d12f601085c303ca0abc46082671a7a1c4c25e48c18b8600840f282af04be24646be8bc3098e0efc199868c8ceb3cb40f744db813e00842e18f6685cf0b4c1df4231813e0f142fd85c30b6e3bac37d8ef91736152440187e5100a173c01086930462093c0f081e5040e0fbc164863b045238f472086c10ca218142f04231813e0f142fd85c30b6e3bac37d8ef9173620542e7869304960cd426d8e3d0462390426382290d1e1bc425742318a92200c3f288051dd6205477c809f1276230479142298b860f1426382e706ee12bc28386f10d0d08461b482a7077d001600282311d15001653385fb0462027c2078b91042216f42e38e3b0452089c53e800515f508465c88231013e08442d48f631c7608947448beb1cbd08465c882310422027c77585a91df21bec40a8f6304920934564824f066a19d400c80131a8632dc5c18d2e8ceb152440187e5108217ec0f081dd0b561704164867514d60804101828505da0c8c5098ba10e361a943608e8c97431c1437f85571671284e7358c8f192210e41df8f2306da284a33ace4d1c9e38b436084390cea0a7c7914b9784b209225c8c09f0462170c1e085fb17c238ea5bbcba517460efa584cbf917ea0efa546c5fb050a3e3a53bc6c10bc908c61188a6784222b824f0c4b50cf1202e696830f1b911ed612784390c12181c7308d2d1cca006436085e10cea081c53346518d8219d21f7c0210b86194415b83e507db125c7da426f8f3a027c01085c303c2093c76a4005850a080c1378a7d044e16f4128800b000a078c0f08a7706d23ef41df859b0b4a06ec0df8451012d09be00e826e85e310fc21c8d2484df078c0f0832306d20efc0de859b0376168426b811a84af0b645444231951a2782108cb9704223a2c2e385fb013e09b457d85bd18d6319c71d827504de35dc1a88e5f08721eec77585a90fca117477c86fb102a3d8c7658639082e202c5648641049e095c69b860b00323cbc2a281e119c6081c3da83ef07da07bc2b282f08423027c1368b9715f608c471f8275179e35ec04f802107823fc41084afb8b962e42565c2e116ed08c65cb83511dd61bec2d4826d04622bec0808f631596372257dceeb0df616a47b18ba116123bac37d85a91ec62e8420c8509069a07e2118c3511dd63be437d88151592027c13685c7172217ec05082750f0630c47158afb1a4e1eec00e841708ba142428986391b7a192c1184b97813e2e5c5f38eeb1df21bec40a8e8b159217ec5fe4c118292047a5fec7e5100a16a47b1826d1d1234dc72f87bb08ba2ff42e782010c72081c112864119c60fc42f147f98ff2) (ReplayFast.packedGroup 6 0x1d0c3a0873f07760edc35a86b714ce2d2c41a8ae3057a2cb40f28238839f1d0c3a086d50baa010439f85a30b32190c0e78b1d0c22114440a83c706ee3bac36e87491696299c35a41cf886a10e40e7887789420f920e7c7410e8628dc1dd83b118b22a341318487039e19543458c5c890f0124775874f0df6121c3a2873f049221dc20c4a8d89662a3462e86550ce62aa64018548951b1d043a18a3707760ec43448691839e098a250c3bb076e1a421bbc3c109420dda4f5c7410e7e27aa523c655148d2a0e10781ec93d71bf437f8509066a3d722edc3eb0e861d0408585db0bae27aa53ac021001929ae32985a894cf16642c884ab0a6d0f2e7f583ca94c3083c0e3879303d929760e58a5985da0b241614a558dfe1bf41a6853884f309e420a47498caa1d22529c04107760ea4148828d0056080a528ced7048d1d2632c865d0e91293602087450e7e0eec1d4828d051611ac31a48db80d23b72338c3c30a6205ec46d84ae8cdf1d0c3a0873f0b5215247b18f2507a2072c25a866f0ce225bc5aa47ad90b61eb2523c0410e861cfc32c830d195528d65968c3a939b194c4e64a238b3e166425584d684fb09f40f64a1384ee07b2503cef90df6093446e84189403281c12549a7838e1e3c4d3878a939f2b6c3dd8ad893833c6c20b49b980ca068c06247b590be1f2a023c7b50e8a1d0c39f8046935b185454249a79e363be420c8487906a092a1bbc5a30b320eec1db8377090e020249dca4d0e8a1cfc49d8a5492df325c38e8c989277185452848c199421c7464f48879fea071a420c7e5100a1792405c45f17891fee13d8277177d1f5e01589188e271d1439f87128d4b09dc76a41fd993601043a2820118821a940f58839139e221c0fe47bf844a1b0a3b4c0e3064213dc3b4886502891ef65968c9e8f771b5c36c8a3e8f6b23743a287430e7e2a0c30a8a8a8ed73be43308eea8dc70cd437f46dd8dba1b8c01f471b87620eec13087450e7e2e7c60b82530e271bc441b8a008de323743a2873f143e185c51141fb878607ea361c02704011a9e3a2873f0ed6237452c861514b917de12985f68d4b2e1464d821518811a8e19486d081f3001c00180fb01f20ad402c4651832e0dac08f461f8abe186e1b281968b17154c29e452380420f9228cc36f04cd141e1c881ac8943006c7d7434b8c861624307433f88be09ec13742e78d821782137ceeb1df21bec415826e850b0b14161833505da3b42121c0cf018e03fe15580fe833700140cd824308720b9c3dd845d087216a47b18eeb050a205437d826d062a09647448b831aee2edc69b42438486066c72f42e784263a220cdc243067e066c0028eeb050a1bec17382590942105c2898a7506962eec1368212894310e455442e79dd63be4530419b813e090c00e80050a92200c3f28841100a3bac142809f033609641738507042612846bc852300ca16d400642e783360964002854910061f944028eeb0df6027c1368507082a105c30d85090a32269c00287e510823bac142809f0d521a9425086c116420b9a28cc153069a202a283c9ad0f69066e0a980051dd60a1440a86fb1df20924125826d062a0cd421c819a867f00143f28ecb1dd63be44b78acd13a10b9e4d68d7c8487090c0028eeb050a027c01085c3078200341738507049e09640f08207044e146419f8d2900be359a28cc101067e344402f8d508a0f00841e0800d05ce3bac14288150df63be4124826d04ee0c5457d843f13a22bb2173ceeb050a205437d8ef90042170c030806505ce093c12c81e1040e089c682833f84ee3d22173c24904da09dc18a8afb087e3412121c0051dd60a143f28805013e00842e183c1001a090c127825903ca078410382e70a0e017c19f81011a86190c2f082e10d82351219fc33f05c2190c2f086c11a31141e28381011b1a190c2f082e10d823642283cd5905c2190c2f086c11ab50b9e0a9806100ca0cfc32185e1135a1b046864243813e00841e0800d000a3bac142854910061f9440288150df63be41248315087e0b9c121805f0a0e04046a1893b17ca0b846a24507867e2f9449d82e11a31090e04f80211dd6205437d8ef904920c5421a89b9050a152440187e5100a090c26a810117190fbe42f8fb2867f342c0328d1685cf001477588150df63be41248315050a152440187e5100a027c21f8b2e850b20ac37d8ef908be09ec137c61f0491090e2a488030fca201477588150df63be4010824904f60c545568b60800b027c00e8004845312cc51a40058452027c00285bd1dd63be45d5824a8453027c111c335138d088620b815f00f507a612c8ffa800b07a404f82210b623a4c77585a91df21bec40a8f63157e001400c8013004232e45c18d32800b0884349809f000a07a47498eeb1df216c437d87e5108216ac114824b049e07941648243082e142412b83ef044612c43eb834916a1090e2a488030fca20147758ef908722aac30483ef0ca239d2114c221013e00140f48eeb1df216c43f28841066a088e34983ef058a0b1c5d082ed16921c6c37887bd0d5108861108eeb0df610e420b85a91ec628340024221813e00747758ef903d200141e2809f04460934125826d04b208a462b8c591a6608840068e3100be09d46b742299dd61bec002822915ea105a111c2230a92200c3f288411dd63be40f48005013e)) (q (ReplayFast.packedGroup 6 0x31ec32a8eeb1df22a322f3c0470a86319422e84150df60f844648c7a87c301043a2873f0d390c6e0238543033e319402087450e7e168c2cc84570bce11745cf831b087e09642fd83e104f11a6e02087450e7e10fc34d8bb30d3b17ec31b826d13d5179e02087450e7e18ec31a826d0bf6179c482869b8caa1f94243880515560dda2f3c5e7176619547758f231df220d412645e787760ec413387430bce096450c86978ed609222f3c3bb0762099c3a085db84b2286a18dc3bb0762099c3a08b9f18f6096421f87091435011e2a18c650b4616642c8846f008e115c109c9650ad9011e2d1859108de150c0cf8c65008e17542cf801b0636102c1f284350e8a1d0c3a089db18e62bfc57e821315dd0c6e3a283bb0752276c63981b1178a0a4422f831a8adb1d143a1874113b631cc58b8b191616084e384866111ba084c63d45439e2231d20cfc0470b461664228859f0baa100c7888c6518ea1dcc3a287430e820eec1d88ae715d62ba4240866d0bb2283c0cf8a9289e700a452544a19fa21e0a240c7450e822b9c3028aea87c309b431b41b380820eec1d8826d0de2098c13387bf1e2e1fea0cfc6911391066e3618c36817300ac4ff40879fa61282023c087036601043a0873f0b4616441dd83a901720f142db85fb08de066c596819f051a1c04023869a8337168c2c88087008202e41e285b70bf611bc0d9819b18ee31cc3a18745165203541dd83a9008e23741468305090a2acc19a869e8337021c02080b9078a120205cc08703660fac3a287430e82168c2cf8591077a13a425085fb08de066c59d8b3f01722c9430a8c850c060f820cdc5a30b2211bc0cd8c6489431d0439f85990b2229520cdc5d518e6190c02380d51fa231dc34e819a87c3021c0d980410e8a1d0c2d1859907c2114443d8b17090316dc2fd89da87c316441de8087036601042d183c10b6e17ec23787450e86276c6368c7718e62ca432d88dd0425021e0438c7a87931d6c5e8439d87760edc1d883a904aa30a21bbc25504b22e4a18dc27b14d106ce1de808718f6175c06a8c770d821a5463a8c651fca027a0d8c0231231067e299897c8313004c4a8410987760ea4146874518ba310c652843904ee297a048cc8d08723182047c7ed0951021e1f587430e821b5404380d5011e1b6c36c86d70e1a1c3c3848091021206240cf8f230d0e321a0cfc7450b46166422885491e562c4c06a80410e861cfc2598a670d6a2c4434b83d118bd06260cf84d50311067e2d185991f5e0f8400d845683133c8c643410981aa1d143a185a30b3216445a28add162e14f40b8817508ae054c4a5899500da0e042b881890127024c3bd4091811e1c2404383eb0e8a1d0c21a8609021228c404889bd07c902461dd83b104c63f940484109811e021c06a86d90daa16642c883b1075204240a9853d069e26ba084c5d507d6021c21a808f0c1217740d880d5021215b40d980d50f76313a084c5d507d6021c21a808f0c1217740d881cf063613cc240870d0e6a1f2c0848f81033d0c6e5ab843916b1073e1ce8bf083631d141f289bd10ee26920cfc6d507d6021c06a808f0db21c3438785dd033e1c240d881b3887231920d8c0d500821d143a187410e7e313c62e843f0d0e062453386b512821a5c587419f886a17543a286b3128621dc0c48441087e313a084c08f0e1a13cc39a84810eda40044038709010e035436c8109011e021c06a86d90e8a06c40b58171131a0e040cf41b18bba10d40478709010e035436c86db0daa0fac2ea87450e861d043a689af10ee2c3c34b8ad314ce1a1c56883c918b90426428886b01aa1b5402085990b221a4c363839706420c6c3928613021214dc1e28fa882131d1448081071539023e04380d50daa1d143a187410e6a16642c88b4f09e6023c29b8b470dba20d42b389b50a922b7c0a9881f0c1618342408543036225340b58109132d06c60d9835d00ea3e8a084c1b107023ff2049d001033d0246643843918b9023e3a08745010e220402085b70baa0fac085808f0daa168c2cc83b1075218040848adf069e073c048845701262c620e7c3eb07760edc54b8241078e148c3a484351ee61522084c7410e8a021c44080410b6e1b5430085990b221b7c41a87e50a922d1c402881f0a7a182c30683eb021617541dd83b701262a5c5558240812702444b28c648123003c786823102121e0a047c7410e8a220436a83eb00821d0c39f86b50b6e18040478adf0dbe20d42a48b47103e299c3058377166a0f24626408f8e86010439f86b707760edc1d883a9069e2cb415e8239047e004c0f2826704623c343fe8782810f31940e785d70c8618143848603010e024436c808f0daa1d0c2d185990b220eec1d88fe504c628ac50c84510f8a14da048c7430e7e0eec1d88a3904c63f94047c4871949021e36a83eb0e861cfc2d1859907760ec41d486df0dba1b5c57285e7110a28e40708b4d069e099c13184510122024c047808702ea3f943ac88e71f72266c5e980a31515073e63285d70daa0fac2ea87430e82168c2cc85910bb6073c12786430c0e2c742288377094214dc5a586dd0a2201247758c930e9e2a3637d8aac894312cc2d185990e821d0c58e845109420f1c3e28a8d0e9201242a48eeb10061d3c37d8673194a2ab63a2873f082a105c22e88351eda18ea546c6d50082) (ReplayFast.packedGroup 6 0x198433585dd0795120663984810b1316f463844818b82170c2408439008a3172240c6430b4601742cc8f910b7a170c3a287430b3e2c5c4ea85dd08062b9a1f3c7450e861d0458c89d70bb22c721dec061031a02720fec2551ff5074e2408a0e81b31624308405d80ba03642d680410e8a1cfc639863704da29345968c770cb63b542d687450e7e010406c8c730c6e3f442d7825904aa2e7c7848c1680bb017463640d980ba074c0fe80d9077a1c2431e8c94877b03640fe805d07ce190c64885bd07790f9e0e980d900ba1b5401f896f07ce07f412785ad0b3216441dd83b707620ea4305843504b209545bb8c1f00c60064218809d031a14ea31ec5c1077b095460f40d9877a19bc0e980d90c86035438e805d0e8a1d042cf85990c7a19c42e184d71e862cd2338c0d90c86074c06a871d0bce07f231ec0d90c86074c06a871d0c7a07f2337c1d301b2190c06a871d03fa1c241de8cab0c7b17042f3c255184d03660e981fd0bce16e42de80d90e123d6206cc1d3007e1c742cc85e70b72167c02e85bb09ae19740fe87450e820ef46558c5f096a2cd42a4860701b1188601f87450e8226b453645e783a6179c32f82170e3a0ef464f45e783fa32742e0885c8adb0b2424443e78e86010439f86b705da074c02e88211d96162432a8c95146a16e42e08c9108e6307a1adc8150c1d07f61de81d30daa01742d6874107760ec41d481fd086a0a4c38e896f06b610c40348063069e3014133851512250d6e36a81fd052625bc38e863d0e82167c2cc859107760ec429d835b19561c241ef85bb0b7a317c26b84b504c6289a1efcc9f0c861624306435b8b5e16fc2dc85c118be327c61384411762152479281c7147a083c5c48849004e311a149c0d50c0600fa0fec63d0e8a1d0c0fe871d007e1c2414985bb0b7216f462e8c250a923c9479581c7130a0f32149c0d50c861d0c3a082170b7e170462a8c210a923c9479581cb07a20b24259868a83fb18f40fe421781aa00fc321835a83fb15241a5881f193e18442dc87091955074e02e85ad0e821cfc0e986fd042e10c41de8435195e0a4c615839d03f9085e309859107760ec41d4806900ce018c60381ad069e2f741488bb304ce09ec12c895913e605944fd41fd993232bc32d834b194216ec2dc8c610cde32b20e9c1fd03a601741de8caf052630ac64c865b0a923bac7928ef9073a20bc10b429399321d143a1859f0b32170c2e085bd18c2135c6568ca1096a190c3608b32842f0e7412541fd877a01742d687410e7e16642c8853b0dfe0f9c0fe821718763b5c19a805d0b5e0eec1db83b107520934125827b04b209545e68b77183e019c01587a4842f0cd40fe8293042e16e42e085491dd63c9477c810100822fec5f18bdf04aa29940e3824716d2081c13686c2842f0cd4309804107be1f9477588051df204045fd87b317c62ffc1738207049a09b410b43df8b7a3bac77c824b04aa3c4a0fec1fd0cb60a4e0808c0483fb1d143a183bb0762325c3298c950b7217046488263183e190c12a80d50d2a28c20e9c5ad03a505de01184bc81f7188449d405d82ee16b44ab83a90b5e03ec40483b1069e168c2cc805d058e019c0148305085e0034526845b011226ca0bbc5ad12ae0ea42d780fb10120ec41a78599021a065c162805d00ce00a400f84c91136046a086c063089210ba07dc10d03fa03ea086c5af096212b421381fd001a0f7c086813d899612b2086c5af0962109c0fe800d095a0074008810d0b8a04f4182817683fb16b43a285a3005200b4526881a81f716bc2b680fb0d2e043c0fe889a81f715b427285ad12ae01043a2873f07620ea407d85b90d0a12bc298834f058e0c145268637052515b62d6895707620ea416282c3069e04cc034867081f70b7c07d41fd884e12ba07dc5ad12ae16bc2d1859907620ea42e280fb060a0b1c1a78531109201a422d843081f716bc2d687450b4629340bb881b00ce037a02ec5ad12ae16bc2d1859107760ec41d4892d101215b414881ad069e0b1416385e7060a04b434b86a700ba05dc00880df00c603ec02985e900a901761dd83a90b5a24b414886a70b46167c201805d03fa277402d869e83fb167c2d184030b5a24b42d7800d00b2018c54b871b03f91a9e2d6892d0b46167c2de81d503b6100c02c869f952e1a9c0fe46978b5e0ec400f84c9001a12bc08d806311f1179e256810f027115b62d6895707520ec42d78809069e0b1c16285a30b320eec0038001004a04d421780fd095a0f6422d811505be011e1318094808b190c30985a30b321644207846f008e011446e85431f22170c3b9856c8a871d143a1874107760ec41318c1704aa28cc34b8a30808b184c20780470b46164423786430baa197c3a287430e820eec1d88b2b165219ac330866d16463bac54c804510561eac4bf81d504da098c2e2871307b2182458543e184f609e218dc5a30b32114421a80410e8a1d0c5e882791e3e10543ad83350fbe3c9418d8c9b0b7629f42f98a1d18450c6e2d1859908a210d43a0873f008e16b42df89bb0dfe291c654419f833e0c6c00d80470a8631942ea85a30b3e16442f3843507ca102c34f845d08e2017c1f080e718f6026432a824f090d1a7e02087450e7e18d42fd8c7b0caa1f94243880504aa2aac60b45e7808e150c63280410e8a1cfc2f386350bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x3062d687450e7e010402286370c6a01742d18591018211c20e9c74101c22c5436d87f083a30ec41dd85c304c6006c1de410b8b5a1cfc0208745008a18d422e863704da27ac0e885990b220174085853d0b46115c10981d3079607520e9c1d103a50f2e0e8873f0b5a01043a280450c6a117436e89ba842716b43a2873f0082011431b83b11f79075e0ac895e83ab1d143a087d083a3042c39f85ad00821d14022863508ba24144cc8241083216fc21f8bad0caa3cda085c10b048216fc0e8843f1759074612085bb0e7e16b40208745008a18d422e843f0d362e9a085c10b00ba168c2cc845703aa07440e941d587620eec135874106ee286a0e8c05d0b46166422b80e10dae084a085c05d0b46166422b85ad0e8a1cfc02080450c6a11742e185c10b7a0904070810b03a2327465683e70dae26ea0e8c1d1021601742d1859908ae170c12083e70e12074e2d687450e7e0104022863704da18d422e8bb304b209e20e8c5c3048216f439f85ad00821d14022863508ba328432a89ba8217170c12085bd0b8201742d1859908ae1d040e8810b193a2e9c65087090bb5042e0ea81d10b8609042de805d0b46166422b859f0216075c112840d03a61954109424187760edc1d883a9087e10e45cc42138e7e16b40208745008a29e431a41d3920a074a0ebc1d70b5e3fc41dd85ad0e8a1cfc02080450c6e0ea4145410b840e17042e185ad0e8a1cfc02080450c6e09b431a845d18ba10e420a87e10fbe3b2c7958b83170e08940f68c42808b084c085859f008a17a42d185c30805084e022810b0bd22adc1ea804107760edc1d883a9048208e413182130a860dda109c045021617a402e83b10776098c1db824107aa084c0d9841318e5084e2cf85a3008a042c2f484030b7e01742c8846f07620eec13183b704720f5402087430e7e084c38981f30d6e084c1d883bb04c61d143a183cb12ca320c6438c8b0c861b0451842138b4616442378c851936084c6524589887223ea2a1c1b3052227fa23ac305026d011602e804518c9104e2d1859107760ea423a82910e2506ce00787e2808b042c103805d0b46166402285bb0b7216f4228841307620eec13187430e8232946118c590872095450d81b31431104e02285bd07620eec13185a300ba16642dd8451082610e41e54481838e105478d878e879703843a287410b46164423787750796305a209c0450b7631320d9c66d0cd62382022c0450b8216fc0d98c23082631620d9c4810c8606ca240c0450b8216fc610841318a906ce08583bb076e01142e085a300ba16642df8451109609043a2859107620ea406a8543087210fc7ce8b9904aa003c3f18475052206cc41b4413808a17042d1805d0b3216fc22884390e861d04240868b059231cc070810b040e16b439f81c90f1e1e2c7928f1b102a162432186150a92104c28486dd0dfa32822c4c543049e183a240c10b008a170410384b30902308c12a88d51e01120602285bf0b82212c25984390b4601742cc84510902150e08583bb076e090402e87450b4616441d48a1706ee003c3f1847505221e8c46e8a5e8903168c02e8599008a16fc228843901c21854084c80f1e0101162408589021612040ea85a300ba16647c881d10b8604240228c590872074e2a185d90bae074a2ecc7430e822c743028a18808b011408445438e8a1d0c3a08b19162e19b454a41098b4601742cc84811f22170c0858ca50a86190c11281088a871d1462e8b870c8610e41f88ae68903042c1dd83b7047212042ee85430bb230922eecc9d0ca61ef22ecc10b07760edc11c8481148e31cc10385ad0e821cfc2a18cad0dfa1bfc284833504aa281c4db4543808a31ca240c481184630940228c20890309542a48f25143a042a1eac05d0b4616641ea845087bb24645d343cb84aa285a0eccfa50ffd042e085805d18e616b43a0873f03b21bf437f8509066a0f2c46e8c1704aa091c3d78f1b18ca0ec41dd8263182e095413788dd082e10e43018c4d0b7e150c63a43cb82160ec41dd826300ba168c2c8846f18e61d143a085990796288459586430c0e2c3422885bb10b90f2e08583b10776098c02e85a30b2211bc6398599079618243d1845107aa16ec3d5885c8797042c1d883bb04c601742d1859108de31cc3a28599143e190c30187a308a216ec63841d982160ec41dd826300ba168c2c8846f18e60ea40ec8c1b04aa1c4c5298305051909be3a287410795076608583b10776098c63987450e82076446e8c7b182e09541248ef904de0f2e01f8615146509be63987b118e23bac32186d701a9076608583b10776098c02e85a30b2211bc639859903b21bc4466839d0c121c243d1845107ba0f541ec87ab1045076608583b10776098c02e85a30b2211bc3a2874103b20e745108a1f0c0609e20ecc1d90dba1b7c7ae41d984de31ca0cdc8010a91042e2d1805d0b323e442de85c10b8631cc3a287430902313c6438c830c860f2c0858609033619843338a3103b22a7a085cc830b46167c201810a833701742e18c4f0b4616647c885c1190e16f46418643079616b402087410e7e18243848c8d0dfa1bfc19a85d90a923bac4008ef90bbe091c1f8826d04ee066c5bd45d980ba16f464185c1190e170c02087450e861cfc360866d0cd6322c35a8a231536076451243cb8e8a1d0c1f38b1713aa) (q (ReplayFast.packedGroup 6 0x3f9463a40fb807a01141e180410b6e0ec41dd82630e861d0404381d703d603ec15e86891eb107ae01e85fd1e09075e01e8045078601042db85fd0e861d043898c93194a1a1c34484ab057a2822043c03d083a109404341d5889212ea0e8c04503f506de2b883810e41067e0eb891a83170294051827881c3039c02a40bd9232114205dc5111e45021e3a28741010e285451686031451021e12787450e823b840ea404f842a07b2025cf7b1df2092c30486ea807b01140cf8c71009600f404380bb18ca16642c880bd107214f4027826d01c1042e19e824c81c31d0463d8bed067a145c56c824d135e1ebc30189c0809f021c025803d0b4601143a280410e8617c42cf85f30466101439f804f08ba18ec3008af8809f013c0438c7a809f319405d8087009600f405e85990b2214f441c87410e7e2fb419e8517139d012e05d81e718ca1d1439f85a30b220eec1d48471051618ec085403d87620eec13180bb03ce01140cf8c6500821d143a185a30b320edc050803d052617cc2f8804f046e00bc1ff8451036609041bb89f51172038450b829d0c2e122c277893901c500f60438045033e319401e8c71008a01043a287430be6081c60b8c7b04aa269a01ec0bb03ce0eec1d4828d008a067c01e80410e8a1d0c39f83b708ba18d42da818b036e20e4032800d18e217cc2f8804b046d062e05d81e707760ea4146826d010e01140cf8c650316217465083cb0492121c3d786dd1381062e04380bb03ce00f402280410e8a1d0c2cc859107760edc2f985f1046e012c25e88390a7a062a0dbc087008a067c63285990b2214dc0c5885d1922328432e848683170ec41dd82630176079c632804500821d143a187410e6a168c2cc83b70be617c402782370fba0ffc22881b304820ddc45c88f5142a03845028a191436285c0db847f054a13dc19085650a8a0de41aa87cc810f02ec0c585fb010d062e0c580bb03d6079c2d1859107760ea4237828d0749013e02280410e8a1d0c1dd83b70be617c40278236831702ec63285a30b2211c41e4810b8216079c1dd83a905161d143a0835314d229b4302839c8217319440587c117a102f6032803d008a01043a287430b46167c2f985f1046610141e08a748177319402087450e7e168c2c881d108ba11bc34e80bb07ba1d0c3a28041008a0f542f982070b4616440e8847108ba00f46328c4914fa1d9c6158919120a120205dc3dd008a1d14020874307aa17c42f985a30b220744238846f007a0eec1d886d5017629f43b382870216098c48c89b90b46166422b86d518ca1d042c883b107520d3c29e818b1292266448940bb808a1d14020874307aa17c42f985a30b220744238803d18ca167c1dd83b1063608cc20283c1123200840068267017602f4032892887bb01143a280410e860f542f885f30b4616440e88471007a31942cf83dd13260c6c00c805f04663f1a1eec04514fa1d9c48c837687ab0744022819f187a168c2c8846f08e200f4020828713fd0f2e01e8c65087210fc1ee8c5483a3074414943c98bf624b20e8c1d118650c6e022874500821d0c2f883eb0be6081c1dd83b7181608dc12a83ff0b1230ba0e8c0450e8a01043a185f30e7e29f40e8863b03e63d7c01e80411416305a0e8c3b1077629f413180450e8a01043a185f3007a31cc60b8255167a1c4a01ec029063600f41278c65008a01043a287430b4616441dd83a9051611c43c1835304921ea476582930be6081c0e8862110160e7613c860314d10a4e022829286370ec41dd803d04c6011453e8293833e31c201ec02d063600f402280410e8a1d0c0cf8293163e21721a9c7fb07910c6e02280011e390a4e02280410e8a1d0c1dd83b710ba08dc2f9421384b22ec20e9c74f049507460f68c40807b00a425085a30b2211c4022819f0002001c63283bb0752104c1488bd119361f0401e87f7063602620e7c0651019042e2d1859f009e2a3c48c840481831d143a080d5150a1b6453d405d95b2055c4a3404580ba011463240919df22762022c5ad0e8a1cfc02080450c6e09b431a845d00ba168c2cc89eb012210d47c880c0812316b439f80410e8a011431a845d0c6e09b44f581d30122030613c8415073a1f9c3a7824d106a1b7c791409183a616b439f80410e8a011431a845d0c6e09b44f580c1021601740e7839d0122092400d81d10f5e084c6038f1b0832144c7be8c98839f0ec41dd81d304c6030408585ad0e8a1cfc02080450c6e09b431a845d00ba1d0c3a08353079616fc2dc84390526073c62a8c0f0fea2a9c12a8fd7146628dc2eb8a1087970f2c2dd873f0b5a01043a280450c6a117431b826d06a60304085805d0b5e21240e743cb8e7e16b40208745008a18d422e863704da0d4c0e9810b0b8a07445ef8bff04aa195424343538a2e0cf47ae41d38b5a1cfc0208745008a18d422e863704da27ac060810b0b8617042de80190426074c02e85ad0e7e01043a280450c6a117431b826d13d6024408580c104261d0421c829318ba1fd432a8353168e181c24343538872042c02e85170a22073c1188c5083a716b439f80410e8a011431a845d0c6e09b44f586130e861cd413c841501c2093c3ef87e7103e1d3c126835306f2074c5ad8ca1195a19140ea85670e4621b43e786c50bb22c5a0e9c335106a074a109c05d0b5e16642c88fd90a79) (ReplayFast.packedGroup 6 0x25da19dc59b075e1b5438b8045072e164c1d387310e5e1a4c2b5833a8c6706e40dd897902b224d2022c1b9037601122b5c1bf03760e6c0ac837f11262484245862712650e6e0df81b91142122c23f89770c4a25ca1cbc1b9037606f4475815911e10cee1cb839b0a1e14340d784f7100e214431943378daa164c1d380870e5e1a4c2cd83af0e2e16941dc81bd0ad63ed4338833715b223f456b832109ee19843bc8142866f06fc0dc81af066e0cec3358157131e2644454866f131919c60df81af037606f44988947128a22644768943066e0cec337c739064213dc15287cf0cc3214c319c7090d8d15ae36a8593074e021c39786930e62166c1d78717037206ec2ea8661066e0cec337856b128a055c4c7456b8cd61a4c0df81af03761cec19084f70d92211c42788530f6e1d543e7867103b21a540ab856f0ad6226449e893f05ea0a6c31986b1123d1a5630981bf037222a4250829b131a189c4b346718c2606fc0dc867102ae22a4250847f131a18944c346718c2606fc0dd8899094211fc4a18625127919be2cd83af0daa1c5c0dc81bb0cde1c344a3466f82ae15444c8466b837206ec0de88f302ae23b20ecc73b064213dc0ec86c88cc3184c0df81b9035e06ec0de897511ae2b6449888fd15ae1ce42a8832109ee1b2442788510eaa128456a8625158e15bc23f88068bdb16941dc85ed1f69021e0dc81bb0efa166c1d786d50e2e021c33081b912ea06ec0aa8930810f06e40dd86e70db6021a330c1b903761b64022c04512f5011e1dc83af037606fc023464586820b1231ec72f042e1cca268c32f0cfe1b4a266c4cd09a202e2310c431091a10ca30bc8050f11185625981208c0f000c7ed4603896a2a8a300c2e10d1d17ce29884b08bdf0b1419182c68bd3112421645e78bfe2d021bbc38303ca0ddc58d4293891a075c2588293095d177e2fe84328bbb003c78545db8b922be22ecc25b038d175e3938fde8b4f0b8458d45a389d204ea2cfc029018d16662d2859b15f2116a2c8cc690a622fa22c4c793038d061e384865501b1024e04981868b0b050c43287c68acf093c0e54545837e06f4103803100b62d7a2a1c3f116e508ae19583230405033616f822a8197032c00380cc84d30b0c1b082c684cb09941d6826889bb0ecc1d5832304ce077225ec00900160ad415480c889430a9424584ee890f0f141e1857b08e216742744481878216542cb840283e70c9415481f3047d11d6012813e88df11bc1638387035a1166271845888df0e3409981ad08b315e4258445788921d4a12ec25d04be00fa22ac38f0afa1ac439944298bfa11ac217441d89fa1b3220ac20307160c8c01e44138b86078a206c5570e2d0ab631a863f055a3ed206bc57301ad0f9e321860e87bf1ed438843dd802608bc0f143d587e20f321e4c013044a0f22143c02b0b9e0a1c10243cb8ab602e21e4c1e106d2078a1dfc189044a16ac10143bb88b2165c22a43b78aea15ec25843b18a5e12c21d4c8451039035e27d80d6873b2114416437987060dde1928353855e0d8c01f431b837e06f4013801306350d160dc81bd08e90c6e1128052861b00740dd81bd1f190b460dd81bd02350b3e0128fd8852713e4148c57b017109e62e687270d6909be2978430848f10e420a424189fa1b4210bc5fb0b8e0942109c4e50959084619985ee83f7094438c4195832a07b600b811882e715fc0b941eb8a5e12ba0ebc5550ab612ba07ec09d012e0ac407e403d807a08420e8c03d059d041601e84dc81f700f41a240d7807a161206ac03d05a1030601e8fc0817300f42d3403f877e00f601e803f0bfe0742043c05d132101160ac893680831d2c0e5403f807e00f402283c3008216dc01e85fd18e500fe01e83c3008a01042db8c7b010e20d401f87090db20354302803d123a107405c80fb07760ec406b8fe50181035e63d80fb07760ec410b8a7d0183098c3788a508173184c63d80fb008a01043a2874307760ec41d4828d0e26098c7f28217188617cc13b879c807f31ec04388350c2603ec01e83bb075202e401f828d03f610747b7824f14a100fe05c8c7b010e20d4284861300821d0c39f80c1061a00fa060c02d18f600f41e187450e820eec1d480c115be0a4406b80671fe2068c1828104807f31ec01f871d01f6190c4608a7d0bce294205ccc7b007e1c74020826d04ee09ec6198b2d01722f6a043c61318f600f41e1804500821d143a187410e7e0eec1d485b703ae07ac35b8b2d05da0a340438fe503da07ec2128a7f0c2e2d1a0fdc8cd0c4107b663d87090db63b4c62140878c260eec1d481eb165a0a343a180410e7e1adc1768c7b008a00f41e185b703ae0ec413180870e260954605827703e2188436d8ee883d731ec022803d078601042db81d70e3a1d0c3a083bb076207ac61382630bce021c37881ed0e121b6c65582470d121e9c164874683db1d041378a2083d731ec0eb871d0c2603ec01e83c30e8a1d041dd83a91fca32ac38481eb168e10a421288cd0c420a341488a7d00560f7c0068019042507ae309803d0e820eec1d486430c2e18544608a7d051a29b42128a7e83af184c01e873f07760ec41d480d5007e2474302841d08422c9c51788dd04c62a047f2828d14fa085a07dcc7b0e86010439f87810d6e1ad436f865d0caa1b7401e83c3008a2cb42db89c301f6))) (q (q (ReplayFast.packedGroup 6 0x10ec20b469f831a025a34ec18d02f50fa61f480d7095d0f2e7d783e509f20f2a34dc44907c902fe05f8180844f018411346038ca6180a31ec3c30c7906260138188842317fc108450f803a143a070c02301c114fe034853e86fb17f41be4345805a0d1234bc18d02f11a5600e801119a51a46107888683c316f40f042338466004c0f146818786402a29fc5ff0a7d19fe27c86ba83c3172c0f0467d8a2a3a1a33dc2b5047118ce25986328ce309ec126466f8876094c474466b8a26392a330c6a30d1911166fd865b0c5110b622281c6882b207c30643c98e0e1b8a18dc7070d1d062618d8188844f0bdc05c8521085906261e487bf044a062410181e3054e0e2c115803e83c32bec11381e3082a0782327c68f0d0e0cbc120463d8bfe16da319c2c90d1d18a66f486591bd5189e70685bd1d11177e2ef85c10b7a3a52312cf770c1d188e12a82488c432bcc123460584aa27a22f6c6810dfd0d6e1ad83d08bd7039c04b4551841e09dc2a845e99d0616e473f45df9c1e16e470945d786521b4a2c4c5d70b7a16222ebc5d71b6116162c285bd0b823ab22ebc5b91b6916262e08dee8b0f1d843c745859c3e16e470d457184b2092a2b7c7270e0915ae10785d88aa31624541454b85663ed2025c33d0095150611f81dc8a7f14d4219452381ce0252287c22f05ca0772167c709059d14361f8821911f513de02a8b3100a51116222860e86b70d6c3ea44f19ae2195c6b544ef841e083466044dd831a046a1b4c36904c5134619786d2894b06ec0df809488ff1d743c7444b83961844222c8150f150f8638486ea87bf0e2c16343d786123fa217bc44505ed0efe28b8f22852310cc3108290877b1c9c37e43b7837a06ec08c439f8c9212542fc439b876e11c21cbc30705850e062a9855b08610dfe27084c109590df60318461088a10ba1bbc12d05850846297821105270a4c219435f8a0612b21acc0491eb60f5a19dc8130092262440c8ec50cf218240e54337894a3c8a18ec43913110c6612a804085ef112c05c428584ee0a120e8c06103a10bd62e08376859f195c4f042a18ca62a8a0fac4f503e90a7619284dc8537003c167423d8bf63e22070c00f01c108ee11e83b3047509be2fd85d684d7005c1de421f80c617a2108c5ff04dd07ee01383be82c30e240b041d98a0613420dbc5c30a4506d62b18586835f0fc41e741438cb2050a0cec5410b1a14fa0b9c007029221340b9813683330c241614185854e0a2a0b3c29d09dd05160a282f70f6e1dba0b2c5b10b56110c1f2848f085d058637c85770e61057e0dc81bd000204e20aec2530f0d056e27284b0828f11ac2ef41438e3a1aa2049c359012503961d783b9061a098a02ec3f50c3900c60dc81bb02fa00c45f4404588be0f82019c26d037e06e422e80cb014e2ed2018c03302ce00c2019c031037206ec019815d121500ce0b18031837206ec0ad897500622b54019838106fe1df40af8a4e806706ec0ad8931037225d443c85a5077200c456a864f1f6a050c02e835f0aa2184c0de88fd00662b5c27b832101ca06fc46b8045035e051c3be85710e4621ac43688070f9e11fc14d8ac70c52293a0a3c5a50772193c0df88d7037225d40d7815f0c4a293c563829b0ade11fc3e64143875e166c38b82170e3100c60de815b11fa00cc56b84f7064203940dd8931037e235c0dc8975035e0ebc2cd83b9054a122c0a1805d0e2e1c640b0814706b20d740c28a9114121d5c0188691137d058643c81bd11fa06fc46b81b912ea06ec1c0819906fe0df43be8769149e2a940b0802f006207cc4df4147854a16120a1c2a509ee0c841af8143033a16120a1c551091606d2019c0e502b621e40de88fd037624c40df88d7037225d402285a1076a06bc1d7859b03b200cc18e8313063226fc5528a910bda059456a877d091615c40a187190d9e084402e86931576154427a81b6828706f447e81bb126206e44ba81af0cbe19fc33e8acf00ba152c27883de81cb056c43c81b912ea01140dd83af0b4a166c1dc873d0e6e1ce45ae8ad50efa0174377864f1f6a188c0fd403382b60cdc0ec82a1037a23f40dd8931037e235c0dc8975008a16841da81af075e166c1dc839f1f661f1c49587770066217c3cf8abb028626fc0188147159e0bd438c86d300ba17542f5821f15aa0704245860501ca2824036826a8287056c19b81d9054201140a1433790f206e44ba81bb07020df43be8165154907660dd815b126206e44ba83af0b360d641af8a9103b201720a1c1bd11fa06ec49881bf11ae06e44ba85a1035e0e7c7d9877710be00cc55d821105ea2b3c278814280671ddc27a803285eb197c33d805d0aa21c42150c1bf11ae0a8415289bf0bda2b520ecc67d0e3105962d08593076a0e9c35686d10c7a2cda0afc5a50772189c3274033806605120adc15b02bd05862c983a70dde220c31e415f837206ec0b0890e810f205c3db82f4808b164c0dc83a7037a1b54043872f008a1ab4355813a808b021c2cd83af0daa1c5c0dc81bb066e01140b2815f0dc22442022c6d50b260e9c39786930e6206fc0dd8633067601141cd81591126122c23f89330c4a24ba022c39709ee0c842cd83af0daa1c5c02287390a1e14340df81af037616941dc81d9100e17544288fb50d8e1c2c3e6856b02b2224c15289328ad706fc0dc88a1054a) (ReplayFast.packedGroup 6 0xa8c38780c6806f023c1a283af074e00dc24f85310a5e0d3c16382ed0b222f0c63c833d0e8900de1a28c31037a06e401b84d902720094003813b05da057c1a28075037a06e426c8139000e04ec0af81bb014605e4053c2bd076d028e0808be880eb0ee41d3828b17962dfc13a8b070f2e3be4051824d0e8601d2051c1b903762bc40bc4037806e000439885a10b2613a40af409b81a6094c4594075876a06fc0dc81bb075e0ee41d38bcb16ee2c2413a80d3111e055c44f4037868a16842c981b9037a01d417685a3026e066400382c9058e1d0c19a8037172a0c34604807384a6010201bc1bd037201d417686db16e60d1404781bd0b42164c0dc807505da168c36d813707720e9c14580070e862f0c0df83af0b4a2e7413a80d3006e2314202840b0b92029c2ed88c7084a099c0394037837e0ee41d3828b037a22240038743076a0fac05e8037026a08fc4564075868a023c0dc81bd01360c2439886db17860ee41d3828b000e1d0c2d083af0b4a01d4202840b0b92176c05385fd084a099c051806f04f62ea203ac3b9074e0a2c0038743076a076c05e8135047e01d41f2826108361734051827b04ea30fa051c1bf03721c8a03ac1db0b420ed40dd83af077206f42df82670da6046c1ec81f50146247c47b89a9148627c403a854483eb06fc0dd81bd116a2344448888b11a622bc03a835d0a9e00dc27a8321150d028e0dc81bb037a028c484895512b623bc4b6831f03e909861e185b708420f9209ac5c90b76029c1f240bd800e1d0c1e180bd0a86109409a41db837e06e44678a41014625aa09ac5a10b36220c26b82d0817b0ebc1dc86cb0a862e742e480a704ce01ba053c4210b31026e047809b00c61d0a04dc3b9075e026c1868260813706f42d085930372168c1dc83a7068a0a2c04783c3037e06ec04d8bbd172a029c20d8427001a3d3c09a8b6d01a6225c45e807511bd029e1e18345037e06e40378423001a3d3c09a8b6d017a034c45388e2813706f42d085930372168c1dc83a7068a0a2c04783c301360aac0068423084e029c5e581011769029e0378ba302022e3a037c1bf037206ec0398863014e27d40378922814f028c053898281370ee41d38345051604d404d8bc2817b06fc0dd8927119601bc4fc409b837e06ec13a8927119627e40378b9c811f0d142848593037206ec2cd83b9074e06f4072809b0a7214dc3908fdd1fd21cec003806500c20bb418481390516136405e82d109660e6c0478bd7175e076c3f08ecb160d076e28481da811f12cc284808f17462e2c32d84a90fd22c1a047c5090c56196c047462b97961cdc129830d18390e6e1dc83a7051630e46228bbd172a196c25487eb0df6076e20b841908ba01ca05ecc7d191230d45e3865b160e1e6c3f784a909660b4204dcc6301ca06fc0dd85a50b360e6c01481db173a02f404d41db873600a41e283450a1206fc0dc83b9074e1c5415180c7001a09b4146845d0c5618c420c8f5d0b6e1f9c19a874f058a09240ed825318251c560dc81bd073600a438a8138873703941a285a507720e9c1cd828b178630c428481bf03761d2c20b843500e6026c5ce474b8fc21f9c76587498e9e2c0a3a2cc310e6b1cd47b5474381ca129238ac0030e291c960df81bd0e491d0626482128e2b06ec0de87148e77000c2c981b90376166c01881790a7118ae2c981bf03721694238862b01891cc60dc81bd0e75029621f8259030d01ce0df81b90e6201cc0528075113a02a445940a5837e06e40dd888f01522232039c1b9037601cc0528071120d1cc639f80710e611cfe0df81bb117601d444a473d88be09ec41445438a86312a39dc309026d1ce621a88e88e6f2ac439acecd160d1cc60dc81bb124a028c4864725804a0152391ca45118602944b047218b26166c29c834d0a6d1c6e13a8a608e2b12ac08d459f837e06e42cf47138b2616942e384768d9706fc0dc86ca81b70f0c06d470f88d60a322a1c54318dd1b2e4b186cb118a02a445146cb837e06e4365470d875e0ee4131470b88f23d5455844f7837e06f401284f68e03133c26980b8846716f411946f1855e08fa06dc02301b50e261c4834e8ddf0b4c16146e78b2e102a371c4d50b7e1a321afc7150e3214742ae84ae84831b44120835e8407080c15482048c8f1ccc323857d09611b7e27f85050959134627e84d08dbb0184031853c8db7009409b467d8c76375433e8e7c8c7718ec74885171bad18ee28985111bc10aae1e19012835b0aac31d416982d206b236cc011080105be0b7800c8d9b219c30f42f585c20bd2364c2af0a3105f603180de822b0af425884af022a04cc0be46258252003217ec2fd05aa0b0a060c2c3058a0c9406043cf8c4a092201dc75d1ec600ec1e781410966047a200c119023e157c0cb437985860b140f1837903c903de07b82350802016a28ac5151b7236bc2888dac8a2b389428b85151c31104e01084128cd7138c2584381870239446e085171c8d0e061c085150a2236fa1c0c66b1b8d0a461c082908d8f0b4c17e82c28d8b0c2435e46c384261394184894f03311ab617c802d0d5a0b0a359c7e10d630fd441446ad85f60cb409b46ab82f20e3416345638ac6065a17ac2f505891aa625680010b7e0fa205ac097092602d407e42938b620a4c218429189f20a421dec5fb07790fa61f48fae8d4f)) (q (ReplayFast.packedGroup 6 0x27bc1e84171895605c408e45a180ce067a150c65315520a822cfc01f0b860b7c0aa82c28b3716fc14942ab8dea0aaa2ccc5ab0d19118e231842e8b27052436d459185be00c22c3c4fb095915be01489188ad30b8c0cc454f85c60b0a2a3c2e30a8b0b14161833505da1cd22a1c2df033114e61c1838d02f1086e02f821a8a53141c75d86591d71141e32e865b1d8513de17c86ee862315e4188853b033a019c0618555085d0c462bc850681f7017c0d184f7007e03ec18844f780be0a0c07482a2891b15d424680b88863018c0cf4155870607940f1832502a90f4e281867e82bf17fc0af83d30a5210c227ac27f03fd1336329809e89530e841d6828a875f17341d744a588820964308417d878605f2250c4af095a146c26f80b882db16fc34783c1003e047c16282c302420d9c2b1816d0c49126e32986c110810fb600e85a6855b1c9c2fd826f055a19341f6448b9baa018c6894477804a2b0a222c02500220524222445388822622222c05900a6127420144338a5e3df2216c44104b6112a214c4b1095a14242598f34884f0fc410c81c90c2e17921f4cf6307d110967fa81c8884723a4125850913ee1eba05ac3f119c5000600080b4884309ec77d441b8f1e1c1c78d8abd0e0503ae0758096880b2aa433b43e99e36136a08dc65102350f8627f811a816b063405a43db8b5a0af42f643cb8962070c25743b982ea11bc36143b7887e061a1dac2c50bde00f21d7c7270bf618da1c9c3490e0a0e3c163431f87261cba15cc25903961e3c3c58f1b1df2205418f841681c7128449c80e2842308445b341ad857206b21d3c3fb11b10e6e0148b0486f3095412c8d0e86df181c7f8435d8ab6125405c40e38916038a1a9c25504b2347a1a2c361070a00fa05dc65d01750c8612d843f0c8610b218fc25912ba0c36370824a85ef07c47668248837f131c0df42f5891e02e2168c1a3026d0aae255868e854b15fc2744099891a0262071c2a501c50a4e00f84c903e904562998fe9022a2182041c00302920464041836f0db105d636184e50dca05d42584291825a1002130c45f0d66106202ec64300ba1f9209cc149027109762fd856e849b131c0fa4237888a197431441f583ea12b2113c48f093609ba018c03106f1084601882f483eb00c41f441e180620f2a0edc0310e01070e0188290837f00c435441bd80620a4a0ddc03103c106e60188226833f00c4108418b80620bda0afc0310999055e018825c81af00c406b415580620d4a01ec03100790416018810481f700c407d40d58062035205cc031017100fe018803e828f12d4799413597420b12072c2ed09b2273205ec067028d02a62c38a62814f005406d409b800e0152049c65507c1023e26582e30d1d01de129824880eb019c21440718022036a037c011023501b63a387de808f0cd4020404382aa01da01bc20d039100ce1e180de806300dc01881b9037a00cc0018007014e04da019c03301ca010c2528b9c808700cc00b8b9c806716842c981b9037a00cc0148139068a1cc4021804709d20f1406f4047806e00c401981b9037a00a40368136808706e40de8033005204dc176803700620cd4037826d00863b3c5b6404398620ee418683b5046e06e40de8033005204dc01b803100da06e40218033061a039401b81bb02f6167c22e8c1304a60834023406f837206f40198029026e00dc01881bf018a01b600180a6808f00c419a81bf037206ec4d18953122a22ac03881591e3e2fba019c30d01ca00dc0188335076a06e40dd83b9074e00cc0238b6517720d14129828b046e2ef4125820d0f4e268c4a98915133e3c942b481630a8e09cc04981c2808f0ee41868033068a0e9c14580470086039401b8031066a304c0df81b90376094c12587af0ec201b45b682751166256448b8071031501b61298593037e06e42d280d30136298c44e80a908e21cfa019c033061a0ed40df83b9037a009400a872500a60ffc1a28238808f00cc186804301ca06fc1dc83a7178e30641a28253051630d413a809b14c22de4640801507fe1c92019c06d061a010c072803700620cd40df85a50b360ee41d38453068a0a2c019804700de117405e8075186a2de40478c1880eb10ec03a40bd837e30b45b78c0d011f09d404d4075837e01d46048b6b04ea034c463407584a63c7a023c3b9076a08dc2cd85a500da114c0728b6517722ef45e38bc104a6083421d89a080670ee41d383450516166c2d2804300da114c18680e5006e00c419a81bf037206ec0238bb9178e2f04129866f087613dc45c89f5033e3c7c001817b0065011e02183b9074e0d14145859b0b4a01b422980e50b2611c40374043861a00dc01883a7075e06e40dd808f000e05ec1a785ff0b4a01d42c9843308ee011c31686fd0b360004218870d094a116c2d080250786010c20585ab1f5e179c34183b50b9a1b4437140478b4a0f0c0478007000200dc01883a7075e06e40dd817b069e17fc218859b0e1a129422d85b707b20b42021c7130086011c2cc408f806e00c40dc81bd026e0af40478003076d010e38980428147095406c408f806e00c40dc81bd02721cc41d383c30b42164c0dd83af0b4a166c0bd800d069e17fc21884e9095e0f6c3b24075837e06e41dc83a70052019c15180c708d60d141464037837e06e41dc83a7068a023c01b802900ce) (ReplayFast.packedGroup 6 0x95435744238872108a38bc3350f091c566ee84b506390fa61f48a6a8d730954023c2c3058e0b2402345619baa153c2b086b91ba637dc389c4b50cae0c72361c6891ba91ae66ea85610d13196c04f45618a9e1b546ea85611802300c6db8dd31bd219e66fb83e9053115862a78dd50ac213346e845619baa10e404f85610ca609546f382c3059206aa2cfc20d00a1116613b82c305921ae2212c2c90849108e12a842286cf061c384843510aa19e21b2c59f138d021600f83c10b7e153c171878509aa047c090836511fe02143124359840e0142112c01d042107fe164835883f7196c01bc20d0fca15247658f2503de296401b41bb803a06ea0ecc5c105c22d9c16283670d1100f625884ad03b20c243618f8708b1009e112802703f600f40ff46f78b96181a35bc1bf0c2a003207bc4e10cd61a8c0a480f687131adc37b838887fb16ac14943dd835e1f4c02742e585ca0f72150c4b505410f961fe83e48e23076425842798b9a1c9c13c85030ac515866db86531b6902162b08085032d1ad60d380c68baf094c3574221887e09640e3878f14021d8478d8220860f0c1c2e8802d0409162e0d1869688b311642c545638d6a175c35e437186e2158a250ccd919e6083c66a446789421494257442b8bfa10ac230846681ab007c06a409d8036027206ac411099203541f146878a02102a2c3c5010b0d10f628d843c86db16641b68686839f00a40e740c980520322387cd950e1236421b6c36d0e2d125624a84028e1b0abc4e94519802a13ec27c8518889f006c261844e8c6f095431b43e587f202e217ac5ed09861ac417a83e482bf006c0af45ed888e17b2231c06708c51c0621a80ba8df7170c149466b8172041433546f9829201f226dc7e709b51bd67ad87488153083405445e3809e280c2f1468f8a4a1a3a2f1c2150bc51bbe12c82551a39099e7de8267056618e2371c275009d1b6612a843908961b641648827058a1d3c53746d98872184203cc3d11fee1f541648ef914de0b1201ac7af0f4e1d847b18f2500f20f3401a81c6884706ac16482c5066a108a0d5c1cb1fee1e3c2598f1b157a12ba067c06700ea02f42358555074a033c0d5853a87b716b41ed82c6871f16b41a482c7058a0e3c1edc3db174119ee329865b1cdd1946329852889a3142440841c584aa071223bc2551401017632c871d00b90ef62d582c705861be4195c4d10d6d0ad61f5847680df052403742398a9201247928f5b0ca105a60a48400816319542a440598292009404d8059056a02c411c83a3065605a408c435f85da221a17dc47701360bec33d4329895e16e4162836706510d0e1af836d1511097612e83bd06860d7a0b6c2e302d90446001834d10c214d4088817e8c8b0b6c322444586fe1112369c1490d9b001c00185af05be047c16286cd02311abe13b82f681a7094c42140ab801e1b42021c25301a611e413a87890f1e1d8c3b0804301551a2e31282c2865312b4161868b06521abc12044db8fb2136a2ecc01b089a0f8a1cbc4ff072d033e01480ce868b0cac1a24325864a0cac16140a98882096c05485d8865b0c9c19682c280030004424469780c21a5a368c3c31685025604a8097049e1ce2365c4c90996171235dc259079d1a8e2d2803f05aa0bec1614595842a284a233c467017114662ca84ff01c20202227c44f07c5060e12a818281170ac404585188d1f146c05c46898d121a3c28186a2807708541f8803a884b083421246ab8aaa0e6429e469b8af611c2189c2190391051618981448c57194c4f1415f80c6057a156c5cd0559000603080008b2300742c8416d89aa05b230bc3470d5502de2c080b68a1714c47be4507802e18aa246c6570a0d04e6012813887e7006c34d4189802606221b3c3670c2d0dd62aa848c86bb14041ae431780921d3c1f9413787821fca07cc2c3021e04da02ac0db0786003402a806301f10a6612a878f0f5e071c0e5824b04920c5c14c82cd06ea1f0a1f7c43904aa3ccc780850b0faa1f6477c88151d8a092c1248611038e072c1ba829906aa1c4418b83ee8d73188c7aa81c88d5309543544491892218fa359c49317910f8627c83e08957031c23684aa8d5b094c314461b824a07b227ac105096112ae23280b8807b0e1401e43978aaa15cc05c41d986121b94272816103b1080e1cb83070ba2080a0ecc2c3096212b425586bd0b92076216ec305005a01940d186ad031e0b1c1a3803f09ea09fc15a80c4831f063c1a0817885af00440bb417185ae0b7401f411d827a0b8c161812d00fb0b8c162813d0996087408e807d02e2156430d46b18bfe14bc21546a984b2340a346c67104f61ac43d44683887e0d2a33fc03f02ae08b40ee41478876051a33bc2eb1e7d19460f78a59039118de13a8f191561087e295821e837700b40dd462b831a3e9a314ca131d9a3d3204dc14901351856001824d8b7e09320c1c27b07e620c44bf407b8ebe3cac03d83d10306185204dc003013502de1e180b708e1185e37a840c83c3035c2b9801b089a0782303c02d060a08122f6c4430171057e2ff810d0d363d4c247815e8bcb083c21244ab858e1aec35c85cd02c108ae32e8548840b0b0c101c203058d070e0968119023a000c25581c28407080c102822b0689169e2dd82928b4b0b6c54441558b7a00740aa41ed831a07b22d1c44104b6)))) (q (q (q (ReplayFast.packedGroup 6 0x81c2fb40ab84ea054c12a86230f4e3c9423c81cb19c60b242d28025015600440b444fb878617fc0ff824584a22be40f584b3086216841a982451a0e35a4263c44100f10a462d28290848b10c41a9852f0bfe091225cc65308a5091613a83430e060cd412287a90f4e3b2c7928a5d160d07fe2dc81fe896f083c31b447d9af634ec1c0c2530e3507fe744863d0d9607aa0e3c087009e071c0d5815d1bae36ac25b81fe809f3754309815d038e06ac043804f07021a4c6f0863b0ba627f44ce404f87de05740d580871b5637646f0865d0fca3b2c027415d838e021c0ae847d096f375c32d8ddf0b9a376a242c3050d7111f60ae81ab010e0fbc32d847d07030e046ef447d9bb20a646d543ef838e375a13ecdc10b9e3792027c20f04fa16cc13b85f7009e0fba0aec08708fa0574189cdbd0b9e376a0aec08708fa0e046ea80871b5606ac23e84b70c26174c2a48f251dd63be42d984851f960cd4164867102ba0c4c1f744b79b86174404f8df088fb11f445b8daa88fb06ac6ec44278876283435343818ba236f218dc0171e290bbe129843b00f1071e6d580870b56375421181c683f70f743318669084d071e1498dc88357021c2e58dd50356071c18d8dab1b7a17246ef8de11bae0bbc0fd8cc68637021c2e48ddf1baa071c3448dd6838f021c1fe81ab9baa021c2e481c7035637246f0831b1bad071e04381c708fa0e042e485cb1b7a377c6eb8d550cb610921c0c0a10b8e17242e585b31b7a377c6eb8ddb0cb600dc1c086a488fb071c04385c91b6e1b0c6d744738dea194c02444258dea012220ec2530d4910162eb82530c9d0f3600f8f14865f1b3c59b832f05850a1e182828687470e8c1d5834f0bdd0e0612983ee86f71d3c26d436180562c121abc51d0fb50ca617184cb0651021e30380868127092c3d68092810f021c6de431d878216fc7c44087810e36ac2dc8dd8837f06fc30a83c11df909e613c84ac85970bb42124087863a0b2c043835707020dec6ea83891026216c0cc86e506120d8419a834f006e0e1c2c98ccd19a2144404943898cba195c6fc437b893e36e428a837b1b690d5e6d580850b4a16ec1e0823d0b6e0664372830905920cd41c486bf06ae195c6ee4357806e0d5c2028efb096609dc1388cca863b0c74165430d841a0c321c0c569010d0dee372833510210cae6f586551bcd0b2e04382cb06560954184804686af09543528df2865736a46ea87130ad236d2165c2cb1bad0bce0cc830906561b12165c087007b139401e429984aa154214bc43905323d8c78d8f01079a091c20b84b7097211f42b287f8838f37540d5cdab0846372206cc2550c463d5423c40879b7a0bcc06c8dfb1b6e300c60081ab078202146fb8655038e37c43f28ecb003e040c0438ccf098e11ca043c65500923b143f28ecb009e0c4c2cf847906f6021a0e3cdd50b4e37a40e382ef199d071e32a8c0318020834024859f14923b141bd81c9038e021e16682cb052e021a06cc2f301b2127c0ce8dab03560f046ea8357010a0e046638015083a196c24f8051098f0bb47a78593109a016427d82a4883b083c6ec42fb9e9e016617d80588703196c017820d0476378403585110b3e3b14176841d03910d5e06c8dab05e606ac6ea81fb1bc2331c177c701097503666d581ab05e603640818dd680b3164c426857f00b1040e00f84c91efa12b427084e30a7a165c0eb855907c63d9420540d98b760e0432c80d90b4e379c03588130a923b1440c881f0e12040c66483ff04e212ec25984350ce6182c35f86410be1040e5fb8bf3041a29242cf847903920dec177829706ae040c40b40d9870219646ea84c70d22332425d843500d61d3c2d48f1b01b2105a348c659006d131e32c84c704e200dc66343818b760a4c6f542f39b560e0417985b91be119e6348864f85da011a179cdd50d120e046d58dd505e6027c3298def0b73083c2b0c25506bf0d7c02342f3870236ac0d583c105e6005435b856085e7331c3b885bf041a0bcc26384af095a1bcc32745619bc6083c17943819bbe06ac6ea8689063b169c6eb42f385e63794186c27714263b3431142f79eaa3d320d5c1ab1b91036612a830d01b106ae0d582f7093e375418e8381093e08dc4c0431d8ac206ac17b849f046e0c740ffcde11bb2083c1158f2503fe3d1a18ecdd51bc20c6e288849f046e204c42d87150b721e14171831d066a12cc18d86ea883b0b2415f833510b21a6435089e5083a277a319c511130115860d582f7093e08dc6ea851513010bde0d58dd50c6636bc11b8deb087209544c080d90dc23fea0d5c2f71b7606ac2b08da90cf2373217bc1ab0ac20bdc6db8dc51be219e617682550d210bde361856103560bdc6d544a78876296a1f7cd55198e177468942f79baa0bdc2118dc085ef0bb412a84230d22378a0d5cdd503560bdc3448dd285ef1b546ea86c31802300c6db82f71bee0cde25a8f011ec60a6217bcc0318021b5432f82b588720fbc25383368357158417686d51baa06ac6008c031b6e374c6f483c50cf2371410b86af1be906ae2b082ed1baa06ac6dd8dcb078a36a404f82550ca60bdc6e88277042e373a0d5cdbd0ac20bb46ea8dab03561c1c6f384390ca629ac0288f63040e08341e682b519911c1e6ea8633884636aa0d5cdd70b7210e412a86d9035601e438386328d5f) (ReplayFast.packedGroup 6 0x1024351823501da014a12dc6a70fbe1f9c79282518e9e034a0f8c00703df04040ae40ab8526338a012c4ef0bee32c200ac0ab000e00540ae88611fd2045416482ed004a1794003801502ba0d346c28d8d0d121b946cd417187822392055c0ab000e00540ae8861069a0454164802502e217ec58083d703de35ac12a84390db2106c0e541ef8daa1a246b98bd917aa1c4c15a4171800e00540ae802510c20b2408a81ef02e2363a0f7c007002a057443082c9069a05c437286891b4105c613b8f570c4502ae003801502ba0454003801502ba00946c188611fd20d3416482ed015609540e587891e4a3b2c2a481f10cb6195c1368d8b1b120c0c1d7864b02e102ae1768d8704ee07c47ad86e50156362a07cc4b50cae0cea012c007002a057443082c91eae2ad200ac01501f2001c0128153027200f46be80371afd009600a8025197904e610e813d06521e1417182aa804b00940a980f908de00541e2800703ce35e410780e5007a164c09c86f907d635fc17684d91afa29dc1d489cc815f194c6bf4015802a03e400380d9015e12dc67240af8b4e036405740378ca600da057c3c502a633840578ce7042e00f46758cdd07d233a2057cce108be02ba0cbc5fb0e4e173424883ae81cb004417d401581ca03e40128015078a079c7be83570a4e0f9417d40e5800e03e401280e502a611bc2c9844505da081c0f78f5b09b6065a072c1531cfe11bc13a8a830f32211401e86f90b2604e474280e51d0503de1ed82c4804b03e40a9846f06ae00940a4840901ee04e20b9c3c10dca05cc47241a18a9e0bca0b1c6ff0aae1c62057c27504de068478d80af02c6106207cc101048a35da054c1e7041a128202cc65b0cae368a00dc78f0f5e034a003c0a9086202a42d080070152006c0cf80691b55001e0548433003637fc07c801b015214bc2ff81e71aba383c0038275079612c425784b309f20f7402c8cd281f302a4297801b078617546ff8d1f095e12cc003877f042e09742ef84b91c29001e054852f0bfe006c1e58007072612bc258815308de384414283b909c61ccc07c82bd0e0902fe2dd83fb07e500ce03480328153006c05482f7001a36ba00dc251017e09442d0801b0152375a128c25b0862006c054800d04aa094212dc00d0152006c12d8dd706f210cc6a94379881e0de4245819e86f30e0429784b1095e067c6e48dd909c2138c00185bb05e9096e006801b01520de4128852f095e12cc0e184c71a0109460e18d5681530034054825b04a202a412d839f048a35520c0c657030102a61e680bf01520e7c6d543cd801a02a4128c39f1a9e151c6da815f8cae1092088c029026d02a6088825101510446054815f017f14d429f8067078604441a680bf1f9d0b2e43082cb1fd1057e1cf815f1a25060625a845282bf02a41cf815f04a6019c1e18795198e08343568dd91bb601d421a850d1b91057e1298067078637243ca8cc7041a11e4356878f1bb63d8c03a8217086a3d446ee4055804a0152097c2530e15015600f83ff029212ec2218054815302a4006c069001902a6054839f0bfe344c6aa8253070237642ed8b011bbe057c6ed40a9873e0f34054812f00d23722097c00d1b9102a61cf812f00d202a2097c39f001a02a66898d550152331a006c535078604447f4834d001a04bc0c043cd873e00cc0348dc900d2000c0a485a508020b241718d131bba094c25a84411fed0e7e24f82f6863709dc27680dd1df50bde00d81011c1909be3cd87af1605096e1e180630635036613a80d884a3019c1e183cc848b09540e141ff8136037a0b9c30902e507ee2be85e683af095455c41c38c9e1cda00dc1010035065e6b484b71cc1059600b86d082bf196c35240ab8cb60122021c20d0c51006e021801b1a6e02ac744815984a619e2055c043003634dc05585c7080a3a2a00dc043015616ac0f385ff0786018c0af8e8d02b23a240cb842f0b0608ec0e18e5f08ae3d4c00d81650d0d070e6718e89041e0f1c05a840703863a2c23586311aee09d44d541c384ee07ec0e14197841e0f0c21a8449032e397a0e1c2771491057e0af81591d12095438d85511aee01d4745415f8b56057c72f83c3086a0564744820f032f095431b850d1aee1774671415980c60f0c2e38e8b061a160c6714043815614bc25784cb038614bc25884af09f212cc2ff84310b42010c0cb85cd03ae10ac21a81ff02b235e46838d690f2215aa0ffc1d70a5e12c425784f90bfe0f2c00185ab05ea1ca42f3419788fa3a4a0acc2750bfe14bc2d084310386010c0a9846f03ce174c0eb85a50bce065c317815883af14bc25785ff03ae1574358862d0df9016600187db00b212542154043895e12c41c985c90b8e191c6bd8d3b0dfa157402180f719cd070e29784b1095e17fc1e5800708620e4c2d0815308de184c0ff85c90c8e1c1430f80f9057a070a0acc26502b107fe0f385a10c260ee42e940ab8c7a09141e181ff015635dc1288d370bba0c34671425183fe09bc12285bb1cbe0f0c2ff82511d1a096c17b86a50cd2199c2d14245878617fc122826f83fe09bc14c8e8885ef094c17b81ca84df18f40f5852f050a1a147be85c482b30d4c48b89fb02b225620ffc1ff09f63a2c0558d77017a01d42aa846b00ce0f0c2ff82510c7a16ec18d8e8d1a6e116c2ce864904de3a3c1978653073e)) (q (ReplayFast.packedGroup 6 0x2c142d98606840b07c4706409183e20b74706802b07862c1474882050056080c19e8d3701223a3a102c203046e08d468a409181220c8a0f8c2dd03e2079c18941f185ba1a0400b843703e2040432e82351a2507c60808de0810f0c8c3d686ec80cb01940158849002e06342d98617040a191417c803f04fe098410d404f809e09f404341d58202021a029c0e7001e014a0dfc65b0cba3a92076c0ed0a52195475e41b98a76019c2c78469048506ce3298e1281ff03fc1d241af8b4e040a0b8c5c90be904c61e2839a822f14c403183c5109206340bd81310be5039619a8420817f0d1c1ef40b189320dd40e7404d81621c2420a40018b760f0422481d5017e0fcc026800107ee06e4234821e809b01a400f83c308920634000804d01fa043424e85ad147501f625f84f480bb01747058dfd000e385c03e8e0d0cba383c0728dff045601247958f5b022e12cc25a8e130a9e0b8c17689cb19a61a546084117878604040d78dab19a601a406f40e59c1a383c00f80071c2e19740248f5b086e0f0c0348ff102e235743718cd280fb01f4042c3c30772084c0cc8067022d01f604284cb03e21b7c03e40859bfa02140038e171c2a19641e18e151c1e384c3608dff037e11140d980e4837f383c6fe8cd3042a0fc442040dd8bba334a042c5fd1bfa001c70b8e0f010a0c74709865500923d6c06e8cd313960bb41638f7d066a134206ec2b9037d02162fe82b9010a38546fe80071c2e384c2648f7d095a142426c881101ba18aa0b6c16d05c6135424480848637019c78a42cb8d1e130423341bf800e029c77580491df21bd46a78d630ea20cf40df80630d5106fe05381bf1ac213441e5405d9c1637f402e82cb06350cde21a81868637001c714865d0636389a165ce11000e385c32e80491eb6165466982cb1aba1a5406d42cb8cba109207fc0ff039d01766fe82cb1c1a017470e81151c460c6c32c833680bb0b2c6fe8e0d000e383c7088e1704ee01740ba8e14822714c425783c502250cee034817085970b2c7054337807a3882165cdfd05963832195c6551c250b2e6d58e1105960ca470a42cb800e385c32c82ca8653139438843138202021c0278312817710fc05d432384a6092a186c6430d750c0e02f85550ab217aa17dc517067a262a17bc6591cf10bd612c86a485e708b478742ef84b21a0a165c33d1db10ae6298806907950aa628b833d1021097612e8da70caa368a150c1e30de2079214cce770caa39ea14bc1e30d920792137c3351db10976329825c84c30abc100425d8cb236920f8c3290a9e0b8c33041ef8396395c32c8e58839719543298e5a83670fac103849a8037006c13d84d9050209820d8c0190421057625f82f48153070405441598b560db20a9c43f0571050e1c4832a81f3167428c403d82ea00f2076c6930ca10386247869a811f0ca404740b785520d1205ac493016d00460e080108037117c00d80dd0d19011e28b8037867a267200dc143073a1cf200acd431cd606c4679401182a6006c08a83c50022005400381e7007a011c107815902720e6c69e8d3f006e126c65a83eb01c9011e1e28011002a011c1cd8d38808f0454003803d00223a5c00a822904a6398402382ef19c9011e0768615099a3a5200dc153039603e400a80071d1602d40ae80650222011c00d8e5e816b03e40088e89041e005400381e7044234dc2b7839b1cbe038411d8407016a21c2070c017073615bc014814901ce102407080530d46120425e82af08ca11440d941cb8532004400a81cb078a0e6c2028d388397004407c8e8882a703e400381cb02a6057408a8e7c82a7054c00381ef04ba07bc003820f02723a0c32988b083df03e40038e7c8397001c0088e7e8223019408841a180ca03b207cc0f9002a00a4003813700ca07ba07cc1cb034203e43448e66834306840e5c00707ae07ba0d0c0f9002200540d081f110c20d3416482e30b1634e469f82a11a79068600a81f100ca006a07cc0071cba004400380f91cfe0684107830908b1068674083090b9a1c9c0d040f980220054003810102ba03e41a6858b1a6903e6129886105920b8c0e5878d10323a1473f86031d050046008801501f20f1429989b102273fc4089836e81f300540088065022209bc07c80110596337207cc26f0022001c07c82cb02a61b546778b8116fa2184171829719ed03e607c82cb002103e607c801102a61b5443082e316e233a45ba833681f30044003886105920b8c07c8cf0808f34dc0238e8a84b7195c67840fb80ca14b40d3817a815712cc2b6401b84a60d3421d825b003614243b08af702fd011e7f4886106460c0407d4011808e16ec149804703e2005400885bb07821c7c055830d1d150bbe106835e856b0d5c33542ab841a1582023c26f000e011c155842319ba0f141868e63042e399401b803d1ccd0aae137804703e2397c0f88ce3041a0c3474585fb05563a3401b8e8f0e4e1b641e4847685571c5c23b426f80220052128c07b0f4d08a6177822904b5011e003825104aa011c1768887041a3382128c1f1000e175400a82511cba09bc73e83c50efe177410b826504aa0eec2f48d350686110450d866500f109be003801503e239f474083c50bba101469a425d807a3a12128c00703e2005473e83c50bba34d411ac0491d8a0942076c3c114e1004601480110292) (ReplayFast.packedGroup 6 0xa0c03980f7875e0adc0ee40eb9ec63c6c21340e388620ec40cf859105be0ddc36640dd9d5e0dfc272815b0ac609e40b040d986f62e5a06bc4cb0ced01563958054814f0b7c43085a5014d035617e867e81530d640ee4091938e0cd404840a7803a05a2048c2df05860bb4024801d00a2081c040c1dd049e074a039c3af032e152a02ac1630e09007e14481a901890006000801100e60a4c2e185a7003e13242cd84ad1efa01540af8091010206cc70a409b9efa149c1ab84c9095a10cc1e0879507ca03e404d408189be0202048c0111c22384c3298e15077a115477880f6810304142328227055a0f8a02ac001002201cc14985c31efa149c28485ab0992169c1ab8215003e079c02e83c100921f9451f8f231eb6201422e843507c60fac1f28e0f19a601542f18e1080e70004008811080ab057c17c859501b9010e024874f0ae20cd42fd8eeb102a10fc791829f12b9009602f844d01d500061b283c1004a0e6c01280010526010c2dd801f0782015405440578656385a02ac00100860a4c01282d700a900960218001052616ec26484ad095e15cc00f802500ae161c06b80730816165c24e853d0dba1a7a039c001099212bc2568043004a015c2b983e50ab201ba02bc5730992007c1f185d9089e0e5c189853c804b010c00082930b76166c02b80a702ea057c012824504b9015e0218001099212b42578573003e0f040d7851f07ca0f8c048808080ab16ec08140438002132425684af0ae6085400f843d0a16015c08d80550dbe010c3474057887a085402b40558002142c0f382930b76103c02e843d099212b4257859b003e046c36f868f00aa04b416182c705920cd40128073009902a67f880a78822132400f84e309c23df4355853d0dce0f8a02bc44901aa043202ac3f908860f8a026cd410caa34f2021c5ed08c5005674886551d1900061b28001002a04440b68043014e013402a82b9096e076a02ac1d70472083c6c6404d814e05b4026865d0cae3afc25b8da4809b029c12a81d700921d3c11c820f1b3a1d4419d8d58808702a40b6812f003e075c11c831d09dd000600a8111008605b42dd825500020ffc25d8271014e10d4267804d01da076c13a8637079e081c3208170800305b400082ab0485000612a81d700923b143a7847919ee33e465f8751030e332421a800100ea32dc20e8cf480870154021404d84aa152440f860f047219041038171065e17e2021c25502da013432e8657067233f40218ec0809b09540b6801f0a92075c7928479047208241058057063a01243a782550ea2152479284791006075c2dd85d5003e2d8c6618cbb009a061c186800109060b34658841d046a0c8a02bc31d1989005606c8057022205b41e08167002a0ae4107863703b617740d080e30285005612a816d005e0f1c02481d70e9e08e41078eb71d6a36340b983b70029059e1e081670cba195c7598ebf041e18dc6d285dd03423534110838882cf09541e081d70472083c0b341739d6236143a881a11ba9059e74a8e7f1d3235e41db85dd1a71036602b811101b202a6054856081b305b406c812f8cba195c75140d984aa1524792847919ca33b46708ce9041e0b040e6405782da015a048c49903fd015e06c84bb04e2134c14d8399038e12641ff8111003e024401181a100ae06ac103810101c7038c1a182211a8a19546a340e383fa17dc19e8d468123036425d827109a60a6c1cc81c7093211ec29b8435022205cc0718549103e0242071c265097610d401785d504aa075c02481fd01461524352874f06aa207c124860f04e6059c0718833117e1ee437088a481b30a6c088801f01b204bc12a82ab196e33dc67c83b719dd04be1e08ff1046d036608880d905360444165865d0cae35346d2812f19f90a6e08883c10636177414d817382e603b214dc4bb086a152440f829b0123075c387809085370f04080829b03550c6e18d856f01b10d0e75586551d51036616581db01b2090a18dc3c107360b2c32e86571b4a036467e42cb8a923c9412a81d708f232f2160c51105920b0215cceb50caa3ada012c5491e4a09540eb84790049076e6c886551b29071e00f82b8836f0b2c0db897107ee076a088c365022105fe386817e8223007c1e0815f0636383408081c70222057a025ceeb00963c8a19cc5fd16010b06028881105da0b02058c59d016103b624680ec80a7008c029431d87860c6a042c08500790c0e00783028627005c26e404f809e0392186c65506cd09fe207803c82bf357413f8e0d02be03946fe415f8a8e057c70942f986a61a92165c01f0886111c15cc1db074e02e213fc27f0b3603946fe827f1c2611cc143c7411c2909fe07283b91bfa37fc70a86f50092196470b800709b6382a13ec5fd057103962428d5d090a0c1418386071c2a173c708854f1c26194c07242618caa35f2072c0e5058d090e67c865519ed08de08081aa83f70954329883a82bb130c29783b103f6057211ac3390f9108ae28b833d0125087e1be82cb079508562d68292842700b43024205888209ec186409b86ae19ac077809a8407117420f41f19fd60f52027c04f090a3832027c485009d024612a8610809f013c048802b040638543448e0a8123003421b40878b9e181a027c20503ce0b740f88091009e0a1c748802b04260cf41018e8b1a6e19f40438e8e8427))) (q (q (ReplayFast.packedGroup 6 0xec0af80151c1a01341e1800700ce00a406f839b00a2347c17a8e10809b00ec0af8e0b009a04046d5834d0346295c0fc86971c2614240a38d1e809b00ec3198e16802b00ec0088039009a001c00a404d80760f140af80110072385c00a81131b560cf41cd81e91a3d005601d8e0b00760f140af85a901d60e6c68f4011809a015c008801500d63a442b481be80d7004400a86590cba15a47474015825e005202bc03b1c1a196c32b8e150ad2384a026c03900ae0474008804d00f604c41dc404d80220134129806b03860202035c011009a08a403583c500ce1e5404282ab015101ae74386551d05015e08e803b00ae384c0038653007a3852031c18d002e09ac04b80f3023d012e0318104807300e4000803b02be09140258d6b0076057c0088d750cba00ec41f815e809700ec0af8011023a029c41f4039815e000408180111cd2397c32e80390786012c7318277083a34b42ee8a4919b9012e01c8e5f002239a432e846b00ea0c74067826d1dae042c6e481cf011201dc69640399cbe397401c8e67012a0044734865d00d63b140088e6904aa07f40258479066a37240768cdc812b00447348e5f1cba02ec696405f805209a4163813f03ee06a41a740399cbe0044734865d0072398c13786e48073397c0088e691cba144408d805f03320c243728029059209a419a80ef021a05040838cdd002e025410680d1039211fc01c411f84c60da41b182c4823700447348d2d03320b240a94111833a0c0c07b8536821b017c073810c82070004081410d822200a4077814d021904461448387054504361a7803f05062a82077c40905a20d3a057c11d015d008e01180b901de12aa07fcd410cb234fa058ce150cb2385a057c085015e000401d8007016220fc08140af810a00040578011107e02c614c80b105ed02be01d8e071c02381426683c5073603fa03dc07b1d46196475040a9815202ba082c5fd043d040e01d8dfe81ff00ec7008e051c12347437783b68097145c02540f18506193407882ba81f3055c179828c81ef0184073802308da1ad2038c5c300e103b607381f90406073a071c05f0a450376169829d0585035e01085c310ae104c15083ab0ce901561a485fb00a901462fe8051017a01d40678555062206e2058c65f016103561c280828163194c14c40af99fa196467d40a98ca6195467f4083807e055c179407b8ca619547524071849a05740f5405188d601d405e80b101fd000e001819e807701c404189c705be0b0c1c18591007602441e2801d00f6177402d834f04be077410382c305da01442a28080814f35d432a8d7080f701c4041859105be00ec04883c500f6151404086d30f2902061308d8080f7271c16f82c307060bb401d801d00f60d3c1b180a880f70b7c161801d053a01c44e38383066a0d0401f8049045a0202038c9c705be0b0c1c185910b7a00ec0f380a700e201ea053c03b010616444e382df05860e0c0f3801d0b7a0a74053834f066a024416183c506123fc42a28d0704ba07a2053c3ad06c61502048c5c101ae029c057809106e102be02c821d081a029e265860081230f1400e84cb05d6087409e80d7023e04ac0b740838076007404882110a8603b203dc05b069d01ce16f83c3003a01cc7a7817d02921b340f240738786037c034808280e300741d683ab05d2097c2a0405b85be0b0c2d7801d00c218940f64059803a0ba412f81e48077016c071805b0b2200740e082df05860bb403980af00b201c403d86270076338a03dc0910b220b7c16182ed0b7a170400e8657014e00ec74a4059815e007404885910b8216f416f854500e60b0c17689c70692169403d803b00b102be00e805b063a007404885910b820b7c2a28073138e0cd46be86571a12022e220810280b30b7c00e8059197e364433f865305fa364a02cc2df003a195c02c80d5198501ee6c686571b31016e2c885c10b5e024400e807b05be16941c7805b0a8a022c2ee867f1afa1b1c057408b85be02442c885450b4a170400e8ce9197a194c67582fd050a00fc0ab8ce7050603da02dc01d012216442de80f900b60b7c16182ed038200ec2ef8653007a3a5a03dc05b003a0b7c2d289c7022a0b0c200833500f605246708cb5025a0a044c5407b8122164407c805b05be0b0c176801d0b4a0454200803b025a10a406e405b8b22170400e800100f60b7c2d289c7069204140538ce30cfe143c196822f029e04642af808b09ae140402d40a78122164416f82c305da271c1a485a50b8216bc00e865719d2177433f850f05fa093c0534105803a02442c885bd01f20b7c16182ed10c2070401d8e890cae04042c440a78e6e016203dc0f90b22024400e82df138e0b0c430833505da01ec01d80a70b2210e400e82df0b4a271c048833510c210042e08149020a195c0808ccc820b32dc081c25904a215c2053c01d0122164407c85c105be0b0c1768861138e0cd403d803b014e096c677403b939600ec3cd407b8b7a17040e08103087201ec32b8d490b12144c4c541039d4e195c2c240f98b221704048800100e63994329803d1ccd03762de85c10b5607042c2865301ba271a03dc01d1a860b7c4e3825900f60cd43d3824a80e716442e08091000219ec03986570a8639da039c001012216442e089c706920b7c2d2867b0b7a007473882fd0a8a0a1401f84f11cda) (ReplayFast.packedGroup 6 0x964038860f00ee12cc4128827095e03ac3a7800f00ca1d442988dbc809b04c40038e3f00ee01340d88e410032088c21040198ca60062026ce3f04f6190c6fe883f0c4609540c187a90f4e0f3c22e804d07ea207c21a86b11c8a187436b860c8007168400181eb042212cc03c815e8117194c029405f87720c24272805e81131f5c072408382623592000c0011bf901f63298e4280df118415a406d9cfe01c474040659c7216847224063894e349a030c0071c5501762e083c50122132c17583ed042e153411e85990666090202dcdfd026238ac1148d26802310ec008402b805607ba02cc2251c8101562208d2680a70474720404d80c63592020c6571c8100e61d08054805f013c6fe402b8272132c04782e3036a0482012ce3b0202008e0048dbc803f00ac0724015802a002469382590012349c03483c31dba008c220802505920bac00f8e40804b0024693801d01160a5c19a817902460462011c5c11c8206040048d26801b1bec1a8809b04760a4c1c783570df60f14351839b009a0994078400980460024007811700c200344f3802f05b6063c0918194801b0024011800d001f001c71c400d800e06340308017001a1a5c0c7817b068e14ac007807d05aa0af401f805903160f840a5813a801f05941718024801b00340128164801b059402085070166014c18982e304d6003c0af84350966008c72082c9001a095401c404180a60c4c259802305c6390416d82c9001a0024007824f04c6010402c82af056614842bc843509ae0d7428185f900720172029c12302c90106030818d02f6068c187800f049e0cd4030818d02f6057c02982c90081014e0b2812303d900be0048023001e063403080011c72112404a4009805e00240f6818d00c20b0c3228617064e00fa017c00903da018400b802f078a1a2a017c40f0012122402c855b10c2018401781370f42014c03785370b1e1142017c009004b0b0c09481ec8013063403082d505b6185c01f80590012052c0c68061004a05ec0d18025061e0cd4164800f0632057a012c435081e0094004850906ea00bc2bb805b0046001c164800f031a005c2b7815f082e1f843ef87631e4a01942b38fa680cb359420780d1035a018c03680ac80b7103c0048025005e163c2aa8450805f155429b805b1fd10096004810f002e00bc118400985b60b54030818d0012185c01f8059086a005c18984c509920f142598023000e0b24207800f08a203d47d3824f0736009201ccff71c6e1c24225402582be3fdc71540098626018401c80250012037a01cc2db001e156c044826a804b0c4c207806501060b6c16a818d00c2005c4f384cf004a02e407d81a7007205ec1a38575007e03a410d82a70195020e17182db05aa063403084d70c2e167401f845100b1019618982e305b6003c0c6806100ca135c0418095813a022602c826281070c4c0c6806107b2113405c81a50d2e05ec15e81e1027501962078313031a018400b859d099e114407e405b857a049434b4059831a018400b8097056209aa029c61b058500e618786970af214dc2a98123062500be09584ac8047003c03280e4803f0b3c38489ed107900661948e42802312d432b8988801f0064030818d05be016c0f181ed03ca0cc40ab83470a720afa005c655107d00262d7801105ca16bc008800f01520024008803b078a022401783730016007c1c8838d072a21346b283c50b6a0f0c2d98487024e0a9431f84eb09fa018c43e887f10ea21bc34c8144803f0c042c9400b81ce06a40118475007213fc36d40098012002c04c80e700b2007c00885af001e055c041805303c9016604c80e7002200242d7800b012a03140d48058812b026405380e7078a022400780950156008c2c940ab8b5e00441e2808901f1029e07385af002200240058f17018e0e4402cc05901050266008803b078a02241e18d6501320a54147806300da21ca04cc0a7002216bc00780990153055c5398082813316d42d9830b0e5a1af404c863e814f1b942d78011078a022425480d4813300241e1800f09ce03843598470812b002c1e18391016a030c2c08185013211c2037c00b0d3901b613d8e3e80c738e422f8e3e80730f14004800b018e11d42bd84e88023001c008803880a70dac0714039878a022471d4011878616cc00881d480470024005838b071a0312008c01102be001c1e2802300720f0400585b3031a018c2b4806f0612156c1e984d680730f1404483c30072391a011c3c50112001c1e08e2b078a02242da8011000e35940af80230b6638ec21c8255008a38fc029845d0c721904307835b104a3c6c56240538c4202ac123825500d90046011800b0021008e1e2808900160f0c05f8095076617bc145828d069a04447ed80bf078a02241d9828b051a03dc2f7800b032605ac011815100a602dc0604095817e0f14044800f012a0a2c01f834103220ed4071409581e60a9c28340898b5e16cc0c4804e804f13dc18280271f9500b601688da8103066c173407d82ca12240f6850509ae16342cb85210246074203bc0771aca03944e28077060a359203bc1e7000e3592038c64304b211041ad404d8cd61384026406b80fe0392028c0510b42039202bc07f009d01460018070804f009c163404d80fa12b201cce490cb620fa00ac00d1c8900460738aa0800f004441f80110072)) (q (ReplayFast.packedGroup 6 0x40018007009e38ec0b680410006001c007c83f0015003600380010006013c01240098002000c02780071a4d000e0048003007601fc693400980fe00040068009007638e471d801100b1003601d807f06ca38aa001c003000200ec0124009800200240068dd7007638ec1e1802c8013003c20780050076004c03f82df002a002406b8e2a802706ec00785bd00d2007416f8009019a004c0f282970a5605fa009c03b002a06dc715400f801a00ec03f8dbc801b0404000803b000638ea005c001005d00160038005001a38e2002c00100160012006c0010017009c0274005800238ec01989d08007015c000c007010a000c0008e2b1c86166c720865300150006002883f000600142118e3904aa00046938055023a01e472086650cd210b2000c0030002005c02584310055002e41f80058016057c1b28005001200ec001800d1c720214000805d022a07bc0318e2a800b00ec001808500020174720807d000600ec04282df0586271c0aa800100ba39040068e3900320aa472286131c56390c71e8439000a07c44b4400d810a00ec001800100ba390400e82df04fa0b0c00681cb08620a441d8400d80060b7c16189c702aa0e0c2c885ab066a000413e85fd003a3bec7fd826d049e0774192807306fe08fc1d682b7069e01bc31c400b800e000c007801302620004005801b003e0034722401f8006346c2cd80a51c81006e09880130006002c68d8259001e166c72080011c72019419b80748017000c007859b1c8200040058e3900ca01d432a8709086a028a005c00304aa003c2cd8e410026127c207800b07de006c1158e448037127c009840f00160fbc0018131001e166c7208001099a0d4400d803d1a56336c72982190441006e04d800e8017003c001859b1c8204540058e44801f006c12c80130006000402d800f00ca02f413e850900320cf40498052803704c400180130002349468d842304aa38e405e807500ce11ac28d843508b6126435c8079096612b40148133018d00660018dbc80270b7c00180010032004c06d805d1c8238e40bb81310466006c00f80dd006200e412b85fb0b5600fc116808d03ba161c13384650805007e0018e450caa0bc400f8d2505f636ea00fc003094e0efc688401b8b8600c200cc0190b8600840fa84c9003304c40018001003238e405e85fd00ea019c23585a10a4a146c298845b092e126402f8131000203241d1828905060c7c01f863505b209a42d585c7058a07cc48181de8033000c000805d1c8204c400c8d2504b209fc71a8653076e010c722401980060004207805d1c8200f40018e431a4e194c2534003810e000600186f70001000e00180071c7d000e00383291c86006471c80030036391404583c5067e027c2798d648037390c00d80828033000c1948431000e391472186590e3a006472087091026216c374833d004500660d8886880070ca400c801f000e166c6938e431c56096402a80370cb2000c72240379a4e09642078049062e1d3c6b2806502261d446de401f8032103c19480071c82349c72182590ca6152418b8eeb103e359477c80650e121d442528dbd0a16018200cc3290032001c7208e391a4e390c12c843f0ca616a42a48eeb1e36207c77c83150491006600c85090b3612bc25980071c72349c71582f104b20364084861906b5006600c80070b3638e469382f104b2262c022833500ee016c17082c480330ca400c800700fa390200cc01900760be200cce391e7a349a000c00106ca00da000c007006e166c0008e3d1d2a383c18381fb1d2d00060008e11009a20fa000c007006e166c00f8e41000220fc0038018803f011c10380370b360c1c00f808906a601ac03d82ff00a2191c03680710f4e207c1f3843f1d06194c74240718496092419a826d026a16c4100406d9a7a194c69f406b806e02241a9801f008e081c024874f049209b41fe8200808f001c01b859b008e013403580191c8101ae2cd8307011201ec028806b0ca6384c69e83211d0501ae70a8d3f06423a12026c007006e166c74d8e3f0ca60c1c74e4047800e00dc0238e3f1c2202242fb8d3a808f001c2cd854900923c943a780471c82384c04480d31a79011e32185491002178440f8f2501020a1c12a81c50cda183201bc04d006e0f14023836100ed011e050806a806f0134035804d060e00dc7318e931d3a34ec22080471d3e196441f81f11c22009c67340478b423a04114807f1c2100de0268307006e011c7308e691cce34b42d08e5d05de194c7f68e64808f00dc0268307008e01b404785a100ce044c74c83a300e209642208095048212cc1a583e70a3601ec41381d902b23b143a782130161023e02683071cfe3a1412c84410696194c7f68e8280db03ac3d78825087608a412c857107ce0cd44e38e0e808f35042d08d35084601fc68f4037809a024416e804d060e00dc28484af096601b47338dc9008e3972036c08f0a2e01b469a4037806e023c19e899d1a7e262c7424091860e019c3408113012a142404880379cce00dc6e440918122267419e808f811e3762048c0911d2d02560de860681231b54321808f067a024412c835301fe34fc0098eeb0e3a32d47bd86e90c1207c2048c33d0daa3fec3a880ff0f4e110440f860e811f344c6ef8259088219641a5404d800e018471e8e3f0c8601346938055040a) (ReplayFast.packedGroup 2 0x38003001e000400283350006013c0038e3b0cb61b9472140058002000c003800b009e0044715800d0012094c1918013000a335c02a803480270004001804f001a0024003800b06461ebc7b180111c56094c71d843b0cde0f442518ffa8023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29069 : (runProg 6 (evenMask 217) (s29069,get4 s29069 0) p29069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h35 h50 h51 h53 h54 h74 h75 h85 h89 h99 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s29069 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z985 u81 81),Z5430,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1863,Z6341,Z1863,Z1863⟩,⟨(R (R Z2731 u85 85) u118 118),Z7523,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z277,Z4716,Z277,Z277⟩,⟨Z1181,Z5580,Z1181,Z1181⟩,⟨(R u48 Z2041 48),Z6606,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2990,(R (R Z7772 u35 35) u99 99),Z2990,Z2990⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5047,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5785,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u112 Z2279 112),Z6886,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3154 u121 121)⟩,⟨⟨(R Z670 u73 73),Z5274,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1582 32),Z6003,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2436 112),(R (R Z7144 u35 35) u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1016,Z5486,Z1016,Z1016⟩,⟨Z1905,Z6380,Z1905,Z1905⟩,⟨(R (R Z2813 u51 51) u53 53),Z7544,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z300,Z4773,Z300,Z300⟩,⟨(R u32 Z1218 32),Z5649,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2084,Z6672,Z2084,Z2084⟩,⟨Z3018,(R (R Z7794 u35 35) u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5104,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1432 32),Z5816,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2330,Z6953,Z2330,Z2330⟩,Z3234⟩,⟨⟨(R Z749 u11 11),Z5318,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1643 96),Z6072,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2483 112),Z7168,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3512⟩⟩,⟨⟨⟨Z175,Z3852,Z175,Z175⟩,⟨Z1041,Z5522,Z1041,Z1041⟩,⟨(R u54 Z1943 54),Z6436,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2840,(R (R Z7602 u35 35) u99 99),Z2840,Z2840⟩⟩,⟨⟨Z345,Z4812,Z345,Z345⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5720,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u74 Z2166 74),Z6742,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3054,Z7850,Z3054,Z3054⟩⟩,⟨⟨Z565,Z5179,Z565,Z565⟩,⟨(R u89 Z1498 89),Z5861,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2347,(R (R Z7008 u35 35) u99 99),Z2347,Z2347⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z883,Z5369,Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6130,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),Z7416,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3875,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1142 u85 85),Z5557,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2006,Z6568,Z2006,Z2006⟩,⟨Z2947,(R (R Z7735 u35 35) u99 99),Z2947,Z2947⟩⟩,⟨⟨Z377,Z4875,Z377,Z377⟩,⟨(R u89 Z1342 89),Z5749,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u75 Z2219 75),(R (R Z6848 u35 35) u99 99),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3115⟩,⟨⟨(R u9 Z630 9),Z5223,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1546 96),Z5956,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2389 112),Z7092,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3378⟩,⟨⟨(R Z932 u81 81),Z5405,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1759,Z6297,Z1759,Z1759⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7460 u35 35) u99 99),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z990,Z5459,Z990,Z990⟩,⟨(R Z1868 u99 99),Z6350,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u54 Z2754 54),Z7530,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z286,Z4737,Z286,Z286⟩,⟨Z1194,Z5584,Z1194,Z1194⟩,⟨(R u48 Z2048 48),Z6622,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2994 u121 121),(R (R Z7776 u35 35) u99 99),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u74 Z498 74),Z5061,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5791,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2295,Z6894,Z2295,Z2295⟩,(R u54 Z3163 54)⟩,⟨⟨Z695,Z5288,Z695,Z695⟩,⟨(R u96 Z1602 96),Z6024,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2467 48),Z7149,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3489⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3820,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1022,Z5499,Z1022,Z1022⟩,⟨Z1917,Z6398,Z1917,Z1917⟩,⟨Z2823,Z7556,Z2823,Z2823⟩⟩,⟨⟨Z320,Z4779,Z320,Z320⟩,⟨(R u96 Z1232 96),Z5668,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2104 u33 33),Z6700,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z3025 u51 51),Z7800,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R u75 Z546 75),Z5111,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u96 Z1446 96),Z5832,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2335,Z6964,Z2335,Z2335⟩,Z3251⟩,⟨⟨(R u75 Z767 75),Z5328,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1647 96),Z6086,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z7401,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3519⟩⟩,⟨⟨⟨Z180,Z3859,Z180,Z180⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5529,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1957,Z6448,Z1957,Z1957⟩,⟨Z2872,Z7610,Z2872,Z2872⟩⟩,⟨⟨Z349,Z4818,Z349,Z349⟩,⟨Z1307,Z5728,Z1307,Z1307⟩,⟨(R u74 Z2171 74),Z6786,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3077⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z5186,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u89 Z1505 89),Z5865,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2360 48),Z7024,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3320⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5373,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1723,Z6140,Z1723,Z1723⟩,⟨(R u113 Z2603 113),(R (R Z7444 u35 35) u99 99),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3881,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5562,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2018,(R (R Z6574 u35 35) u99 99),Z2018,Z2018⟩,⟨Z2956,(R (R Z7740 u35 35) u99 99),Z2956,Z2956⟩⟩,⟨⟨Z382,Z4903,Z382,Z382⟩,⟨(R u74 Z1350 74),Z5758,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2236 u99 99),(R (R Z6853 u35 35) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R Z3127 u53 53)⟩,⟨⟨Z646,Z5231,Z646,Z646⟩,⟨(R u96 Z1556 96),Z5972,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2405 48),(R (R Z7128 u35 35) u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3394⟩,⟨⟨Z941,Z5414,Z941,Z941⟩,⟨Z1763,(R (R Z6314 u35 35) u99 99),Z1763,Z1763⟩,⟨Z2670,Z7472,Z2670,Z2670⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3769,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z995,Z5471,Z995,Z995⟩,⟨Z1873,(R (R Z6365 u35 35) u99 99),Z1873,Z1873⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),(R (R Z7535 u35 35) u99 99),(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨Z292,Z4756,Z292,Z292⟩,⟨(R Z1198 u85 85),Z5603,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2064 112),Z6632,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2998,(R (R Z7781 u35 35) u99 99),Z2998,Z2998⟩⟩,⟨⟨(R u74 Z502 74),Z5071,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1418 32),Z5803,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2312,Z6933,Z2312,Z2312⟩,Z3181⟩,⟨⟨Z705,Z5305,Z705,Z705⟩,⟨(R u96 Z1606 96),Z6044,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2475 112),Z7155,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3496⟩⟩,⟨⟨⟨Z158,Z3825,Z158,Z158⟩,⟨Z1030,Z5503,Z1030,Z1030⟩,⟨Z1922,(R (R Z6414 u35 35) u99 99),Z1922,Z1922⟩,⟨Z2832,Z7593,Z2832,Z2832⟩⟩,⟨⟨Z328,Z4796,Z328,Z328⟩,⟨(R u96 Z1241 96),Z5692,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6713,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3044,Z7807,Z3044,Z3044⟩⟩,⟨⟨(R u75 Z556 75),Z5143,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1456 96),Z5837,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2339,Z6995,Z2339,Z2339⟩,Z3261⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5337,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1651 96),Z6096,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2511 113),Z7405,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3525⟩⟩,⟨⟨⟨Z187,Z3863,Z187,Z187⟩,⟨(R u54 (R u21 Z1099 21) 54),Z5538,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R Z1971 u118 118),Z6544,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2892 u118 118),Z7617,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z353,Z4840,Z353,Z353⟩,⟨(R Z1333 u10 10),Z5734,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2179,Z6792,Z2179,Z2179⟩,Z3103⟩,⟨⟨Z611,Z5192,Z611,Z611⟩,⟨(R u32 Z1520 32),Z5870,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2364 48),Z7069,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3331⟩,⟨⟨Z922,Z5380,Z922,Z922⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6156,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2616 113),Z7450,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3632⟩⟩,⟨⟨⟨Z262,Z4276,Z262,Z262⟩,⟨(R u21 Z1152 21),Z5568,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2025 u99 99),(R (R Z6580 u35 35) u99 99),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2965,Z7752,Z2965,Z2965⟩⟩,⟨⟨Z389,Z4926,Z389,Z389⟩,⟨Z1378,Z5765,Z1378,Z1378⟩,⟨(R u48 Z2255 48),Z6860,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3134⟩,⟨⟨Z654,Z5258,Z654,Z654⟩,⟨(R u96 Z1561 96),(R (R Z5993 u35 35) u99 99),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2411 48),Z7134,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3433⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5419,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1834,Z6320,Z1834,Z1834⟩,⟨Z2675,Z7477,Z2675,Z2675⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3793,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,Z5478,Z1005,Z1005⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6370,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2797,Z7539,Z2797,Z2797⟩⟩,⟨⟨Z296,Z4763,Z296,Z296⟩,⟨(R u32 Z1206 32),Z5628,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2071 112),Z6652,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3006,(R (R Z7786 u35 35) u99 99),Z3006,Z3006⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5091,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1425 32),Z5812,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2318,Z6943,Z2318,Z2318⟩,(R Z3210 u118 118)⟩,⟨⟨Z738,Z5309,Z738,Z738⟩,⟨(R u32 Z1629 32),Z6062,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2479 112),Z7160,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3503⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3831,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1037,Z5507,Z1037,Z1037⟩,⟨(R u54 Z1930 54),Z6422,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2836,(R (R Z7597 u35 35) u99 99),Z2836,Z2836⟩⟩,⟨⟨Z340,Z4804,Z340,Z340⟩,⟨(R u96 Z1247 96),Z5707,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2153,Z6727,Z2153,Z2153⟩,⟨(R Z3048 u121 121),Z7830,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5147,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u21 Z1481 21),Z5852,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2343,(R (R Z7003 u35 35) u99 99),Z2343,Z2343⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5360,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1655 96),Z6114,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2550 113),Z7410,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3589⟩⟩,⟨⟨⟨Z191,Z3869,Z191,Z191⟩,⟨(R u54 (R u21 Z1105 21) 54),Z5547,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R Z1975 u118 118),Z6556,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u49 Z2904 49),Z7631,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z359,Z4860,Z359,Z359⟩,⟨(R u89 Z1338 89),Z5745,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2189,Z6811,Z2189,Z2189⟩,Z3108⟩,⟨⟨Z622,Z5208,Z622,Z622⟩,⟨(R u32 Z1531 32),Z5922,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2378 112),Z7076,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3339⟩,⟨⟨Z927,Z5389,Z927,Z927⟩,⟨Z1755,Z6163,Z1755,Z1755⟩,⟨Z2646,(R (R Z7455 u35 35) u99 99),Z2646,Z2646⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4536,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u21 Z1163 21),Z5576,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2029 u99 99),(R (R Z6598 u35 35) u99 99),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R Z2971 u50 50),Z7767,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z401,Z4971,Z401,Z401⟩,⟨(R u89 Z1388 89),Z5779,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2269 112),Z6868,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3147⟩,⟨⟨(R Z665 u73 73),Z5265,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1576 32),Z5998,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2431 112),(R (R Z7139 u35 35) u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3439⟩,⟨⟨Z971,Z5425,Z971,Z971⟩,⟨Z1857,Z6324,Z1857,Z1857⟩,⟨Z2680,Z7487,Z2680,Z2680⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z986 u81 81),Z5453,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1865 u99 99),Z6343,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u54 Z2748 54),Z7527,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z281,Z4720,Z281,Z281⟩,⟨Z1184,Z5581,Z1184,Z1184⟩,⟨(R u48 Z2044 48),Z6608,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2991,(R (R Z7773 u35 35) u99 99),Z2991,Z2991⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),Z5053,(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25)⟩,⟨(R u89 Z1399 89),Z5786,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2280 112),Z6887,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R Z3156 u121 121)⟩,⟨⟨Z671,Z5277,Z671,Z671⟩,⟨(R u96 Z1599 96),Z6008,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2457 48),Z7145,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1017,Z5487,Z1017,Z1017⟩,⟨Z1906,Z6388,Z1906,Z1906⟩,⟨Z2818,Z7545,Z2818,Z2818⟩⟩,⟨⟨Z308,Z4774,Z308,Z308⟩,⟨(R u32 Z1219 32),Z5652,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2089,Z6690,Z2089,Z2089⟩,⟨(R Z3020 u51 51),(R (R Z7795 u35 35) u99 99),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u75 Z543 75),Z5106,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u96 Z1440 96),Z5819,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2331,Z6955,Z2331,Z2331⟩,Z3235⟩,⟨⟨(R u75 Z761 75),Z5322,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1644 96),Z6074,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2484 112),Z7170,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3514⟩⟩,⟨⟨⟨Z177,Z3854,Z177,Z177⟩,⟨(R u21 Z1044 21),Z5523,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1951,Z6440,Z1951,Z1951⟩,⟨(R u54 Z2841 54),(R (R Z7603 u35 35) u99 99),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z346,Z4814,Z346,Z346⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5721,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2167,Z6745,Z2167,Z2167⟩,⟨Z3061,Z7852,Z3061,Z3061⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5183,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u89 Z1499 89),Z5862,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2350 48),Z7016,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5370,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6134 u35 35) u99 99),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),Z7417,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3876,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5558,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2007,(R (R Z6570 u35 35) u99 99),Z2007,Z2007⟩,⟨Z2949,(R (R Z7737 u35 35) u99 99),Z2949,Z2949⟩⟩,⟨⟨Z378,Z4877,Z378,Z378⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5750,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u75 Z2228 75),(R (R Z6849 u35 35) u99 99),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3117⟩,⟨⟨(R u9 Z631 9),Z5225,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1547 96),Z5957,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2390 112),Z7094,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3384⟩,⟨⟨(R Z933 u81 81),Z5408,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1760,Z6300,Z1760,Z1760⟩,⟨(R (R Z2651 u50 50) u51 51),Z7468,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3764,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z991,Z5462,Z991,Z991⟩,⟨(R Z1869 u99 99),Z6352,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),(R (R Z7531 u35 35) u99 99),(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩⟩,⟨⟨Z287,Z4739,Z287,Z287⟩,⟨(R Z1195 u85 85),Z5585,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2050 48),Z6624,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2995 u121 121),(R (R Z7778 u35 35) u99 99),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u74 Z499 74),Z5062,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u75 Z1405 75),Z5792,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2300,Z6895,Z2300,Z2300⟩,Z3165⟩,⟨⟨(R Z697 u10 10),Z5291,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1603 96),Z6030,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2471 48),Z7150,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3821,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,Z5500,Z1025,Z1025⟩,⟨Z1918,Z6400,Z1918,Z1918⟩,⟨Z2829,(R (R Z7588 u35 35) u99 99),Z2829,Z2829⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4784,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1235 96),Z5669,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2110,Z6704,Z2110,Z2110⟩,⟨Z3031,Z7802,Z3031,Z3031⟩⟩,⟨⟨(R u75 Z547 75),Z5114,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1450 96),Z5833,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2336,Z6969,Z2336,Z2336⟩,Z3252⟩,⟨⟨(R u75 Z768 75),Z5330,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1648 96),Z6088,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2506 113),(R (R Z7402 u35 35) u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3521⟩⟩,⟨⟨⟨Z183,Z3860,Z183,Z183⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5533,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1959,(R (R Z6534 u35 35) u99 99),Z1959,Z1959⟩,⟨Z2873,Z7611,Z2873,Z2873⟩⟩,⟨⟨Z350,Z4820,Z350,Z350⟩,⟨Z1322,Z5730,Z1322,Z1322⟩,⟨(R u74 Z2172 74),Z6789,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3078⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5187,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨Z1508,Z5866,Z1508,Z1508⟩,⟨(R u48 Z2361 48),Z7031,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3322⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5374,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6142,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2605 113),Z7446,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3618⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3885,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R Z1147 u118 118),Z5563,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2019,(R (R Z6575 u35 35) u99 99),Z2019,Z2019⟩,⟨Z2958,Z7748,Z2958,Z2958⟩⟩,⟨⟨Z383,Z4910,Z383,Z383⟩,⟨(R u74 Z1353 74),Z5759,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2242,(R (R Z6854 u35 35) u99 99),Z2242,Z2242⟩,(R Z3130 u53 53)⟩,⟨⟨Z647,Z5248,Z647,Z647⟩,⟨(R u96 Z1557 96),Z5974,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2408 48),Z7130,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3397⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5415,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1818,(R (R Z6315 u35 35) u99 99),Z1818,Z1818⟩,⟨Z2671,Z7473,Z2671,Z2671⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3771,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,Z5473,Z997,Z997⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6366 u35 35) u99 99),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2787,(R (R Z7536 u35 35) u99 99),Z2787,Z2787⟩⟩,⟨⟨Z293,Z4757,Z293,Z293⟩,⟨Z1199,Z5608,Z1199,Z1199⟩,⟨(R u112 Z2065 112),Z6640,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2999,(R (R Z7783 u35 35) u99 99),Z2999,Z2999⟩⟩,⟨⟨(R u74 Z503 74),Z5072,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1419 32),Z5807,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2313,(R (R Z6937 u35 35) u99 99),Z2313,Z2313⟩,Z3191⟩,⟨⟨Z706,Z5306,Z706,Z706⟩,⟨(R u96 Z1607 96),Z6048,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2476 112),Z7156,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3498⟩⟩,⟨⟨⟨Z159,Z3826,Z159,Z159⟩,⟨Z1031,Z5504,Z1031,Z1031⟩,⟨Z1923,(R (R Z6416 u35 35) u99 99),Z1923,Z1923⟩,⟨Z2833,Z7594,Z2833,Z2833⟩⟩,⟨⟨Z331,Z4799,Z331,Z331⟩,⟨(R u96 Z1242 96),Z5702,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2136,Z6718,Z2136,Z2136⟩,⟨Z3045,Z7816,Z3045,Z3045⟩⟩,⟨⟨(R u75 Z557 75),Z5144,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1457 96),Z5847,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2340,Z6997,Z2340,Z2340⟩,Z3262⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5338,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1652 96),Z6100,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2513 113),Z7407,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3564⟩⟩,⟨⟨⟨Z188,Z3864,Z188,Z188⟩,⟨(R u21 Z1101 21),Z5540,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1972,Z6546,Z1972,Z1972⟩,⟨(R u49 Z2895 49),Z7621,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z354,Z4846,Z354,Z354⟩,⟨(R u89 Z1335 89),Z5739,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u74 Z2180 74),(R (R Z6797 u35 35) u99 99),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3104⟩,⟨⟨Z618,Z5193,Z618,Z618⟩,⟨(R u32 Z1521 32),Z5871,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2375 112),Z7072,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3333⟩,⟨⟨Z923,Z5381,Z923,Z923⟩,⟨Z1749,Z6160,Z1749,Z1749⟩,⟨(R Z2626 u99 99),Z7451,(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3633⟩⟩,⟨⟨⟨Z263,Z4392,Z263,Z263⟩,⟨(R u21 Z1159 21),Z5569,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R Z2026 u99 99),(R (R Z6588 u35 35) u99 99),(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨(R Z2967 u50 50),Z7755,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z391,Z4932,Z391,Z391⟩,⟨(R (R Z1381 u11 11) u25 25),Z5767,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u48 Z2259 48),Z6863,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3139⟩,⟨⟨Z658,Z5260,Z658,Z658⟩,⟨Z1572,(R (R Z5994 u35 35) u99 99),Z1572,Z1572⟩,⟨(R u112 Z2428 112),Z7135,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3434⟩,⟨⟨Z967,Z5420,Z967,Z967⟩,⟨(R Z1840 u35 35),Z6321,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨Z2676,Z7483,Z2676,Z2676⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3794,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1009,Z5479,Z1009,Z1009⟩,⟨Z1899,Z6372,Z1899,Z1899⟩,⟨Z2807,Z7540,Z2807,Z2807⟩⟩,⟨⟨Z297,Z4767,Z297,Z297⟩,⟨(R u32 Z1209 32),Z5634,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2073 112),Z6660,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3009,(R (R Z7791 u35 35) u99 99),Z3009,Z3009⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5093,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1426 32),Z5813,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2326,Z6946,Z2326,Z2326⟩,Z3211⟩,⟨⟨Z739,Z5311,Z739,Z739⟩,⟨(R u32 Z1631 32),Z6064,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2480 112),Z7161,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3505⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3842,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1038,Z5508,Z1038,Z1038⟩,⟨Z1931,Z6424,Z1931,Z1931⟩,⟨Z2837,(R (R Z7598 u35 35) u99 99),Z2837,Z2837⟩⟩,⟨⟨Z341,Z4805,Z341,Z341⟩,⟨Z1250,Z5712,Z1250,Z1250⟩,⟨(R Z2158 u10 10),Z6733,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z3049 u121 121),Z7831,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5164,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1482,Z5857,Z1482,Z1482⟩,⟨Z2344,(R (R Z7005 u35 35) u99 99),Z2344,Z2344⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5362,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1656 96),Z6116,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2551 113),Z7413,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3591⟩⟩,⟨⟨⟨Z192,Z3870,Z192,Z192⟩,⟨(R u54 Z1114 54),Z5548,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R Z1976 u118 118),Z6558,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u49 Z2907 49),Z7632,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z360,Z4865,Z360,Z360⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5746,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2192,Z6816,Z2192,Z2192⟩,Z3109⟩,⟨⟨(R u9 Z624 9),Z5210,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1532 32),Z5950,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2385 112),Z7079,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3341⟩,⟨⟨Z929,Z5393,Z929,Z929⟩,⟨Z1756,Z6164,Z1756,Z1756⟩,⟨Z2647,(R (R Z7457 u35 35) u99 99),Z2647,Z2647⟩,Z3656⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4612,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u21 Z1164 21),Z5577,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2030,(R (R Z6600 u35 35) u99 99),Z2030,Z2030⟩,⟨Z2984,Z7768,Z2984,Z2984⟩⟩,⟨⟨Z403,Z5001,Z403,Z403⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5780,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u112 Z2273 112),Z6881,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3151⟩,⟨⟨(R Z666 u73 73),Z5266,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1577 32),Z6000,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2432 112),(R (R Z7141 u35 35) u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3451⟩,⟨⟨Z972,Z5426,Z972,Z972⟩,⟨Z1858,Z6328,Z1858,Z1858⟩,⟨(R u113 Z2718 113),Z7488,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z988 u81 81),Z5455,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1866 u99 99),Z6344,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u54 Z2749 54),Z7528,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z282,Z4728,Z282,Z282⟩,⟨Z1192,Z5582,Z1192,Z1192⟩,⟨(R u48 Z2045 48),Z6616,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2992,(R (R Z7774 u35 35) u99 99),Z2992,Z2992⟩⟩,⟨⟨(R u74 Z496 74),Z5056,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5787,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R u112 Z2281 112),Z6888,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R Z3157 u121 121)⟩,⟨⟨Z679,Z5284,Z679,Z679⟩,⟨(R u96 Z1600 96),Z6016,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2462 48),Z7146,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3462⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3816,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1018,Z5490,Z1018,Z1018⟩,⟨Z1911,Z6392,Z1911,Z1911⟩,⟨Z2821,Z7551,Z2821,Z2821⟩⟩,⟨⟨Z309,Z4775,Z309,Z309⟩,⟨(R u32 Z1221 32),Z5658,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u9 Z2090 9),Z6692,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z3021 u51 51),(R (R Z7796 u35 35) u99 99),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R u75 Z544 75),Z5107,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1444 96),Z5825,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2332,Z6961,Z2332,Z2332⟩,Z3236⟩,⟨⟨(R u75 Z763 75),Z5323,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1645 96),Z6076,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2485 112),Z7171,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3515⟩⟩,⟨⟨⟨Z178,Z3855,Z178,Z178⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5524,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1954,Z6442,Z1954,Z1954⟩,⟨(R u54 Z2853 54),(R (R Z7604 u35 35) u99 99),(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z347,Z4816,Z347,Z347⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5723,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u74 Z2169 74),Z6747,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3067⟩,⟨⟨(R Z590 u11 11),Z5184,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1502,Z5863,Z1502,Z1502⟩,⟨(R u48 Z2351 48),Z7019,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5371,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6136 u35 35) u99 99),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2574 u118 118),Z7421,(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3878,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5560,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2013,(R (R Z6572 u35 35) u99 99),Z2013,Z2013⟩,⟨Z2952,(R (R Z7738 u35 35) u99 99),Z2952,Z2952⟩⟩,⟨⟨Z379,Z4900,Z379,Z379⟩,⟨(R u74 Z1347 74),Z5751,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u75 Z2231 75),(R (R Z6850 u35 35) u99 99),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3118⟩,⟨⟨Z634,Z5227,Z634,Z634⟩,⟨(R u96 Z1548 96),Z5958,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2403 48),(R (R Z7098 u35 35) u99 99),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3388⟩,⟨⟨(R Z934 u81 81),Z5409,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1761,Z6312,Z1761,Z1761⟩,⟨(R (R Z2652 u50 50) u51 51),Z7470,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3765,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z992,Z5463,Z992,Z992⟩,⟨Z1870,Z6362,Z1870,Z1870⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),(R (R Z7532 u35 35) u99 99),(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨Z288,Z4751,Z288,Z288⟩,⟨(R Z1196 u85 85),Z5586,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2058 112),Z6628,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2996 u121 121),(R (R Z7779 u35 35) u99 99),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u74 Z500 74),Z5065,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u75 Z1406 75),Z5794,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2305,Z6898,Z2305,Z2305⟩,(R u54 Z3166 54)⟩,⟨⟨(R u74 Z702 74),Z5303,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1604 96),Z6032,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2472 112),Z7152,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3493⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3822,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1027,Z5501,Z1027,Z1027⟩,⟨Z1919,Z6410,Z1919,Z1919⟩,⟨Z2830,Z7590,Z2830,Z2830⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4785,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1236 96),Z5671,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6708,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3032,Z7805,Z3032,Z3032⟩⟩,⟨⟨(R u75 Z548 75),Z5137,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1451 96),Z5834,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2337,(R (R Z6992 u35 35) u99 99),Z2337,Z2337⟩,Z3255⟩,⟨⟨Z774,Z5332,Z774,Z774⟩,⟨(R u96 Z1649 96),Z6092,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2507 113),Z7403,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3522⟩⟩,⟨⟨⟨Z185,Z3861,Z185,Z185⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5534,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1963,(R (R Z6536 u35 35) u99 99),Z1963,Z1963⟩,⟨Z2876,Z7612,Z2876,Z2876⟩⟩,⟨⟨Z351,Z4822,Z351,Z351⟩,⟨Z1325,Z5731,Z1325,Z1325⟩,⟨Z2176,Z6790,Z2176,Z2176⟩,Z3099⟩,⟨⟨(R u75 Z599 75),Z5188,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u89 Z1511 89),Z5867,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2362 48),Z7035,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3326⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5377,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6144,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2612 113),Z7447,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3619⟩⟩,⟨⟨⟨Z247,Z3886,Z247,Z247⟩,⟨Z1148,Z5564,Z1148,Z1148⟩,⟨Z2023,(R (R Z6576 u35 35) u99 99),Z2023,Z2023⟩,⟨Z2959,Z7750,Z2959,Z2959⟩⟩,⟨⟨Z385,Z4916,Z385,Z385⟩,⟨Z1360,Z5760,Z1360,Z1360⟩,⟨(R u48 Z2248 48),(R (R Z6855 u35 35) u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3131 u53 53)⟩,⟨⟨Z652,Z5255,Z652,Z652⟩,⟨(R u96 Z1558 96),Z5978,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2409 48),Z7131,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3401⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5416,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1831,(R (R Z6316 u35 35) u99 99),Z1831,Z1831⟩,⟨Z2672,Z7475,Z2672,Z2672⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z999,Z5476,Z999,Z999⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6367 u35 35) u99 99),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2795,(R (R Z7537 u35 35) u99 99),Z2795,Z2795⟩⟩,⟨⟨Z294,Z4760,Z294,Z294⟩,⟨(R Z1200 u85 85),Z5621,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2067 112),Z6644,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3000,(R (R Z7784 u35 35) u99 99),Z3000,Z3000⟩⟩,⟨⟨(R u74 Z504 74),Z5073,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1420 32),Z5809,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2314,Z6939,Z2314,Z2314⟩,(R Z3206 u118 118)⟩,⟨⟨(R u74 Z714 74),Z5307,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1608 96),Z6050,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2477 112),Z7157,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3500⟩⟩,⟨⟨⟨Z160,Z3829,Z160,Z160⟩,⟨Z1034,Z5505,Z1034,Z1034⟩,⟨Z1924,Z6418,Z1924,Z1924⟩,⟨Z2834,Z7595,Z2834,Z2834⟩⟩,⟨⟨Z333,Z4801,Z333,Z333⟩,⟨(R u96 Z1244 96),Z5704,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2144,(R (R Z6722 u35 35) u99 99),Z2144,Z2144⟩,⟨(R Z3046 u121 121),Z7820,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u75 Z558 75),Z5145,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨Z1466,Z5848,Z1466,Z1466⟩,⟨Z2341,(R (R Z7001 u35 35) u99 99),Z2341,Z2341⟩,Z3264⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5353,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1653 96),Z6110,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2516 113),Z7408,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3566⟩⟩,⟨⟨⟨Z189,Z3866,Z189,Z189⟩,⟨(R u54 (R u21 Z1102 21) 54),Z5541,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R Z1973 u118 118),Z6548,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u49 Z2898 49),Z7627,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z356,Z4848,Z356,Z356⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5743,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u74 Z2182 74),Z6799,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3105⟩,⟨⟨(R u9 Z619 9),Z5196,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1523 32),Z5872,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2376 112),(R (R Z7073 u35 35) u99 99),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3335⟩,⟨⟨Z924,Z5386,Z924,Z924⟩,⟨Z1750,Z6161,Z1750,Z1750⟩,⟨Z2628,(R (R Z7453 u35 35) u99 99),Z2628,Z2628⟩,Z3635⟩⟩,⟨⟨⟨Z267,Z4484,Z267,Z267⟩,⟨(R u21 Z1160 21),Z5570,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2027,(R (R Z6592 u35 35) u99 99),Z2027,Z2027⟩,⟨(R Z2968 u50 50),Z7763,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z395,Z4957,Z395,Z395⟩,⟨(R (R Z1383 u11 11) u25 25),Z5776,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u48 Z2260 48),Z6865,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3141⟩,⟨⟨Z660,Z5263,Z660,Z660⟩,⟨(R u32 Z1574 32),(R (R Z5995 u35 35) u99 99),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2429 112),Z7136,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3436⟩,⟨⟨Z968,Z5422,Z968,Z968⟩,⟨Z1844,Z6322,Z1844,Z1844⟩,⟨Z2677,Z7484,Z2677,Z2677⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3797,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1014,Z5480,Z1014,Z1014⟩,⟨Z1900,Z6374,Z1900,Z1900⟩,⟨(R (R Z2809 u51 51) u53 53),Z7542,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z298,Z4769,Z298,Z298⟩,⟨(R u32 Z1210 32),Z5643,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2074 112),Z6664,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3011,(R (R Z7792 u35 35) u99 99),Z3011,Z3011⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5101,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1430 32),Z5814,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2327,Z6949,Z2327,Z2327⟩,Z3222⟩,⟨⟨Z740,Z5312,Z740,Z740⟩,⟨(R u32 Z1636 32),(R (R Z6066 u35 35) u99 99),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2481 112),Z7162,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3506⟩⟩,⟨⟨⟨Z173,Z3845,Z173,Z173⟩,⟨Z1039,Z5513,Z1039,Z1039⟩,⟨(R u54 Z1932 54),Z6428,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2838,(R (R Z7599 u35 35) u99 99),Z2838,Z2838⟩⟩,⟨⟨Z342,Z4807,Z342,Z342⟩,⟨(R u89 Z1281 89),Z5713,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2162 u10 10),(R (R Z6739 u35 35) u99 99),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3051 u121 121),Z7832,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5167,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u21 Z1486 21),Z5859,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2345,(R (R Z7006 u35 35) u99 99),Z2345,Z2345⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5363,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1657 96),Z6118,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2552 113),(R (R Z7414 u35 35) u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3593⟩⟩,⟨⟨⟨Z193,Z3873,Z193,Z193⟩,⟨Z1133,Z5550,Z1133,Z1133⟩,⟨Z1977,Z6560,Z1977,Z1977⟩,⟨(R u49 Z2910 49),(R (R Z7733 u35 35) u99 99),(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z372,Z4868,Z372,Z372⟩,⟨(R u89 Z1340 89),Z5747,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2201,(R (R Z6839 u35 35) u99 99),Z2201,Z2201⟩,Z3111⟩,⟨⟨(R u9 Z625 9),Z5211,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1533 32),Z5951,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2386 112),(R (R Z7086 u35 35) u99 99),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3357⟩,⟨⟨(R Z930 u81 81),Z5394,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1757,Z6168,Z1757,Z1757⟩,⟨Z2648,(R (R Z7458 u35 35) u99 99),Z2648,Z2648⟩,Z3660⟩⟩,⟨⟨⟨Z275,Z4640,Z275,Z275⟩,⟨Z1167,Z5578,Z1167,Z1167⟩,⟨(R u48 Z2035 48),Z6602,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2985,(R (R Z7769 u35 35) u99 99),Z2985,Z2985⟩⟩,⟨⟨Z404,Z5007,Z404,Z404⟩,⟨(R u89 Z1390 89),Z5783,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2274 112),Z6882,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3152 u121 121)⟩,⟨⟨(R Z667 u73 73),Z5267,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1578 32),Z6001,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2433 112),(R (R Z7142 u35 35) u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3452⟩,⟨⟨Z980,Z5427,Z980,Z980⟩,⟨Z1859,Z6336,Z1859,Z1859⟩,⟨(R u113 Z2719 113),(R (R Z7492 u35 35) u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,Z5456,Z989,Z989⟩,⟨(R Z1867 u99 99),Z6348,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u54 Z2750 54),Z7529,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z283,Z4732,Z283,Z283⟩,⟨Z1193,Z5583,Z1193,Z1193⟩,⟨(R u48 Z2047 48),Z6620,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2993 u121 121),(R (R Z7775 u35 35) u99 99),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u74 Z497 74),Z5058,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u89 Z1401 89),Z5788,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2285 112),(R (R Z6892 u35 35) u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3158⟩,⟨⟨(R Z694 u10 10),Z5287,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1601 96),Z6020,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2465 48),Z7148,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1019,Z5492,Z1019,Z1019⟩,⟨Z1912,Z6396,Z1912,Z1912⟩,⟨Z2822,Z7553,Z2822,Z2822⟩⟩,⟨⟨Z310,Z4778,Z310,Z310⟩,⟨(R u96 Z1229 96),Z5659,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u9 Z2093 9),Z6696,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z3023 u51 51),Z7797,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u75 Z545 75),Z5109,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1445 96),Z5831,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2333,(R (R Z6962 u35 35) u99 99),Z2333,Z2333⟩,Z3248⟩,⟨⟨Z765,Z5324,Z765,Z765⟩,⟨(R u96 Z1646 96),Z6080,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2487 112),Z7172,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3517⟩⟩,⟨⟨⟨Z179,Z3858,Z179,Z179⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5526,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1955,Z6444,Z1955,Z1955⟩,⟨Z2865,Z7605,Z2865,Z2865⟩⟩,⟨⟨Z348,Z4817,Z348,Z348⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5727,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2170,(R (R Z6784 u35 35) u99 99),Z2170,Z2170⟩,Z3075⟩,⟨⟨(R Z591 u10 10),Z5185,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u89 Z1504 89),Z5864,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2352 48),Z7021,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3318⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5372,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1712,Z6138,Z1712,Z1712⟩,⟨(R u113 Z2602 113),Z7422,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3880,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5561,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2017,(R (R Z6573 u35 35) u99 99),Z2017,Z2017⟩,⟨Z2953,(R (R Z7739 u35 35) u99 99),Z2953,Z2953⟩⟩,⟨⟨Z380,Z4902,Z380,Z380⟩,⟨Z1348,Z5757,Z1348,Z1348⟩,⟨(R u75 Z2234 75),(R (R Z6852 u35 35) u99 99),(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3121⟩,⟨⟨(R u9 Z637 9),Z5230,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1549 96),Z5960,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2404 48),Z7100,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3393⟩,⟨⟨Z936,Z5413,Z936,Z936⟩,⟨Z1762,(R (R Z6313 u35 35) u99 99),Z1762,Z1762⟩,⟨Z2664,Z7471,Z2664,Z2664⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3767,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z993,Z5464,Z993,Z993⟩,⟨Z1871,Z6364,Z1871,Z1871⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),(R (R Z7533 u35 35) u99 99),(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨Z289,Z4754,Z289,Z289⟩,⟨(R Z1197 u85 85),Z5597,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2061 112),Z6630,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2997 u121 121),(R (R Z7780 u35 35) u99 99),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u74 Z501 74),Z5068,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1414 32),Z5801,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2311,Z6932,Z2311,Z2311⟩,(R u54 Z3167 54)⟩,⟨⟨(R u74 Z703 74),Z5304,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1605 96),Z6042,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2474 112),Z7154,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨Z1029,Z5502,Z1029,Z1029⟩,⟨Z1920,Z6412,Z1920,Z1920⟩,⟨Z2831,Z7591,Z2831,Z2831⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4787,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1238 96),Z5679,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6712,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3035,Z7806,Z3035,Z3035⟩⟩,⟨⟨(R u75 Z555 75),Z5140,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1452 96),Z5836,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2338,Z6994,Z2338,Z2338⟩,Z3260⟩,⟨⟨Z777,Z5336,Z777,Z777⟩,⟨(R u96 Z1650 96),Z6094,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2509 113),Z7404,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3524⟩⟩,⟨⟨⟨Z186,Z3862,Z186,Z186⟩,⟨Z1095,Z5537,Z1095,Z1095⟩,⟨Z1968,Z6540,Z1968,Z1968⟩,⟨(R Z2890 u118 118),Z7615,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z352,Z4839,Z352,Z352⟩,⟨(R (R Z1328 u10 10) u25 25),Z5733,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u74 Z2177 74),Z6791,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3101⟩,⟨⟨(R u74 Z605 74),Z5189,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1516 u85 85),Z5869,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2363 48),Z7068,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3328⟩,⟨⟨Z920,Z5378,Z920,Z920⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6148,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2614 113),Z7449,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3620⟩⟩,⟨⟨⟨Z261,Z4092,Z261,Z261⟩,⟨(R u21 Z1149 21),Z5565,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z2024 u99 99),(R (R Z6578 u35 35) u99 99),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2962,Z7751,Z2962,Z2962⟩⟩,⟨⟨Z386,Z4925,Z386,Z386⟩,⟨Z1369,Z5764,Z1369,Z1369⟩,⟨(R u48 Z2254 48),Z6856,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3133⟩,⟨⟨Z653,Z5257,Z653,Z653⟩,⟨(R u96 Z1559 96),Z5990,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2410 48),Z7133,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3432⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5417,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1833,Z6318,Z1833,Z1833⟩,⟨Z2674,Z7476,Z2674,Z2674⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3774,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1002,Z5477,Z1002,Z1002⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z6368 u35 35) u99 99),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2796,(R (R Z7538 u35 35) u99 99),Z2796,Z2796⟩⟩,⟨⟨Z295,Z4762,Z295,Z295⟩,⟨(R u32 Z1203 32),Z5624,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2070 112),Z6648,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3005,(R (R Z7785 u35 35) u99 99),Z3005,Z3005⟩⟩,⟨⟨(R u74 Z505 74),Z5088,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1424 32),Z5811,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2315,Z6940,Z2315,Z2315⟩,(R Z3208 u118 118)⟩,⟨⟨Z721,Z5308,Z721,Z721⟩,⟨(R u32 Z1628 32),Z6052,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2478 112),Z7159,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3501⟩⟩,⟨⟨⟨Z161,Z3830,Z161,Z161⟩,⟨Z1036,Z5506,Z1036,Z1036⟩,⟨(R u54 Z1927 54),Z6420,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2835,Z7596,Z2835,Z2835⟩⟩,⟨⟨Z335,Z4802,Z335,Z335⟩,⟨(R u96 Z1245 96),Z5706,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2150,Z6724,Z2150,Z2150⟩,⟨(R Z3047 u121 121),Z7822,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5146,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨Z1476,Z5849,Z1476,Z1476⟩,⟨Z2342,(R (R Z7002 u35 35) u99 99),Z2342,Z2342⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5359,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1654 96),Z6112,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7409,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3572⟩⟩,⟨⟨⟨Z190,Z3868,Z190,Z190⟩,⟨(R u54 (R u21 Z1104 21) 54),Z5543,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R Z1974 u118 118),Z6554,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u49 Z2901 49),Z7630,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z357,Z4854,Z357,Z357⟩,⟨(R u89 Z1337 89),Z5744,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2183,(R (R Z6809 u35 35) u99 99),Z2183,Z2183⟩,Z3106⟩,⟨⟨Z621,Z5205,Z621,Z621⟩,⟨(R u32 Z1530 32),Z5914,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2377 112),Z7075,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3337⟩,⟨⟨Z925,Z5388,Z925,Z925⟩,⟨Z1752,Z6162,Z1752,Z1752⟩,⟨Z2645,(R (R Z7454 u35 35) u99 99),Z2645,Z2645⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4512,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u21 Z1161 21),Z5574,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z2028 u99 99),(R (R Z6596 u35 35) u99 99),(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R Z2970 u50 50),Z7766,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z398,Z4967,Z398,Z398⟩,⟨(R Z1385 u11 11),Z5778,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2261 48),Z6866,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3146⟩,⟨⟨Z664,Z5264,Z664,Z664⟩,⟨(R u32 Z1575 32),(R (R Z5996 u35 35) u99 99),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2430 112),(R (R Z7138 u35 35) u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3437⟩,⟨⟨Z969,Z5423,Z969,Z969⟩,⟨Z1856,Z6323,Z1856,Z1856⟩,⟨Z2679,Z7486,Z2679,Z2679⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3810,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1015,Z5484,Z1015,Z1015⟩,⟨Z1901,Z6376,Z1901,Z1901⟩,⟨(R (R Z2810 u51 51) u53 53),Z7543,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z299,Z4770,Z299,Z299⟩,⟨(R u32 Z1215 32),Z5647,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2083,Z6668,Z2083,Z2083⟩,⟨Z3012,(R (R Z7793 u35 35) u99 99),Z3012,Z3012⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z5103,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1431 32),Z5815,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2328,(R (R Z6950 u35 35) u99 99),Z2328,Z2328⟩,Z3229⟩,⟨⟨(R Z747 u11 11),Z5313,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1642 32),(R (R Z6068 u35 35) u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2482 112),Z7167,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3510⟩⟩,⟨⟨⟨Z174,Z3847,Z174,Z174⟩,⟨Z1040,Z5516,Z1040,Z1040⟩,⟨(R u54 Z1934 54),Z6434,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2839,(R (R Z7601 u35 35) u99 99),Z2839,Z2839⟩⟩,⟨⟨Z344,Z4808,Z344,Z344⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5714,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2164,Z6741,Z2164,Z2164⟩,⟨Z3052,Z7841,Z3052,Z3052⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5178,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R Z1489 u25 25),Z5860,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2346,(R (R Z7007 u35 35) u99 99),Z2346,Z2346⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5368,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1658 96),Z6120,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2556 113),Z7415,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3874,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1138,Z5555,Z1138,Z1138⟩,⟨Z1993,Z6564,Z1993,Z1993⟩,⟨Z2946,(R (R Z7734 u35 35) u99 99),Z2946,Z2946⟩⟩,⟨⟨Z374,Z4870,Z374,Z374⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5748,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2218,Z6844,Z2218,Z2218⟩,Z3112⟩,⟨⟨Z628,Z5213,Z628,Z628⟩,⟨(R u32 Z1535 32),Z5954,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2387 112),Z7091,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3372⟩,⟨⟨(R Z931 u81 81),Z5403,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1758,Z6296,Z1758,Z1758⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7459 u35 35) u99 99),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3661⟩⟩,⟨⟨⟨Z276,Z4648,Z276,Z276⟩,⟨Z1180,Z5579,Z1180,Z1180⟩,⟨(R u48 Z2039 48),Z6604,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2988,(R (R Z7770 u35 35) u99 99),Z2988,Z2988⟩⟩,⟨⟨Z405,Z5028,Z405,Z405⟩,⟨(R u89 Z1397 89),Z5784,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2275 112),Z6883,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3153 u121 121)⟩,⟨⟨(R Z669 u73 73),Z5269,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1580 32),Z6002,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2434 112),(R (R Z7143 u35 35) u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3454⟩,⟨⟨(R Z983 u81 81),Z5429,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1860,Z6340,Z1860,Z1860⟩,⟨(R u113 Z2724 113),(R (R Z7522 u35 35) u99 99),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29069 ok29069)
