import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s14201 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 135249057988616) (lf 286731) (lf 286731)) (lf 17114325167) (lf 1684412239320891446) (lf 9298239956233342550032)) (node (node (lf 12147990681) (lf 135247849734166) (lf 12147990681) (lf 12147990681)) (lf 130305886871693) (lf 3285391) (lf 8855364982673246896156)) (node (node (lf 12282306727) (lf 137452242026566) (lf 12282306727) (lf 12282306727)) (lf 16711885001) (lf 3195205) (lf 7896107279136445759534)) (node (lf 12416622757) (lf 197920146980904) (lf 3506557) (lf 9372026966613175435342))) (node (node (node (lf 1812045835) (lf 9529638926) (lf 1812045835) (lf 1812045835)) (lf 9445588753034933305504) (lf 68727732002875) (lf 9371657641756916432920)) (node (node (lf 14563877001) (lf 16375513114) (lf 14563877001) (lf 14563877001)) (lf 131405532717199) (lf 3490065) (lf 9297978755151535980574)) (node (node (lf 792726454291169416) (lf 135255903092846) (lf 792726454291169416) (lf 792726454291169416)) (lf 8389369885) (lf 3195219) (lf 9372026952319524274228)) (node (lf 135252279746726) (lf 68726792233005) (lf 900812289282998307) (lf 9372081016405773746266))) (node (node (node (lf 918828892453732493) (lf 213014) (lf 918828892453732493) (lf 918828892453732493)) (lf 4899528713) (lf 114852675792889672658288700) (lf 7896107267041817853976)) (node (node (lf 86441664369572614550798350) (lf 9076707901557701165092) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 16174948553) (lf 3490079) (lf 7896107275837910876200)) (node (lf 1433647) (lf 14967070879) (lf 3162467) (lf 9150548933142830039098)) (node (lf 33539064487963) (lf 13503584177088541573198) (lf 1144046255204073507) (lf 409633))) (node (node (node (lf 1187857) (lf 1107976775717404694) (lf 1187857) (lf 1187857)) (lf 12175328519691929477130) (lf 9445881518900173848766) (lf 9298239960631389061144)) (node (node (lf 417827) (lf 9076897053841562697766) (lf 417827) (lf 417827)) (lf 47834326425623) (lf 3195187) (lf 9371909852132142661672)) (node (lf 7583703057) (lf 2105553) (lf 3277173) (lf 9298239987019668127816)) (node (lf 16980091061) (lf 68727597867093) (lf 9297915697060171284496) (lf 16778272890)))) (node (node (node (node (lf 40134926082057) (lf 9395421196) (lf 40134926082057) (lf 40134926082057)) (lf 1056825) (lf 1144050661371592886) (lf 6715317487938654404632)) (node (node (lf 116560313417880) (lf 1071946878649925658) (lf 116560313417880) (lf 116560313417880)) (lf 8707854109071898132620) (lf 3350935) (lf 9298239962830412316700)) (node (node (lf 3288670247) (lf 134153975529546) (lf 3288670247) (lf 3288670247)) (lf 67626072694811) (lf 3162439) (lf 7896161322331974303790)) (node (lf 1098981675520925860) (lf 8255283307) (lf 3408255) (lf 9371909876321398472788))) (node (node (node (lf 1155085) (lf 91268994875406) (lf 1155085) (lf 1155085)) (lf 21743960136) (lf 69827243499579) (lf 9371702677753190219800)) (node (node (lf 32437673615371) (lf 1107996566926999578) (lf 32437673615371) (lf 32437673615371)) (lf 7583965263) (lf 3326231) (lf 7896107270340352737310)) (node (node (lf 59926403915789) (lf 1098989367538040882) (lf 59926403915789) (lf 59926403915789)) (lf 14832738461) (lf 3342675) (lf 9371864823832450269238)) (node (lf 3825655833) (lf 138554573168844) (lf 1080959575597105187) (lf 1157502079175065608))) (node (node (node (lf 43433863553039) (lf 747687700647411734) (lf 43433863553039) (lf 43433863553039)) (lf 118761216090310) (lf 9445872510601273245884) (lf 7822347312344609701912)) (node (node (lf 999903581619609742) (lf 11140743206) (lf 999903581619609742) (lf 999903581619609742)) (lf 185823505580115) (lf 3260709) (lf 9371864816135868874792)) (node (lf 11142112670088899641358) (lf 778329) (lf 3309923) (lf 9371927876426256826426)) (node (lf 12752224443) (lf 16175194319) (lf 7379382255796850196496) (lf 13288874054))) (node (node (node (lf 82209907429036952849055752) (lf 13556596758) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 14631403723) (lf 1056881) (lf 7379454319987958022172)) (node (node (lf 1315079681447600162) (lf 671794) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 1108007568621101254) (lf 3391797) (lf 9372080988917983051816)) (node (lf 11879686289) (lf 2023663) (lf 3277175) (lf 9150566957436944203852)) (node (lf 4228341791) (lf 1675405039931916340) (lf 7822239221555506102288) (lf 1157560360003092588)))) (node (node (node (node (lf 110512261177481) (lf 9076545758776975998988) (lf 110512261177481) (lf 110512261177481)) (lf 1564849) (lf 136905775554777) (lf 6198817661073102192664)) (node (node (lf 47832447049751) (lf 1071947978161569818) (lf 47832447049751) (lf 47832447049751)) (lf 61029271330891) (lf 3514795) (lf 7895963155152276619294)) (node (node (lf 89462576903014139050622984) (lf 15972810834) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 138003676356811) (lf 3293511) (lf 9371909855430677545006)) (node (lf 65424633258023) (lf 8255266891) (lf 927820693310300176) (lf 9371927891819419615318))) (node (node (node (lf 42334217707533) (lf 9530130446) (lf 42334217707533) (lf 42334217707533)) (lf 179226167328839) (lf 140204578660539) (lf 7895990173451506008088)) (node (node (lf 1286173) (lf 11006263332) (lf 1286173) (lf 1286173)) (lf 7583965201) (lf 3522841) (lf 9298122870339612098590)) (node (lf 130304007577741) (lf 6376087583) (lf 3539291) (lf 9371909859828724056118)) (node (lf 8120639513) (lf 1957999) (lf 927851479636181027) (lf 17248141326))) (node (node (node (lf 9961593105863934074890) (lf 1071946878649925654) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 118761216090248) (lf 115457138711704186097745982) (lf 9371873814539030609944)) (node (node (lf 270361) (lf 135251071254566) (lf 270361) (lf 270361)) (lf 6241820755) (lf 3211559) (lf 9298086847040151207976)) (node (lf 1071953480082833550) (lf 1827033) (lf 3309929) (lf 7822347338732888768584)) (node (lf 8389107765) (lf 7584211053) (lf 9297843639466133225488) (lf 2105426))) (node (node (node (lf 7674638256168252850312) (lf 16375513110) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 5167996941) (lf 2105585) (lf 9297915703657241051164)) (node (node (lf 12080971941) (lf 16509747250) (lf 12080971941) (lf 12080971941)) (lf 5973401685) (lf 3506491) (lf 9298122878036193493036)) (node (lf 1378131176279400482) (lf 2023591) (lf 3187075) (lf 7896161339924160348238)) (node (lf 8523341855) (lf 136355885252788) (lf 7896107262643771342864) (lf 7305649318299359805448)))) (node (node (node (node (lf 109962438246537) (lf 9395912716) (lf 109962438246537) (lf 109962438246537)) (lf 1515697) (lf 69827377979499) (lf 7822131139562495524888)) (node (node (lf 1253401) (lf 13288128538) (lf 1253401) (lf 1253401)) (lf 114912858300559) (lf 3244303) (lf 9371729702649489375262)) (node (node (lf 101716168335497) (lf 130857722298476) (lf 101716168335497) (lf 101716168335497)) (lf 6241820749) (lf 3391821) (lf 9372062977818008420398)) (node (lf 93696104730989123407757334) (lf 59930564993069) (lf 1080949679992365084) (lf 9372081014206750490710))) (node (node (node (lf 112711552868493) (lf 137448483930126) (lf 112711552868493) (lf 112711552868493)) (lf 117661570236615) (lf 139654822838458) (lf 9297978751853001097240)) (node (node (lf 17044242358287) (lf 129753378816036) (lf 17044242358287) (lf 17044242358287)) (lf 14027448465) (lf 3473693) (lf 7896026211044618059816)) (node (lf 846773498580074636) (lf 8523603999) (lf 3440993) (lf 8043708259921224646714)) (node (lf 16711622837) (lf 62129856700463) (lf 1080977167783411747) (lf 2105370))) (node (node (node (lf 113260302041231) (lf 909818389160312854) (lf 113260302041231) (lf 113260302041231)) (lf 50033081278475) (lf 140204578889919) (lf 9371900836136794882072)) (node (node (lf 1319065) (lf 9002920926362240368678) (lf 1319065) (lf 1319065)) (lf 16443482325) (lf 3375401) (lf 9371900844932887904296)) (node (lf 3288719401) (lf 1810641) (lf 3285391) (lf 9298113886230101524552)) (node (lf 12685107381) (lf 1153054011731837136) (lf 7822131135164449013776) (lf 16509747233))) (node (node (node (lf 1745049) (lf 5503336470) (lf 1745049) (lf 1745049)) (lf 130306155323595) (lf 3219847) (lf 7896107269240841109532)) (node (node (lf 10846928735012546469922) (lf 129755660517446) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 5973385241) (lf 3440961) (lf 9150404811357684154414)) (node (lf 33538661834789) (lf 8121098281) (lf 3375485) (lf 9371909873022863589454)) (node (lf 17114325179) (lf 69827109511255) (lf 7822347307946563190800) (lf 108860778528776))))) (node (node (node (node (node (lf 17314365450) (lf 137448081276936) (lf 17314365450) (lf 17314365450)) (lf 17114325151) (lf 1684415537855774774) (lf 9372026932528314974224)) (node (node (lf 14295474329) (lf 747687700647411738) (lf 14295474329) (lf 14295474329)) (lf 130306155323533) (lf 3293443) (lf 8855392004271011168284)) (node (node (lf 100067236446375) (lf 13556662346) (lf 100067236446375) (lf 100067236446375)) (lf 16711884953) (lf 3260741) (lf 8855337970971087274030)) (node (lf 134702591025317) (lf 197919609782312) (lf 3539325) (lf 9372081009808703979598))) (node (node (node (lf 5033271307) (lf 78068681195534) (lf 5033271307) (lf 5033271307)) (lf 5704884297) (lf 68727731871803) (lf 6715371531134182948888)) (node (node (lf 972878685320454280) (lf 16509747226) (lf 972878685320454280) (lf 972878685320454280)) (lf 8781650092566125297862) (lf 3211543) (lf 9371765731446508404766)) (node (node (lf 828755251310133384) (lf 137454926381166) (lf 828755251310133384) (lf 828755251310133384)) (lf 14832853197) (lf 3227987) (lf 7896044233139708969014)) (node (lf 135252682399910) (lf 13429788193594314408012) (lf 1116985074618007587) (lf 9372063014101892137072))) (node (node (node (lf 1171471) (lf 111055640674326) (lf 1171471) (lf 1171471)) (lf 663625) (lf 114852675792889672121417788) (lf 8855337958876459368472)) (node (node (lf 86441664369572614550765582) (lf 11140481062) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 14027399313) (lf 3522847) (lf 8855337967672552390696)) (node (lf 61026184060943) (lf 17114587343) (lf 3195235) (lf 9298122885732774887482)) (node (lf 34638576115739) (lf 13503521126143666798638) (lf 5756068777307456864272) (lf 1318962))) (node (node (node (lf 9346855575561) (lf 1125991174495322134) (lf 9346855575561) (lf 9346855575561)) (lf 12175328519692063694858) (lf 2105473) (lf 9372026936926361485336)) (node (node (lf 1351717) (lf 9224471006431507546150) (lf 1351717) (lf 1351717)) (lf 65426781003799) (lf 3277107) (lf 9298239969427482083368)) (node (lf 11879702701) (lf 9445732885817342951584) (lf 3309941) (lf 9372026963314640552008)) (node (lf 12684992669) (lf 68727597867061) (lf 7379481334988652527632) (lf 17249026170)))) (node (node (node (node (lf 1188989886728896521) (lf 9395453964) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 1056817) (lf 2039929) (lf 7600761203478323494936)) (node (node (lf 30238650343447) (lf 1107975676205760538) (lf 30238650343447) (lf 30238650343447)) (lf 1062970472298815628) (lf 3416479) (lf 9372026939125384740892)) (node (node (lf 3825541159) (lf 135253487173706) (lf 3825541159) (lf 3825541159)) (lf 67626072629275) (lf 3211591) (lf 9371900848231422787630)) (node (lf 1499191) (lf 7315742795) (lf 3441023) (lf 9298239993616737894484))) (node (node (node (lf 42334217674763) (lf 9076545759876487626766) (lf 42334217674763) (lf 42334217674763)) (lf 21743960140) (lf 67627146502203) (lf 7895981166252251250712)) (node (node (lf 50029859659787) (lf 1108016358136594458) (lf 50029859659787) (lf 50029859659787)) (lf 5436465169) (lf 3375385) (lf 8855337962174994251806)) (node (node (lf 11068532865974057410572) (lf 1126034055449444402) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 16980353181) (lf 3375445) (lf 7896134305132256542774)) (node (lf 8120639541) (lf 138554573168812) (lf 1144009971319816227) (lf 1157533965012746248))) (node (node (node (lf 25840603750411) (lf 11006148630) (lf 25840603750411) (lf 25840603750411)) (lf 114362699792520) (lf 2089087) (lf 7896134288639582126104)) (node (node (lf 999903581619609742) (lf 129753513033766) (lf 999903581619609742) (lf 999903581619609742)) (lf 185823505596499) (lf 3309861) (lf 7822347321140702724136)) (node (lf 97318524477583) (lf 761945) (lf 3342691) (lf 9372026955618059157562)) (node (lf 137451705696443) (lf 16175194287) (lf 7600743184681767469072) (lf 17248600134))) (node (node (node (lf 79724190736521) (lf 671766) (lf 79724190736521) (lf 79724190736521)) (lf 14631420107) (lf 2105599) (lf 7600815248872875294748)) (node (node (lf 99517413531813) (lf 15838576690) (lf 99517413531813) (lf 99517413531813)) (lf 122060287959238) (lf 3424565) (lf 9371765739143089799212)) (node (lf 16174686381) (lf 1958087) (lf 3309943) (lf 9372026965513663807564)) (node (lf 4228309023) (lf 1675407238955171892) (lf 9371765723749927010320) (lf 1157560360137310318)))) (node (node (node (node (lf 110512261243017) (lf 9395650572) (lf 110512261243017) (lf 110512261243017)) (lf 2105535) (lf 1153058410315055288) (lf 6420178589958019465240)) (node (node (lf 1252047977422454807) (lf 1098969576328445978) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 61028197523471) (lf 3547567) (lf 6715398556030482104350)) (node (node (lf 97318121824421) (lf 16375513170) (lf 97318121824421) (lf 97318121824421)) (lf 122060556427466) (lf 3342663) (lf 9371927869829187059758)) (node (lf 65424633258007) (lf 1941613) (lf 1080943082922598416) (lf 9150666042126304673878))) (node (node (node (lf 42334217805837) (lf 130851414065166) (lf 42334217805837) (lf 42334217805837)) (lf 118211393167559) (lf 139654890217690) (lf 8855220865286147522584)) (node (node (lf 10478164998020239958042) (lf 108862657576996) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 14027448525) (lf 3375389) (lf 9372026940224896368670)) (node (lf 130304812884133) (lf 6376054863) (lf 3318163) (lf 9372026953419035902006)) (node (lf 12416639157) (lf 62129856929871) (lf 1080973869248479267) (lf 91270269943830))) (node (node (node (lf 9961593105864873598986) (lf 1098968476816801814) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 1663051) (lf 115457138711701987074490430) (lf 7896161310237346398232)) (node (node (lf 270353) (lf 137450094542886) (lf 270353) (lf 270353)) (lf 7852433491) (lf 3260711) (lf 9371873823335123632168)) (node (lf 1071961176731410574) (lf 1827025) (lf 3178861) (lf 8855365006862502707272)) (node (lf 4094009373) (lf 7584210993) (lf 6198808649475800924176) (lf 17248911468))) (node (node (node (lf 7674638256168252833928) (lf 16509747222) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 5436448781) (lf 3162371) (lf 9371729701549977747484)) (node (node (lf 12081004709) (lf 16778215474) (lf 12081004709) (lf 12081004709)) (lf 5973401625) (lf 3350935) (lf 9372026947921477763116)) (node (lf 1378133375302656034) (lf 1630375) (lf 3219847) (lf 8855392031758801862734)) (node (lf 12819325111) (lf 138554908508340) (lf 8855337954478412857360) (lf 7305658325498614562824)))) (node (node (node (node (lf 109962438312073) (lf 130851279847436) (lf 109962438312073) (lf 109962438312073)) (lf 2105529) (lf 69827377979483) (lf 7895918115857467949080)) (node (node (lf 10330573028833030774806) (lf 13556596762) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 122609439695047) (lf 3408145) (lf 7379517371482252951582)) (node (node (lf 97318121808009) (lf 135255768875116) (lf 97318121808009) (lf 97318121808009)) (lf 8389369941) (lf 3539277) (lf 9372080992216517935150)) (node (lf 104465954168998) (lf 68727060930637) (lf 900806791724818462) (lf 9150666044325327929434))) (node (node (node (lf 112711552966797) (lf 9224480000436622770190) (lf 112711552966797) (lf 112711552966797)) (lf 1646665) (lf 2072701) (lf 9371765728147973521432)) (node (node (lf 52228882915351) (lf 130852890460196) (lf 52228882915351) (lf 52228882915351)) (lf 14027432137) (lf 3490077) (lf 9297978760649094119464)) (node (lf 1062952877965025444) (lf 14967070935) (lf 3473761) (lf 9298086856935755857978)) (node (lf 16711622825) (lf 69826438324271) (lf 1144027563506122787) (lf 141303619682330))) (node (node (node (lf 113261375783055) (lf 91264968343574) (lf 113261375783055) (lf 113261375783055)) (lf 58829174300683) (lf 140204578824415) (lf 8855401009271242670104)) (node (node (lf 1319057) (lf 9076707902657212792870) (lf 1319057) (lf 1319057)) (lf 1761367) (lf 3424553) (lf 8855401018067335692328)) (node (lf 3288702993) (lf 2105565) (lf 3457393) (lf 8855401035659521736776)) (node (lf 12685107373) (lf 1153054011731837104) (lf 7379454313390888255504) (lf 16509837430))) (node (node (node (lf 1482909) (lf 134148203626518) (lf 1482909) (lf 1482909)) (lf 114912724082829) (lf 3227907) (lf 8855337961075482624028)) (node (node (lf 1324083581899038754) (lf 130855172161606) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 8120901657) (lf 3522881) (lf 9371783754641110941742)) (node (lf 64324987412517) (lf 7583899689) (lf 3391869) (lf 9298140911126400680014)) (node (lf 12819292319) (lf 69827109511223) (lf 8855391997673941401616) (lf 9127477256))))) (node (node (node (node (node (lf 1122313) (lf 78074720927756) (lf 1122313) (lf 1122313)) (lf 1056831) (lf 17114800375) (lf 5829873772398985314328)) (node (node (lf 14295670937) (lf 11006148634) (lf 14295670937) (lf 14295670937)) (lf 130306960629901) (lf 3318163) (lf 8855401011470265925660)) (node (node (lf 1384489) (lf 129755928952906) (lf 1384489) (lf 1384489)) (lf 1794139) (lf 3293509) (lf 7896134300734210031662)) (node (lf 16443220149) (lf 197920146653224) (lf 3359103) (lf 8855401042256591503444))) (node (node (node (lf 1812062219) (lf 9529671694) (lf 1812062219) (lf 1812062219)) (lf 178126521466952) (lf 69827243630683) (lf 7895963151853741735960)) (node (node (lf 32437673631771) (lf 16778215450) (lf 32437673631771) (lf 32437673631771)) (lf 8781650092566125265038) (lf 3277079) (lf 7600959365160463040542)) (node (node (lf 828759099802173576) (lf 135256305746036) (lf 828759099802173576) (lf 828759099802173576)) (lf 14832853149) (lf 3277139) (lf 7896107283534492270646)) (node (lf 1515577) (lf 13429788193594314407980) (lf 900815587817930787) (lf 9372081028500401651824))) (node (node (node (lf 25840603766799) (lf 130849265893398) (lf 25840603766799) (lf 25840603766799)) (lf 598025) (lf 114852675792886373586534460) (lf 9298059816646293913624)) (node (node (lf 122056529404046) (lf 108862791794726) (lf 122056529404046) (lf 122056529404046)) (lf 16174948497) (lf 3178789) (lf 9298059825442386935848)) (node (lf 61026049777679) (lf 14966972575) (lf 3228003) (lf 9371909862027747311674)) (node (lf 67623924949019) (lf 13503584176538449985582) (lf 5829855753602429288464) (lf 1056818))) (node (node (node (lf 82209907429036952849072140) (lf 409622) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 120410416455883) (lf 1056895) (lf 9372080980121890029592)) (node (node (lf 1315075283132653602) (lf 13288128562) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 65427317907479) (lf 3309875) (lf 9372026945722454507560)) (node (lf 16174686383) (lf 876579) (lf 3211639) (lf 9372062992111659581512)) (node (lf 16980091037) (lf 66528305913909) (lf 7822203192758487072784) (lf 1157560357452955718)))) (node (node (node (node (lf 1188989886728962057) (lf 90169349013516) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 96718788214909369626001440) (lf 8121147509) (lf 7822122132363240767512)) (node (node (lf 47830836387863) (lf 1125990074983677978) (lf 47830836387863) (lf 47830836387863)) (lf 1695823) (lf 3449251) (lf 6715371534432717832222)) (node (node (lf 2751782921) (lf 137452510462026) (lf 2751782921) (lf 2751782921)) (lf 104576584825608357357895706) (lf 3227975) (lf 8855401021365870575662)) (node (lf 65424767508531) (lf 8255299691) (lf 3539327) (lf 9372026969911710318676))) (node (node (node (lf 24740957921293) (lf 9529868302) (lf 24740957921293) (lf 24740957921293)) (lf 179225630408775) (lf 13946297033705294348346) (lf 7600842268271616311320)) (node (node (lf 50031738740763) (lf 8781397866791225835556) (lf 50031738740763) (lf 50031738740763)) (lf 7583965261) (lf 3408153) (lf 9371864810638310735902)) (node (node (lf 97318390243469) (lf 9076897073632771997770) (lf 97318390243469) (lf 97318390243469)) (lf 1826911) (lf 3490133) (lf 9371873831031705026614)) (node (lf 3825541145) (lf 138554371571884) (lf 900819985864507427) (lf 1157554856002420748))) (node (node (node (lf 43432789794827) (lf 909817289648668694) (lf 43432789794827) (lf 43432789794827)) (lf 118760746303624) (lf 69827243729007) (lf 8855364980474223640600)) (node (node (lf 270367) (lf 130853024677926) (lf 270367) (lf 270367)) (lf 1744981) (lf 3326245) (lf 7896134297435675148328)) (node (lf 105015105872015) (lf 729169) (lf 3178857) (lf 9372080998813587701818)) (node (lf 137451705696443) (lf 17114718415) (lf 7822104113566684741648) (lf 17248632906))) (node (node (node (lf 7674566190327676371080) (lf 15838576662) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1679437) (lf 2105597) (lf 7822176177757792567324)) (node (node (lf 98967590600869) (lf 15972810802) (lf 98967590600869) (lf 98967590600869)) (lf 135254830153943) (lf 3359031) (lf 9371864818334892130348)) (node (lf 16174686377) (lf 1958055) (lf 3408249) (lf 9372062994310682837068)) (node (lf 4228243487) (lf 138555110105300) (lf 7600959357463881646096) (lf 1157562559697469558)))) (node (node (node (node (lf 92369178460297) (lf 108861046964236) (lf 92369178460297) (lf 92369178460297)) (lf 1548465) (lf 1153058410180837560) (lf 7379409281792660979736)) (node (node (lf 1252047979033067543) (lf 1107976775717404698) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 100949364644900102929465358) (lf 3383707) (lf 7379481342685233922078)) (node (node (lf 101716168335525) (lf 16509747282) (lf 101716168335525) (lf 101716168335525)) (lf 137453853442267) (lf 3244363) (lf 9298239972726016966702)) (node (lf 65424633159703) (lf 68726792478797) (lf 900803493189935128) (lf 9298239994716249522262))) (node (node (node (lf 95118293082253) (lf 134149948997646) (lf 95118293082253) (lf 95118293082253)) (lf 13893181639) (lf 139654890217658) (lf 7379517368183718068248)) (node (node (lf 10478164998020239958028) (lf 111061680865316) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 14027448521) (lf 3391773) (lf 7822203205952626606120)) (node (lf 130303739076749) (lf 6376054815) (lf 3375457) (lf 9372062982216054931510)) (node (lf 12416639145) (lf 69826572574799) (lf 1117002666804314147) (lf 2105366))) (node (node (node (lf 96217938927759) (lf 1125990074983677974) (lf 96217938927759) (lf 96217938927759)) (lf 58829174317131) (lf 140204578889967) (lf 8855392002071987912728)) (node (node (lf 1319071) (lf 8707773021182350671910) (lf 1319071) (lf 1319071)) (lf 12544308438262711230546) (lf 3309863) (lf 7896161319033439420456)) (node (lf 8781505959783715618958) (lf 2105567) (lf 3244397) (lf 7896161336625625464904)) (node (lf 8389107757) (lf 111225898279995991998988336) (lf 7379400270195359711248) (lf 17248927854))) (node (node (node (lf 1286297) (lf 16778215446) (lf 1286297) (lf 1286297)) (lf 7315496973) (lf 3187075) (lf 7600959364060951412764)) (node (node (lf 1368103) (lf 111063962566726) (lf 1368103) (lf 1368103)) (lf 5973385289) (lf 3375425) (lf 9372080991117006307372)) (node (lf 1378133375436873762) (lf 135255903748262) (lf 3244411) (lf 8855401038958056620110)) (node (lf 12819325103) (lf 1135043461982617780) (lf 9298059812248247402512) (lf 9076545756577952743432)))) (node (node (node (node (lf 900812294652559497) (lf 135249326424076) (lf 900812294652559497) (lf 900812294652559497)) (lf 2105521) (lf 69827377979451) (lf 8855148807692109463576)) (node (node (lf 84628054252200188107210760) (lf 671770) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 113813078204559) (lf 3440913) (lf 7600878300367170224158)) (node (node (lf 101716168319113) (lf 137454792163436) (lf 101716168319113) (lf 101716168319113)) (lf 6241820701) (lf 3359055) (lf 9371765743541136310324)) (node (lf 1107989974287311014) (lf 68727060930605) (lf 1080950779503992862) (lf 9372026973210245202010))) (node (node (node (lf 112160656195725) (lf 90162369609750) (lf 112160656195725) (lf 112160656195725)) (lf 598087) (lf 68727732084845) (lf 7600959361861928157208)) (node (node (lf 34636696870927) (lf 135250937036836) (lf 34636696870927) (lf 34636696870927)) (lf 16174948557) (lf 3359007) (lf 9371765736944066543656)) (node (lf 1062952877965025420) (lf 14967070927) (lf 3514795) (lf 9371873833230728282170)) (node (lf 16711622809) (lf 61030076637231) (lf 1144034160575987747) (lf 11141390374))) (node (node (node (lf 927837191354318991) (lf 1071947978161569814) (lf 927837191354318991) (lf 927837191354318991)) (lf 58829979607051) (lf 140204578824383) (lf 9298122867041077215256)) (node (node (lf 303139) (lf 1107976775717765158) (lf 303139) (lf 303139)) (lf 52232641470487) (lf 3522861) (lf 9150548923247225389096)) (node (lf 7583703085) (lf 1777873) (lf 3506545) (lf 9150548940839411433544)) (node (lf 16980091067) (lf 1153054011731607728) (lf 7600815242275805528080) (lf 17248993398))) (node (node (node (lf 1745053) (lf 1107996566926999574) (lf 1745053) (lf 1745053)) (lf 130306960629963) (lf 3252619) (lf 9298059818845317169180)) (node (node (lf 1324087979945549858) (lf 134153707094086) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 16711885015) (lf 3547567) (lf 7600959373956556062766)) (node (lf 11363716799950966136882) (lf 8120770601) (lf 3416479) (lf 9371927887421373104206)) (node (lf 17114325175) (lf 66528440148023) (lf 9371900831738748370960) (lf 130851011411976))))) (node (node (node (node (node (lf 22541666230281) (lf 747674506507763724) (lf 22541666230281) (lf 22541666230281)) (lf 466993) (lf 16577650871) (lf 6420169582758764707864)) (node (node (lf 14295670941) (lf 90163309215770) (lf 14295670941) (lf 14295670941)) (lf 990906280989769868) (lf 3326211) (lf 9298122869240100470812)) (node (node (lf 2751782949) (lf 130855440597066) (lf 2751782949) (lf 2751782949)) (lf 50033349713947) (lf 3342661) (lf 9371873826633658515502)) (node (lf 16443154597) (lf 7449976939) (lf 3383707) (lf 9298122900026426048596))) (node (node (node (lf 5033385995) (lf 90169483231246) (lf 5033385995) (lf 5033385995)) (lf 21743894600) (lf 69827243630651) (lf 9297915701458217795608)) (node (node (lf 50029859676187) (lf 1071967769371164698) (lf 50029859676187) (lf 50029859676187)) (lf 5436465225) (lf 3293463) (lf 7822320294045380313118)) (node (node (lf 1417261) (lf 137455463252086) (lf 1417261) (lf 1417261)) (lf 16980353229) (lf 3293523) (lf 9371846809433940754486)) (node (lf 3825655849) (lf 13429734148749316948012) (lf 927837185984806947) (lf 141303619682337))) (node (node (node (lf 43432789811215) (lf 134148203429910) (lf 43432789811215) (lf 43432789811215)) (lf 119310502125705) (lf 139105067245805) (lf 9371864807339775852568)) (node (node (lf 122058542678175) (lf 111061815083046) (lf 122058542678175) (lf 122058542678175)) (lf 185823237144659) (lf 3195173) (lf 9371846801737359360040)) (node (lf 61027123585039) (lf 17114587295) (lf 3260771) (lf 9298140900131284402234)) (node (lf 11585104751533025091610) (lf 17114734831) (lf 6420151563962208682000) (lf 2105394))) (node (node (node (lf 82209907429036952849072136) (lf 13288128534) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 13826097355) (lf 1056893) (lf 6715326497336932417564)) (node (node (lf 1315079681179164706) (lf 13556596786) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 65426780905495) (lf 3326259) (lf 9372062974519473537064)) (node (lf 11879686313) (lf 23757406242) (lf 3252619) (lf 9371900864724097204300)) (node (lf 1564735) (lf 1675407239156768820) (lf 7895990169053459496976) (lf 1157559260491448428)))) (node (node (node (node (lf 110511187435657) (lf 91268860657676) (lf 110511187435657) (lf 110511187435657)) (lf 1564857) (lf 113643749955258445950812216) (lf 9371648634557661675544)) (node (node (lf 47832447000599) (lf 11140382746) (lf 47832447000599) (lf 47832447000599)) (lf 61028197556295) (lf 3482023) (lf 7822176178857304195102)) (node (node (lf 2751766537) (lf 15838576722) (lf 2751766537) (lf 2751766537)) (lf 138003542139083) (lf 3260743) (lf 9150548926545760272430)) (node (lf 30239992635415) (lf 7449960523) (lf 900799095143424016) (lf 9298140915524447191126))) (node (node (node (lf 42333143965709) (lf 108861181181966) (lf 42333143965709) (lf 42333143965709)) (lf 179226167279687) (lf 13946306040904549089338) (lf 7822203197156533583896)) (node (node (lf 50031738707979) (lf 9002758795676143108132) (lf 50031738707979) (lf 50031738707979)) (lf 5436416017) (lf 3424537) (lf 7896161313535881281566)) (node (node (lf 130304007577765) (lf 1099009158747635794) (lf 130304007577765) (lf 130304007577765)) (lf 6376087631) (lf 3359067) (lf 7896161326730020814902)) (node (lf 8120639529) (lf 1135039063399170220) (lf 1116992771199516707) (lf 1157559254048997388))) (node (node (node (lf 43433863667727) (lf 90165456699414) (lf 43433863667727) (lf 43433863667727)) (lf 972891882211819656) (lf 115457138711704186634616894) (lf 9298086838244058185752)) (node (node (lf 270365) (lf 134151559610406) (lf 270365) (lf 270365)) (lf 5973385299) (lf 3162407) (lf 8855364989270316662824)) (node (lf 1071961176731410598) (lf 106390194915959185433296928) (lf 3211625) (lf 9371864833728054919240)) (node (lf 4094074925) (lf 1144046262788145326) (lf 7895891089861657165840) (lf 1318994))) (node (node (node (lf 7674638256168252850316) (lf 15972810774) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315497035) (lf 2105593) (lf 7895963154052764991516)) (node (node (lf 11544101029) (lf 16375513138) (lf 11544101029) (lf 11544101029)) (lf 1777753) (lf 3424567) (lf 7896161321232462676012)) (node (lf 16174686353) (lf 2023623) (lf 3449251) (lf 9372081008709192351820)) (node (lf 8523341871) (lf 138555110105268) (lf 7822320286348798918672) (lf 747672307484508168)))) (node (node (node (node (lf 109961364504713) (lf 111060070252556) (lf 109961364504713) (lf 109961364504713)) (lf 2105533) (lf 2056315) (lf 7600770210677578252312)) (node (node (lf 1252047979033116695) (lf 409626) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 114912858300615) (lf 3178761) (lf 7895990176750040891422)) (node (node (lf 92919941079177) (lf 16778215506) (lf 92919941079177) (lf 92919941079177)) (lf 1126021967399051466) (lf 3293515) (lf 9372026949020989390894)) (node (lf 93694038668630720082395158) (lf 68726792478765) (lf 1116976278524944408) (lf 9372026971011221946454))) (node (node (node (lf 112710479126669) (lf 135249460641806) (lf 112710479126669) (lf 112710479126669)) (lf 14430101703) (lf 138555311210682) (lf 7600878297068635340824)) (node (node (lf 990895282853224588) (lf 11006525476) (lf 990895282853224588) (lf 990895282853224588)) (lf 16174948559) (lf 3440925) (lf 7895990182247599030312)) (node (lf 130304812884109) (lf 6375989279) (lf 3408225) (lf 9372080996614564446262)) (node (lf 12416622745) (lf 69826572574767) (lf 1144024264971190307) (lf 141303619682326))) (node (node (node (lf 95668115996815) (lf 11140382742) (lf 95668115996815) (lf 95668115996815)) (lf 58829040082955) (lf 140204578889951) (lf 9298113859841822457880)) (node (node (lf 1319069) (lf 8781559997477323096102) (lf 1319069) (lf 1319069)) (lf 16443449557) (lf 3326247) (lf 9298113868637915480104)) (node (lf 1071961176664227982) (lf 1810649) (lf 3244399) (lf 8855392028460266979400)) (node (lf 8389107741) (lf 132507192107185) (lf 7379409277394614468624) (lf 17248977012))) (node (node (node (lf 1482905) (lf 111055640870934) (lf 1482905) (lf 1482905)) (lf 100344827939109294114947084) (lf 3195139) (lf 7822320292945868685340)) (node (node (lf 30239724216359) (lf 13288226886) (lf 30239724216359) (lf 30239724216359)) (lf 8120901717) (lf 3408193) (lf 7896026214343152943150)) (node (lf 1482805) (lf 8121098313) (lf 3277179) (lf 9150548944137946316878)) (node (lf 12819325087) (lf 2023543) (lf 9371864802941729341456) (lf 9127215112)))) (node (node (node (node (lf 1006739467) (lf 137448349712396) (lf 1006739467) (lf 1006739467)) (lf 2105505) (lf 68727732002907) (lf 9297870665461944008728)) (node (node (lf 10330573028833030774792) (lf 15972810778) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 122609439694991) (lf 3457297) (lf 7896026205547059920926)) (node (node (lf 828759099802173604) (lf 134156391448686) (lf 828759099802173604) (lf 828759099802173604)) (lf 8389369933) (lf 3162451) (lf 9371864822732938641460)) (node (lf 135252682408119) (lf 62129722466349) (lf 1116979577059827742) (lf 9298276025712291807322))) (node (node (node (lf 112161730035853) (lf 91262015455254) (lf 112161730035853) (lf 112161730035853)) (lf 4899528713) (lf 114852675792889672658419804) (lf 7822320290746845429784)) (node (node (lf 34636696838159) (lf 909817289648783396) (lf 34636696838159) (lf 34636696838159)) (lf 14027432081) (lf 3440927) (lf 7600959370658021179432)) (node (lf 8707709976289488437388) (lf 17114587355) (lf 3539297) (lf 8043744288718243676218)) (node (lf 1531963) (lf 69826438094895) (lf 1117024657037197347) (lf 17248337958))) (node (node (node (lf 113261375897743) (lf 1098969576328445974) (lf 113261375897743) (lf 113261375897743)) (lf 12175256455500821782538) (lf 9445881521099733975230) (lf 9371909843336049639448)) (node (node (lf 319523) (lf 9076870032243798425638) (lf 319523) (lf 319523)) (lf 65426781003847) (lf 3440943) (lf 9298122875837170237480)) (node (lf 7583703081) (lf 2105561) (lf 3178869) (lf 9298122893429356281928)) (node (lf 12685058221) (lf 2007157) (lf 7895963147455695224848) (lf 16778215457))) (node (node (node (lf 1745077) (lf 130849266352150) (lf 1745077) (lf 1745077)) (lf 121509793849485) (lf 3260675) (lf 9371864809538799108124)) (node (node (lf 1324087980348203042) (lf 135253218738246) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 16711885013) (lf 3178821) (lf 7822320302841473335342)) (node (lf 11363716799950966136868) (lf 197920146980936) (lf 3473789) (lf 9298239990318203011150)) (node (lf 12819226783) (lf 69826975031351) (lf 9298122862643030704144) (lf 134149546344456))))))
set_option maxRecDepth 524288 in
private def p14201 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ed4238846b06aa087c10d8213018e1acc045819b002514b6248852c89ef11b423584710f4a11bc3d183e107c61e34042872089db161c27640758052087c236846b08e21e9423787a308c60d6c1aa821300f201dc03a80c70f1a1c841fa868b0d660c6c1f081d10f4e12f43dd84bb014e12443ce8581062a105c22044bd83ae02d21cdc3e3132d0b96238846b05ca0ddc1cd42e588e211ac17287628937126c29a449f895e15bc29c448f891e127a24dc58709790bae1af835505d511fe201839d89c208ce2b98564806308cc018431f88fe000a0b8c0df02e108ce03f831e8197091411940bd88e211b423580bd01961e921cdc37d0dc90b961bc86c681970e7c37a40bd88e211ac05e40bf88e211bc23587a30dca0df43b140bd87360e84379408788de11b403e807b07e9010610e804108d62644236876f08e21dac10b813f010d02c602080bd132202c205ec99108d611b43b784710ed6021e376839d0fa5020e49e8366808311bc235876d08e21dac02083790d910106020846b08de1db4236876f01060f8c1f0871f0ece03ac043803e8107010401480e308de11ac3b6846d0ede020c2fb80bd0cfe00fc19081d701d61c7c0d580cf130902f6020899108d611b43b784710ed600d41724083932211ac236876f08e21dac04180eb0dda0e740c387e6810711c4235876b0562058406980410052038c237876d08da1dbc231871f03a206ac05f864702fe13a4275848b091a126c27b84b700ca0834041879b0cfd020e021846f08da11ac10f808301920fd435680bd0f7502fe237846b0eda0bec0d5846d0ede0744238876b0562058406980410052038c2318355043e084c0bf84e90916126c25684f700ca026c1068043017e032c35640419322087410b813d008211ac238876b132211b43b782e58dda0e743a487e6808311ac237876d08e21dac1bb874f06f21b2428c85f7132211b43b783e307c21c7c3b380eb0dda0104172451986c2087c10e801100e512862a08366863f11bc23683ee85cb021c33f4291896a15f4256413b891e156a058c21d042e04ea020c0b1024e0e7401680410f5908ce11e87aa802711c4237846b0e661cd400983770e4d004e1b0835f00260014128403188de11b41f6401386c20d7c128846b08e21ccc237873506f21af438e846d0e6e118c4cc899b0026004431d85eb01a20bec15889a10e520c7c1cd8031005201a424d849d093e1284245848d091e124428c84af0a76157413b809d069e0f54148872d04661cc420482e50fd100c623584710e6611b439b839b0e3a087410b87ad006204f437549a188d611c4399846f0e6a0de435e80110bd6004c31d899b13321c741b0835b051611ac2388733056211bc39a82fb01a200a4034849d091a12bc04f499f845e08a44cec9410a11266e0d781b10d7a004c31d499982be058435e80110bd5265e0e88444932715f42bd49838996141629985048e3b11ac237873508e21ccc236836106be0de41bb86bd0e4e265c235846f0e6a11b4238873306f21af410d83ab130611ac237873508da1cdc4c9871c8963124c258499787560924237846d043a086c1f78373132b03ac08f499387c61f5a3cdc321016913fe1b384ff0ae215022dec38f089a16f41b3476988e211bc3b4839b0f352646238846d0751263e1658525800614942ac847e892f15c424b497589ae25d411740c984260d54064498d869e113c2c2853493170dbc12746138092011c30946fd82c604f2352c617008a18b21e1c3d107851a563528049008e1a52352c6a5008a1bf227ac4f5041926260cf8371033514fe249853e8077035c194803b016d13d627a85858b0e1612251c5730945261e180841281b3059c0ef80eb0271028e06c80a306be08824c2c0b502fe12dc2b784ea930703ac0ef818893030604079497f8f8e1f0c11047bd8f7a1efc110497d822a03c2051c0d9014525ee2b384988f430dac1b7892088a711942294783826a03ca28ec5870a39121629383eb090a158a2a9c5710aa51d260c380f28e8f150c1b344a58ab21292210c47108da11ac3c183b70efd107e1ad835506291066236846b08321084213842b0f411066236846b08321d2420f874c8833109420c87468a2314cc288497987fa0df41174263847a08b212fc47108da098c12f838b04da0ea43e9479388e211bc3c949778006120e24284828913122426b49758912144a23cc4790a1608c24b9c1bf08691e4e1bd837d0f2525c616f896f846225b616589698a1615cc29045478ace145223ac22b08e713fc23a84730005133624484cc89030d9c2a384810a4a25a24b5c22b1282147a4b4c2d305912566236846b12b1254e06f895292cf064416f895692cb255416449638a66149a4afc95f06cd25861b382c912bf151c4aec5590a49256e1b384d10ae6150a4acc2170426072421a4957859605d44aac5270a6613924a9c14501fd254606f819112970d9c4a58174928b0ea4136894482e305c4270847909a203f24a7c54706cd13162b884c4929b0e2c4a2494b8a8e138e2ac84e288f7159c23d494980d6016a38cc3ff0e3124fe2a2893e928f14cc28b494584c2250e23e8514928315c427f493f81be0d9a49ec543127715cc285447d88fa24e62a28366926f15cc268493581be1efa499c0df01fd24c6070817084670d841af82330491) (ReplayFast.packedGroup 6 0x1b3203ac13f00e903fe00987dc80eb01d4042c19b0fb901d6235846d042e10d4109821b033a0d7c1aa82e900e901f603e80fe80eb11bc235835b06aa01d418a87450e821c8c04283fb0fd9085e10b821303910046021847108de087c1b0821d0e0a1c343878697008e179c12f837700e2004438042e58f7e05143ea419b8fa20b7c3e540ff88de0b9423780ff0f26066a0bac0e102e90b9607f875d06f21b020c4c387129d0216236846b031202143a2841b0e850a8e2b38556831311b423581890e7d0a46217828b88fa15d2144c0e112950946279838702fd074e001848309a9072e1b380030906152205ac47108d602d4382402f92b200ba07fc471051100be07f81d30f620944017813f88de11ac1758041081100be3e587d50fc611c4237846d08d60d841af821d042e1f74226802f07a21f4c1d483ab0502092409c823d039603ac3b283ef027d0a2636d87930eb5072e237846b005e0b940e5837b0ec9097e238846f04bd09ce13283a884bf1c3c35b83790e1909461ad8355053a0c54135424d8462092e001850b0ae611da0e9c0ff0f620a8420f826a83a3257c16541cd92b603f20e5c46f08d60b9437341ab889a0f12009c46f08d6004a05ac779076e1dd2009c0b500260fec1fc86f6802711ac23780b500260ff4388419b86ee1b720c4c78f083a1e420bfc54b06cd053e1ff842e810b10a4211808481ff0d6c1aa821d042e084c0e6831703361f8c3e687b908320c2c01380ff0faa06241b9836f029e05fc3ee41898faa1f34236846b06c20d543e582a3051e06243be841d0ef503fe238846d043a086c10b821306da0da41b587bd126a1f743e580ff128a1f4a07fc46f08da0d9c2a185490ae614cc28584d10a2e03fc07d826112f209b43b4879e82ff11340bf419b86b60d5418b8217042607340a087e30f9a1ee420c830b004e066c3ea817d04be14542b38545039606ac39c41cb8faa1f34235836106aa0a8c1b785bd0fb906ae0be846b084210743be419b804e11c4235836d079e24d4146894304bd0626236846b0e721cf420d873a82ff11ac042871308461bea0bec3bf077200ba09fc40d0fad032e05c8053000611ec24c40bf819e06b404f40bd82d201ba05dc33f08c102d637c87190e1d02ce125835d049902c60eb8442814f0d3c24d80c2814b033c0e9802d0169028e1a7849f01350216236846b042e084c0e4874d086a01d203fc97501f901f61b0835f049101e629e84ba80eb1ee43f181c50f8d00ce24984c28063061c09c402f88d611c410f807506b6085c01780b70d1500be03a846d08d611c43d2846f0f460d8410f821d0436085c109807900e6028c3018663006602c401787a9000e1b9401887af07c61c8406c83af017a1eb2019c36100ea00cc1ad828680f311b423584710f4a075c190846f0f46001403e878d00fe021433182fb00f1021603f803308da11ac23887a503ae0c84067807508de1e8c231836106b6087410b84f7010a1c8405984b70976123424884eb0b0202fc22280e3072604fc065407f806611c4235835b06aa087c109807e80fb00cc235847106b60d5410f821300fa01fe06386b3014e0c4c3ce407d88d611bc23887a308da1e941f0803303ae0c84067807508c60d841ad80b3097612442c08445050e02c401882750f5d01e606781b1013e0a4405940418436084c4c4403384a611c423580330f3a11ac238821306aa087c06386b30662029c23687a503ae0c840678217016612cc24a852f061a105c2118540806711ac23880410066198c27b80310f7500ce235847104260d54019821f018e1acc1af808d01161e5c009840705d90106235847104260d54019821f018e1acc052874b017611b43d281d7064211bc3d1846306be085c0e5841700821e3403f80790e42198c1f181ab05f6023422087970af60bb424583f70ada103a020c46d08d611c43d281d70642033c03a846f0f46118c1b0821f043a0f8417b84410af616042458491095a14dc25d834f097a09cc02082650f020aac15386030ec601cc28c800f000a1b9433181af013d00ce238846b08da1e9423787a303ae01f4245857b0642118c0198393088a0f843c6839b00fe1c82019c07506c20d6c145846b08e211b43d2807d091602c425a8321019e01d410e8217097a00cc09e86f281970a2405e80b0817f0f8c0d5817e810f075c19080cf016901f62358471019e11bc3d184ad00fa198c17d81b1013501f6235847100fa1c84237846d09ee02141f687b680fb11b423584710f4a11bc3d183e300621eda03ac46d08d611c43d2846f0f4600a403a866301a20bec0d8807d0aba01f4236846b08e21e9423787a3017e1c841f180870f6d01f6236846b08e21e9423787a3017e1c841f1855b0d6601d433181b105f600a4231821b0426022c009819f07ee103c2b6848b096a032c03e868a8197034419084bc80fb11ac23784710f4601d433181b105f6118c23687a5017e1c841f1855b0d66022c009821b0426067c1fb840f0ada122c2bd84e903a2085c0be808700fa1eec3c6831b0882105c0e28540817f032c05f819b06c20d7c1b982488197086c018819b042e062408b846b08e2066c1b0835f04a21d8c1b980ca895f15bc257455d8d160c8425e8291013513e627c820c8ab70d5410f8213018d15060e5874a833711ac23880750cc6)) (q (ReplayFast.packedGroup 6 0x14c07088650172225a10ec06301c220b447288ed052621940708241045a142416d851511da10c410e88eb07a210bc082810301de0dc40c5812d11e20f9c10f80070b25087628482db0a2a10c4070813501de04141c2874911de10341b888f0827f038447688eb043a14e2031c0e1105a23944768293102614f409f87f700c6164415a82a506a2093a09fc51508620384472882d102614f408b8015013223b4149823b045a1434151850905ca03c42598527036e04fc0818371031623c443283e785ce13ca09fc17701c213f421881410dfa00440fa820106e223c409f88f3086a111c21d83e711dd14f6218851501c214f43fb8117003114f6031823f0b1d14ee0db80f089b3065c27684d88a730f442dc40458b5201142ce443181c2037c46143b9847a089a1dac3b9076a16a41df85b8876b0edc1da85a683c70cfc21881e2877316ec2e083b90b5506060c0811c89bb0b2426e83e8823b04740784537847e2392297c0e101be0db4461421581c2145406f88c30a4e0db4297821511d514d613383ab04f208d228bc2c10469085628a8133042a145c27a4527822e149a299c28f11cd14be07087f70726037c461836d11da08541b9821f016609141e885b28a4f03bc0ef80f08a33145409983ab0a2f145409981e101e5145606e80e11161046608c81028a1708f411444f3846213cc04a44fd81c21f0a27dc2e112dd13de11e8383045a14442a844f5875a0eac15e8234843b0b0410e44f3862e144a245c0df031e122a0b1c2fd041901c60b78072807b00fc01e816900e10046008816286c700441b1422180220882278c0b903261a7a277c305051a09aa275c26d09d30a34133414f81c2053a273c01f12ed13764b1856289b708a44c180e688270e0c20983a689af0ce40f8898c86ef07c41bb44c3898608aa268c74705d210ba263c667011a182200bc06b002d12e624784b88987037427f41cd81be0732260c0df05ce065403f44bd929e12ee2718930891b168c24644b785c607421fcc19307f112d608b801a8967045c07744ad92ca03f2235c10508d512a60708938894f037424c449f928208a224ec26d044d126e14e848281b7051406d449989fe08a224ac99302e5124e0c782888923131c49b80fa891b1d1c17483848917074c07d4487893a12bc04f44838502099a12fc23d044e09464ce822c840f034c12f8251091e12bc0338207013d11161e88445074d11f622583c088f7102c200447792c60b2a239c19101f5104e093841288e3064c0ba416383be058c110446f85a60faa236c19112610f9e20683e688d705dc07844638322118607d8441820a110222fc0f107e2041420580fb080201042694441888203c2211c2e30845114616f822e843713d41bb420f82d603ba0eec4e3063d068e21c843303ba086a0d0c1a3041e0682227c1930511112608680fa888b154c250444388e6089a220c177126110fe21d83a4885f0f441c1441b8326106a211c195012d10860ca8932883f128c04b43e387c615aa1aac35509e1020e041822e883b0c14165441b82f624c220cc23d045d105603580188827041407743e9881a0fa2207c3e305211026117840792d20b1a1ffc4e51261060e0c1897c87fb05dc1f843fb847e08ba1fcc747046610021f1c963058d0f864af83d887bb24ec11743db92d60b1a1ecc30705950f561af813b04bd0f3e20182cb08960c1421c431586460c521e2c0df12cd0ebe30986a4817f0be405f40b188ce02c21cdc465089d0dde232845081cb037407240e781ba039a034c0d300d101960698064813f034404f409b81a2026a04ec0d101390d9e233844486c3119c21f435f88d20f521adc4fd09b90d5629e84c0800713cc001434f89e6139a18bc4f309510c2e29984a685f715bc27742f78b0e14ba176c5590ac10bae2b3855485d315cc2a742e58ae2157a16dc5710a990a462a4836684bf14ec1a742518a720d3a0b9c537069d055629a834e8007121c00140c1819a0302033c0d300cd03f6070817281f7037c07e40f981be03e206dc0df01f5030e06680c281af0e340aa40bb88d602ea06ac46f130d02f606d80bc80e7036c039406d81b601b2038c0db00e101be06d806e816f035c05b40c781aa031a11ac47107b9087e23883da843b11c41ec421b88da112210bc46f0829084e2358460841b11bc20940c581aa03120f1c46b08bd00ee0f1803a835715bc26d419b841a0d3c29f84fa82fb041c0e6414f86ce252c2a485450a66159c2938575029e0b2a0abc3910712241202bc06b00ad05561c3891c82a305441088156819700940654153804e09bc4a6413f871a06aa080c0df00fd03fe070895681d30a4c4b840c9871a113414840b584a2135a042c2e7046101f6206840080eb08c4200850f008315642b4402f81ba03a2009c5590aed00460178043043a084c009836b06e60dbc0aa801105b60b9402080fe802300bc021801306de0d7c1aa807d05da00bc1b9836b05ca010c109821d02aa01d4008407d843e032203ac02f00860dcc109821d06d60554172846f0e1e11c4386823506ee1c02009c07506e2021410e807506da084c017804302a60d7c1aa837105d20d8415280b500fa04043ea817d0526004c3f2407d86aa01d41af837105d201f205ac37106da11c4237846b0eea1de43bb80b50fd60fec1bc872b0202) (q (ReplayFast.packedGroup 6 0x9c44e424b849608ba1fcc2d310f50a2e010800284c7038418481c507120a2c13141b1836204521f5c22f06ee14241828941093a09a21f3c4b10b050f56169850a87a700844bb405980b209aa065c14501950e1616d838487930e1c0e543b989fe0ee21e1c49101cd005e0508016876b00940e543a784da13a411643a5847a144c28383a1845a13ac1dc439988160e121cbc28d08f90ade14682b686f3041c1bc406b883e138200ac06b00290e56184838912c10de60c780fa864b0c94113409f849a13bc0f040938126025c0d4809e86ef0b844b6822e81670b4c0bd80b286cf0e1c45d436585a621c21afc2911272128428282eb098a089c1d3837b01c903fe29080ff094602a6054809685870b8416141eb860e009c0f54355870e243a02cc06b03fe0d0402c4345870e23ea118c2e104610ade17082b680c30b84030800a858b0a444b08505058907fe035894900b207fc06341b1851a06c4221434384520c964ce822f85c208ba142c28506c50a5e10e8363052e099a149c29b0439098e21e842c81670a4c13180b285db255416342e58a2608ba13dc1f30441087613d821c826f039c25d84c8826304dc098822084c30c1c13042c583f608aa15cc2b902fd0b0e15c852907b10ae60138002856f0c144b7425184a208a20d7c23d035d0ad62518094854b0e2c13784c2816708ac2838503099a0bb4059802e852703744a7817f09860bb426683eb074200ba13fc0bd02fd098e1cc8395005e11bc17684c8849f08f424c421f820e08f426d421d84fe0d8a10ac17b041f071418484ac83f70c14136826883d7149416441e981c212f2036c38700d9078e07083f8827f034c09f41e181c2263a0eec0cd09ad071e1c384d0831303740c4414381ba25da091c2b1028504860918219024102c619080b0836f07e40f141b184da099a0d7c2d30357114416f8406834b0914114419f85ce08ba0cbc16d00e9062e09a80ee82df03dc04e819909da12aa0b2c36f0491019e243806682c30c841b3414b86d208d20a4c17b090a0b1a0a3c2a104d5050e0b0835e827f058415883d4827b1134201412d850209a2034c4b900d1046619c8376822b02f4289822c8227034406682e10125020e11e808282230c9405b407382d201ca076c025000502f606f800281670e5c1f5407b888e10da03ac3c9056e08d2038c387094101b649c82a30785018e0f481c706aa0302030c4790a41016e17180fe80af0b840c780fe80ab07740ba405386120b2a021c29304c500fe18482c8807b04cc0978220800310c41b98000803301ec01f400d853a099a000c4310a2a003408b800106da083c28b8235058a0062000c0e10a2a10c400681170002239401e8043029a040c1b68371031607f40f988ed11e20ed4432828d05ce021403a850f081a01044778403089a23cc028c4470869010e01e8515001a10c4259812f022e03c429380e1000a000406e80df06ca014c4bf811906da06940c181b7037223b41b888ef002a12d4478840d00aa08ec2df848d0b5e165c2cf83d3022207ac04584d8807b1454218800d022e0004021803d042208640a5810306e2067a01ec5150862003408b8001007a05340778103027a07ec02b40438a2a10c4293800c807b1454218800d022e0004070897f096604f4035853b0029003607087f70086003429788ed00022394030803d016616c414788e70906099c13c823500e2059402d403d81c21fdc021800d0a5e23b42188001007a018407087f70086003429788ed00022394218851509fa05340a5805100c6088409980ed016607842d885350a65018e2188001029a01440a5806101c21fdc021800d0a5e23b4472806311ce0a3c05985b080c7120c13380b304f216cc2d0807306f2163c2da8007037a1652030c0b300c1014610a8050807b0ed402f8203068e00f2030c0e10a5e23b447583d10fee010c00680010b66087c0b2816f00b50036070800d11d60a3429788ed11ca08b428482db0862038428a842f07a204141bf837111e210344778045830e03c2006c52f0862145400682b7046a044c107404381c214da006c0e10fee2394120828d01c2239411685090a32125c02280e10a5e23b43fb8001008610c406f80b30b6616d41e983790b42003402881b103ce05342d283b7029216dc26f81fd04060bec2d6859b0116065a022c0e111ca0a34116850905b6145429788ed0862000427e840b01660e141bf810501de03c409781b9044205342d28103076e01142db40538a2a038402880ef01e204bc0d9897e80a310c428a80e1022604544bf4045868607f401ec37104250006218836d000100d624188ea80170b84163400181c220b447284310a2a23b41498045000208f400580bd096601b2005c2c3057216c2000c23d0a2a10c403080e1105a23b41498001045a1424286849705b6154c4bd80510286051c01a8135096603bc3fb8105001500d607088eb0a2a23b43e287c101ba037c1b283d1085e104c1bf810504da06bc0778127025a00d41d2821f0b3216cc0eb82c309f200f40d580050221011607084310a2a014c3fb811701de038441688e511da0a4c21880530fee14540318117003208ec116850d05460d9409a812d11d6087c09f83d10786164c15a8141054a0d14022405381c2239410e82410282038441688ed05260004116850d12f6) (ReplayFast.packedGroup 6 0x21cc4048021044d051622383f2817302e40a2869285270b8c070844f0522258c16580af12ed088e1b7829304460dcc463818f12160b8c11c82cd05a60e5448442238526088c1c7836b06e623341b587a105c6091c1ec889e8527088c1b5827110d10a1617f820c84e30e3c437426f860e12da130c4e30882122a11cc2e3048e0b1a111c239088a088a123c18f08bd08e61b988c704460dcc1b7801b111e232c468819305c60f644b1852309ca151c498826102ee09c43c1880e844f0644070897709aa1394209422381c221a415c8840842b234c1c688cc83c70e3440141c7922e0e34488414392060e4448b40cb9192032c488410d82ae247202ac0e100a903b60bb839907e102d6169821481670fa4073406d90ae064c4684063831e064c46e401b803623a4031806d01660dac1b9801b06de23b4461810d11e102ce00d80630166239a036c01b10c9018e44b801b80da006c031837306d603744648911016a0de2031c86b003701b406e80ed00c6006c0c982e30166043c094814302a60dac0c441a388f2108a0c4c833053a0de413584d5060a11da0a9c36b120d050e0368063003603b4087836b06e62332094c025017212e418f410f85c6064c06e838703120a44144895d059602bc0a140b380da03740a9401b80c601b406e80b302a6006c4348227070e0b144388387027a01b200dc06d01ba018c0a980b306e60dac076885d10b20e1c0648129058a217c0e38863020a043c3d988070fde0a4c12380a10035018e076806d01ba0dac1b980b300c6068c256804a83470b8c0c9889111260e1c0bcc1a308f9018e06e883f108e21141c3813d054a0b14421404b85c6064406e895102fe0a444a781e903960c5c2448963008205e421184210596100c198804b0852018a0d1c1e903c60b341fe40ed80da0dbc11c806d06de088c06e836b06e602cc0768153121601b406e87a1070e04f416240ed80da037446f886111c20e1c094817f052220440768947105609bc46d81a3053a071c02c810f0fe908e6059892484470dbc451413d81ba041c0e3406d80da22c4036813d06de0dcc1b58239117a088c142836705470b8c0c980e1129e0a24252895d084602b4165428585c6064c07088ad070e11f420681e903c60b341fe88ae84470384428838707a212a4038894f0a8e0bac15182db09c62574137884d1092254423681bf038a05dc42a822305920c1413583970871088e16682d310a60fc41f9840b08760dfc11183a283470b1423e88da80db01b409e836f06e608e41c983cf070e230c06f893f129e151c4ae804104de0a1447882e3032a014c1658403060a112c23e819505c60b341698395125224ac0d18269064e10ca142c239079e0e1c09e837300da230c49f854704de037c43b83f912c20c14135828d053a0a1441143f9879e0e1c11c837300da230c49f82eb059a0fe43a48187024e0fcc1e8843e879f01b41b588ec80db01b4070813d06e608e42358387129e138c4ae8041091a0d7c171819308fa11c40f1805303d20b3416981bf081605dc1e783f111c5123611c846b070e04f407089390a8e09bc3a38937129e138c0368497032211b44a9886902ee1234410449786e6215a235c06d06e60dac11c822705c6064c46683c187820b1c22fc5210a5224dc1a7841381f611ac23643c183260b8c16682d3123e0e560c3845e844f0dac437406d81c20dbc1b987a1070e01b41af88d080db08e41c3813d1272151c13782a305d60dbc1b9886110fa0f44113839512c20c141358269051a0a74136806d07820e8c0a2844b087610cc41d422784720b4c11343b5870e104a113c36f04720e1c09e89390a8e09bc43e83b5070e12841b78871044e208209ec36f06e60dac11c8001092e222441e88871106222c1c382e3032625444a781bf12ba01041e7813d1119125e25d849683370b44167819a8977038444b449784720dac1b9836f095a1d1c49b8841092e0b8c23e82cd05a6225c1af819303c6224c0f483fd88160ff224bc895092e225a25cc4a5012d032618480c8896b253c020813c87c70b4c1f144ad870e227a251c2e305da11c2209c3d10825114e22980c30066163224ec1bb041909be1378260847308e41c3849986d6244211cc8b706e608e2222c0e106bf256c24b423991d203840bf84891192125c435422b886607e4109422787a2154c4a0829d001a09b4113822b088a0e8c11d82cd024e10ec11c898106bd125e0c781e908d603ea248c1b902c51236079800d024e09b422243c988760fa2086c001070e05fc0768489032a108407d83c902820434010882d0fee204c14e894887d305dc1f940c9838a0322065c28d053a032c418435f82c60fb213ac56307d104a613a812906bd0e0e1748382890f037c23a4285828a01b202ac18f00a90a0e1418284890b0e3c0bf443d871610f2218c38b08610a5e1c7891885270a4c188830f052d1076136895d083a09a20a9c30702a50f8e171819307c601f2149c26b052609a2206c40d05c6078a23ec2e3081d0fd6282896303f708ac0fd82c8870312241bc41c7859a01c42a982db098a0f440e3838101ce088c2058177074610ec1fa447981560b2a130c02704c1096617081cb052214444b1823104b20b2a14ac1550a3a0a52237c86f089b0da4439443d870e241a218c38711ad107e11e822e880f)))) (q (q (ReplayFast.packedGroup 6 0x6c01a836d1189014602c80130036014416682d311fe0b8c0c988fd012e111c00d88fb021e23e204bc3f307da05dc2058931073a1002028c013003602e417180970326128c16381bf0a4223ec47e8233021e100c47c844b00a102e600d88ff00b300d400d8371118900d600d88e50036004c07982d301be063c47e8035004e009401088f5105e205409488f902020da415088ff00b202e43fc84d5089104061a281008253120c1408447023b0ea41d6816b00e9040606f817f0702047201ac0350916041c45940f381e6009c00d88f500360fd426a856b020223fc171819508020b1c07d851f06fa127a080c0df058a03cc01080250026006c1b487c9105e20541a288f9025a120c1828311061e0a6416483630a3e250411481a50476005c3fc40f381be000c294848704da006c0f582c9060a09a447a4061860a051a01fc23d020e0402009c013007e229202dc18f08c100fe009889700262104030836d00b60b84009800106e203cc1c688ab032600fa079c2e104b20a44288896304620b2c146830504d6229c4548193021501860098061111e016c1708013031e03cc1b488a3007f00fc290852904660d3c201842702e903ce17080db8002020a030c05b05c2004c0008083071a227a02dc01b0026226201fc2e3059610ac212847f02e9004e0098875007e0b8400988f300c2016c00980db06da248a06dc05b007e004c4798371124e0a4c03680d7004203ca02dc01311a600fc170801311e6016c030c0a91219016e0098001007e0b84479818f025220e402d87df0fc2094c03082d1059e036c49182a104d6099c182831509f60ddc19682a70529036e17080d701b603ce40f812d056e120a06dc02107a6093426a83bd1265018617083db09d60182056c5070a5207ea054c027060e078202dc27f031e253c1448053894a02a201fc0130036240201ac18f0159004e01f801310ca0e241c8801301b60c2400082e109f6014c1468529051600d201fc013007e036a01ac8e7006a204a01fc865000200fa009c01301e60e3402d836d10dd016e07983910026071406d830900b60b8427d837703c20a3411f802500420dc448588371002016440e40f38002036c009803f061207140a780b586e221ca01fc3090281004e00980db02a6215a009c0db061207141e2815300260e3423740138612071401f8001002500fe06d8001016a054c43882d3007e083c2948177109603cc131886d026a0a2c40441538612054617082cb0a4224ec20f40b5838a0c2405a887100ae233a0a0c2e103a1036e06d80f98036239206dc0f90036036c184801b10ce016c1b488fe81f3006c472801b0196006c06d800101f20c2400d88fd0027004c4b0411d86be22ca07cc3090901004e166894f09c6004c07e83c90859016e0c9805a81b7071447240cb92020e3447d40c9844e111c13940b9817225da031c38f04dd006e031800d003600041b5837306de23ac46188f1032a0b8c44b80c911ce04a4416829d090609ac409830502a1032600080c507c102ee223807b086a13d410880ba818b0e3c4764063801a2192025c3ef023a0a12006c37306d6012c00680e10036018c44e88c9121e24441bc81070912122c2428021120620640658482803304d43c182810031018e1b7800d00960dac1b9889d1192018c00d890f116e11140568055004200944818819093620c2059c783031605dc0828170815b0384130831e80ab0e3c488404b90d60036006836f015a0dac070804b00aa064405982e300da0a8c0948027019202e426a856b018a108205cc2e3017103260c48152816701540c8836b009603840bc827110d221bc064810710ea02cc43882d302f60fd413a40b3803621b4437827110d203d422380b301b603e44108141053a017c135834102f902ce26a84cf07ea131416680b282fb05041dd83bd00be05f421a86d30e5a07dc0da819c82fb080c1094179832203840be405586d6012c07a80e110e60de43d0848900aa1214485404b9146064442082e3012e012c44d88a106f2041c26a84cf09a60fd42628041059a039c1fe84008097227c1c7804a81730c2c4b181a2815b003405c836f015903161dd8402815b0dac07a80e10036212c0d088bd05c6221405688b9116a05e411b829b053a0314278882682f309ac2418305101a054616580210a4902b645d838f0525025e17182d305da106a036c2e30326038418f81e1094a138c04b80ad08e1003624b836f01c2006c1b58373111e232c468806d119a0b8c06483e30252234c4678829088e04241c788c7053a0034135826d060a0f6c16582cd0a420fb4119847a82170e3425a410985c6064c07081788173074c1b9836b04460dbc00d821504560a940c7837303420dac02a82e3048e08e41f182cb059a0c141ca826b05360a740a880c5017220d202ac18f0342006c48d87db0fb20bac133826b090609b4182881d00420384245805508ea110c0f081090216070c0e0824305ba066a175c29b053a03140a880b9106d0a960c788a307c60b8c11c88a1059a0e52115c1d300360dbc1b58373042a063c3d082e30781085644788cb11a20a4c1f18215119e061c22380f107e60fbc16b849c844f111c115807a83a70dac1b9885706de0384113884110de21cc4108191004a074c4a9422780360dbc1b9886d10ae088c14e84831082) (q (ReplayFast.packedGroup 6 0x33408c831d06361a1a08cc11905a9033638480cd0f0e1abc3c486d50ca61bbc0ac81d5067206b409e41198a5614b42c2858106c21ac408c879880d701ac11a40bb888e0eac0db83c7017501ee0a28185088e0eac1f681b9006601ec0fc80af07ae101410941418036111c1d582bd07da0d440a88141006505461a8801b088e0eac15e83ed028a06e419f8435041a053e035814a829308f421741478c76024431040cd819a034430c414188ae116c1068219046904960f68124827f05b408f4101848a040209ec465043504c618181bd0419022e2fe85d90b9a17a40f7808b024904b60f8839a8257078c3fe402d82b600b2038c19300e104a611e8450813706a4047809a812707640494127867a0acc07740c7820e06441e140a58a2214141d040698406031a016c0a5005a01a207bc1a701ee0662051c0d1063a028a092c339009e0efc2294121840e08241058066823b06ec057411b83ae058208ac0cf064212540584113819a0aac0238337014d031e1a380c680e70afc039410f821e044c31280910c45044e045808d0d71043e3488611011e1a32086c217024204940b38748821707640fa80ae8213041c11e87f2820308f43f840ff861e09a204fc157021a0e2c4864093813e024a07ec09f050503e604f821c81e7027c098403d813e00f2008c09f002103be04f8362815f027c1104073807201ca01fc43d007d01f61c380ae8083143c020807c81d702ac1ff40e187ba138206fc00305c9037606e8725011a1a6a06ec08f01161aa2064c22d0006144a000c00109cd0306000828a8173000408540b780020f4a05ac00102fd02ce00084a0815f000414840ad80021d1a001c001000502ae0008976815308fc0008442813f004c3e7407f81d60fca01bc03700fd025e08d80ee8057041c06e823d04be13dc04b822d04a2142449d8319098a039c0e781150056027c12b8746813f0ab40ae82770a360d6c095409784be0e7c27b4093836609ea041c32b016d01fe19480b680e324c4270893b033d01b61f983ed060206e4106406381ba093a02cc2c107510146234813e809b11940ee403f920a0e2c14b403583b60722019c447086500be0c780b28037111c1d64013802600cc4204013802600cc4324013803600bc16f8013006602a4434402f8066004c070886910e60ae41b482708027006c01f804d005e016400983df05be0fdc019841710ae0db40c1886f006a01441c3844700c20b3416882cf012e0fb40c6806c80c308f40d54059803600fc01982df10e20b4c11e8408805f00bc019884a809b006c01f802f0066212c11e84510a1e144c271848908c500fe017801b0066004c02c806310961134070823d007e21bc026806110d901660198063003600cc017884b01c201644398369047a01344374059806621c4169801b01c200cc436823d007e01641648305025a202202cc5210a3e24ec4a08059045901361c3807105220b6c2a98511074e0ed201fc021036100be00d8033009a00fc017885706da21bc1c38034805f00cc017886c807f006c02682df032200fa026c03310e60da4031802f006601344378051870e21b2026c033009a00bc07082c510da04f4437404d80660144031403585be03844a7841d077100be00d80330026105c1c9803507ee0b7c01783df088e013416682d1059e0fcc04b83ed031a06e4036c20d02c6035411e83030ebe19041b083e701350136009844707b609b408e8266805f00cc1b2801b006a0b7c01980ad07b61334136887102f60524017843b009900d6019803500c702d442b403581c200cc0098051088e018c05682cd07e60fb443981770026111c1b48035080a00bc21a812703b213d4035c2110391018e145806182522022028c03306ca006c019887102f6087a026c1270759006e00d803310cd00d600984cb09920fd427182cd07e60fb40bb840512e603f2019c033006a225a019c03301c2014401a804d047a092c1bb825d1135013603680508067038402882e1006a004c20b8259081e253c14881cb05a20b3c252895d0a22044c1658231045e0cbc153823f061a14c417b84b1006605540498205009a0302028c0350036226201ac03500a20b4c055806100c60b3400082c3117e24a40c3823d083e03c41f88509020a102c1c2406180c6014401a80e100d602bc03080ab006a0b0c05c4061806a0b4c035806101c200d417082c31182236c496823d030e03c40c7810500fd018601a801b01c20b8404f802511a2063c041883700c20dd2057c3710156038401a82c302a208f420f824b0a1e02bc2718175031e231a031c03501ba0b0c03180ab11cd018e031803500d60b8405480ab01730dc448540ab806a01b611e83ea80c70144031803500d6234401a82e1031e00fa035c2e1032601b404180af015601ac238408385c203fc165406380260da401a82e10152037416982cd047a107c041824b064a0ddc287851304da0c1405784e3091209a407e837902ee10c446c83f3088e2352028c05100690166275822480a308f41a1403581f200d400d88c506da014416982cd0036016400988ff05c6064c47e8097088e23e41a2810880a3006c01a88c506da014400d805901c2004c47f82e303260b1c1ed852904da22cc47d834f00c611f449888f5068a05dc1f1826904ce23e407888fd0622065c064405180a2) (ReplayFast.packedGroup 6 0x19c009881880cf004c01080ab09aa23a402fc37910d5017601080251009016600988f7001a23a2028c49911ed013e12d825704bd008e011880a809b064c0f44049816a02cc25384cd05b60b3407680e6801305ec0c982e7083601c409b84e100120ad2003c1170966001c081404783ca020a016c299005901064878389122d00ee13e827901dd00e6009889c806f059c08e4035832a0b9c020841880630a3c042402d853e03ba014c025106100760dd810c8023004c497400f847e037a002c00f000a05ac03a800f000a05140ef844707da06e40b580af003a11740198369041a0d5c1a88010803b003c002814503be111c1f681b902d602bc11a835906a60d741068459006600460ef81870272120c189400783ea0042002c4470752051400781df07da06e41c983df082e00141068131092201b41ae835105de0074032802d006a0a0401d804d000e036401483b10426084401840078076001c01b80d100120dec01c804f008e0ccc153807900921802023c681008e1dfa024c0d1066601e43448715063a0124090404f8d0a1e54023c0bf07ce02c201cc5fb0d061e2c3c28773055e119c0234037806e0abc01c860d0caa195c329864908d2011e199811480730abc069837b0cc2196c01c864c800f00ec00380370c7e191432086430c7a034c023404d82d201bc057820300bd00d60a2844707da06e4007835d06ae00d414381f901e5001e068803b009a01a400387570bde1d543a887590dfe1a9c2348321009d001e18e80070be61d6c3b087530e061aac233804f83da0234089400788d2001c2f185ed0bae0aa40f6804f0be20344199808d014d001e0af81ad000e1a541588066809b175433d86750cf219f433b8047856200e6199808a8053013401485db0d8a1b0436186bf064200e2014c029008e0abc233811b022a15fc09d81230db60ccc36740298bbe177401485e0809b19ac33485d30cda19bc3388333054e034c03c40478dae1b7c36886e3063a00e61998050806f173c2e185cb0b9200a42e8402d888e0ea4016843704ca00d60a2800f088e0fb40dc8058805b007422383ed028a06e4002820d06a207e41e68212803b111c21a83ed028a06e4002820d0752003c01a803306a20d5c00e8281062500760a2800f03be00c2002c4470752051400781df07da1044040800501fa00c2002c14500ee051422383ed001e077c0dc83a9082202040578459006610d419d832d06a60dc44ca803b0646049c0fb810b0126079c1fb839307be105c00e8005006e00e41cd86e10c521ba436986e505e6034401640398b12162c4c984af010e1b7c313806b0d7500de36c868f0d6a0494365400587ee105c01c80d1009a00140048007131601cc2f885ed0bea17cc0238036809b06b4026805d013a12ac2c2839b0d4605bc34c405d85e60be4357404d835a013402e812d0b1612bc04e82f305f21dc202ec1ad0ef21c1c39682f302dd01360d6804d00ba013c06184bf095e0bec04e80f705e60be4397405d8ce61c6c385871708ce0be415480a2809b04b4092858b095e027417982f90e1100e601c86050c0e182c092860e807301ec01c862f0cb2049430c4039819e0c7401c805d009a0bc432f81250c6101ee067864f0ca218b431b864d03ae0edc0ac807a80bb0aa433181250c65013603c804d0cc900e602e861a803b051422383ed001e077c0dc83a90822023c04080af08b200cc19d836f06a60c8c1b8801d00720a1a02ec61f0c3a185c023c2a9011500b61548078803b003c0a281df088e0fb40dc80af086a07dc04980330646049c085805d005a007403f818b050d007608f810f008e007406e81010012042202ec145088e0fb40dc84350216003c0ef80af03ee01740498187023e043c41381071051023e13c827d01de0c4422b80328103111c1f68081080a10d2045c2f100f1021e18d836080f3119c18d80788103003c01ac2110069016621b8435067e0c4c1ab8359064608341d4845502d608d2023c0470576016203cc17313260d82035c2f1013501961008010808f0c0412440378bf2022c2f2402d875e172c2e2804f0b8d003e009800e80370084404400f888e0fb40078437086a101405d400f888e0fb41d5801b057a05140ec800f029e04c2007c00f028a061c0ec844707da0eac00d82bd037205dc1c98417006e08440fc81f7046a052c03a803306da0834191835106260a0408881f3005a21e44278881018e216a01bc14503b20722016c2ef060200b4048808f0c2e185430280290c3d00b6263802d066a02340a386350c6e18e423282a7022900b634e869b0d4200a619982a708ce0452007c44707da05140dc806b05de003c01984050419003e035834b06920bbc0a281850036111c1d582bd07da06e41c983df082e0c8c077833f06820cec00787870d5e1e241b085790b0a08341fb812c801f0af4177832301de0c4419d8341024e0d341a581b907be105c17a82f9001e0d842bf8581091e01e41438029010e00b404080370c56186c32585cf008e056c032402d8cf2059406a400f83721d7c378865d01aa262c040800f000a1a1c01685fe80d705140c2814100d501ee0d3813c80d705140c381850036111c1d582bd07da06e41c983df082e01ec19180ef06060bf420880bb086a0c4c035828107620db41eb83cb022204fc05781e703ee))) (q (ReplayFast.packedGroup 5 0x71a005c03511ed000600988e9001a004c474801f0026002c48b800110d622740c781c502ea13842728937016e03ec40c8105002a03c2000c01310620074005806700820064000401f802623a4009801d11ee1fec4358029003d000640c800109aa139402d886a802b01dc00a401d802623a400581430049002e00988e9001a00ec037800b01ea007403d400b80de002c3a48045030e111c0028135026604141f782cd006e11640198435060a06fc017889d103221ac010848a805f0b2402b852910120304420400b80de002c0bb801310d6063c01789311032139405b889c8017019c0788105001608f41b48055120621ac0c780fb014a1352005c06f01e204143c18067001621c411e836905a6094443783d507660e0c280400b831e03ec26a84d30616258c27182e1012a002c165817501320b3418281bf0112011c21b401d808a061c223800507de0b5c025801c80df00ec03c807d008a0414037823d00262454260886a80fb011408281cd088a064422680ad05d2004c4888149121d01e601d807900f7004c01ac915122600d4435407980ce01be1b4805c80cf1114034405d802601ca013c2e710d10096222886a8047009c011889a803f1354272805a80130174012801e80070024001404d85ce03842384043916a0e2c45c400380ce0db403c804d0086000c289806f1221010e0018513008501e60098025113901be094806e80eb0314473405d80ba2092039c355122101be1b8892080d7207c1c6881a80cf004c418406384aa0322026c3730077004c47b403181ae01ca004c373002623a41b68013007223dc1b8806b12222454004890300aa00c401d891302f6013201dc90300aa01ac1ef8067059a018a018c90300fa1444018886a8013227401d891302f621ac0c98071001203ac09b823b0ff60084082841510310136026886a807700b411e890f00fa14440cf886a805b001416b82d900760c44016402b847e00ac054406b86e6004c1b6806b11d10166037889e804f009c02c406b922e0dc448888f7122a01ac435407392320e24491406f871a2292035c2e700d500b6016826a807700b401d826680db0b4c26e401f803e202a011c0270045017e071805e80d7064c05c405f80be01a6009886a80cf244c002890e80bf004c00b890300d6041c2458013080d01660108816802f005c01cc013116d005e00b8038805713ac0644029847e029200bc06b00ce00a4034801300b2005c3fd823f014a135402f401786a2028400b81ff002a08ec1468105014a132c01580e480d7004c474406980d2099c135831101f101a614f802d01f203fa014c01300b200a405e83a480cf) (q (ReplayFast.packedGroup 4 0x34065401d86da0072018c003000f001c0194017809e005c002401f86e623ea008c005005623da006c02b0009002e006800b00610036006801306da01ca006c011001a232c1c3800b1199004601f836d002200d400888c6802f08fc03180a88023027c000805f008500360008016800b0014003c0370026002c0e3400580660db402e8033000600cc1b68033000e04ac1b8800d06e6001416688010ff201843fd400d8066001c1b8803306e600e2003c117008a045c259812f01e205dc1b8852706e600340c0801f000e00440fe8439060a00f411e803b00d2004c03888e8802305dc1b8810300ca053421c8305007a08f4008403d91fe23f403688f6802300ec008807106ee23a2008c03d002206bc43f403d904203a4435403b922a0ddc439403990021fe43ff81af0ff5001e0498006806f017c01b40358716232a005c039006a041c02f836b0026002c01d8143009208f447b403b86d200d400980390762014448a81070076135423988e8807708f40524039806a00de0008038806b004c01b400b801600d401bc36d119100d6005803506da233c1b4836d035e234201ac36d00160dac462400b80260dac1b4800a8067004c464402f902a008444c40259146008440e401f815e00f404b401d80b20084035401592160e3c490400d8026) (ReplayFast.packedGroup 3 0x2600144648001116e017c44e88e900d2245c0e28002800b0dc41b988f7122a01a417380048007000c249400581b6000e003800500060e3c00f836d000d001600b8003800e0dcc0018007000a0024005836d11ea01d400a824100e221a2005c1770006002c018878300460024003800506da23d400a8027001d00261b880068007001c00e8003000a004400583710032003444b88411146064c173802b047e00a44cf800900e215ac200802d07ca2282006c0050022002c1b88019001a0094010801b05ce08fc40983fb009a064c029850e8023002c00c802f0026004200ec00706da002c0018019003a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14201 : (runProg 6 (evenMask 217) (s14201,get4 s14201 0) p14201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h50 h51 h52 h57 h67 h73 h74 h85 h115
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u74 (R u73 (R u65 Z434 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u116 := (R u52 Z2628 52)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s14201 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z6827 u21 21) u85 85),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u96 Z1607 96),(R (R Z3023 u51 51) u57 57),Z4899⟩,⟨⟨(R u74 Z497 74),(R (R Z7381 u75 75) u105 105),(R u74 Z497 74),(R u74 Z497 74)⟩,Z1960,Z3324,Z5168⟩,⟨⟨(R u115 Z971 115),(R (R Z7659 u21 21) u85 85),(R u115 Z971 115),(R u115 Z971 115)⟩,(R u112 Z2285 112),Z3633,Z5545⟩,⟨(R u74 Z1347 74),(R u52 (R (R Z2650 u50 50) u51 51) 52),Z3878,Z5834⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z7056 u21 21) u75 75) u85 85),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u96 Z1658 96),Z3114,Z4936⟩,⟨⟨(R u74 Z606 74),(R (R (R Z7431 u21 21) u77 77) u85 85),(R u74 Z606 74),(R u74 Z606 74)⟩,Z2019,Z3397,Z5256⟩,⟨⟨(R Z1038 u116 116),(R (R Z7683 u21 21) u85 85),(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u48 Z2364 48),Z3699,Z5649⟩,⟨(R (R Z1410 u75 75) u89 89),Z2754,Z4273,Z5868⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R (R (R Z7295 u21 21) u75 75) u77 77) u85 85),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u52 Z1828 52),Z3181,Z5015⟩,⟨⟨Z748,Z7544,Z748,Z748⟩,(R u112 Z2073 112),Z3465,Z5376⟩,⟨Z1148,(R u112 Z2431 112),Z3765,Z5740⟩,⟨Z1472,(R Z2808 u51 51),Z4717,(R (R (R Z6449 u21 21) u85 85) u89 89)⟩⟩,⟨⟨⟨Z353,(R Z7330 u75 75),Z353,Z353⟩,(R Z1896 u33 33),Z3262,Z5052⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z7630,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2204,Z3555,Z5407⟩,⟨(R u32 Z1221 32),(R u112 Z2484 112),Z3847,Z5784⟩,⟨(R u96 Z1558 96),Z2958,Z4797,(R (R Z6491 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R Z6920 u21 21) u75 75) u85 85),Z161,Z161⟩,(R u32 Z1638 32),(R Z3048 u121 121),Z4909⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z7407 u77 77),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,Z1974,Z3328,Z5188⟩,⟨⟨(R u52 Z996 52),(R (R Z7664 u21 21) u85 85),(R u52 Z996 52),(R u52 Z996 52)⟩,Z2314,Z3642,Z5566⟩,⟨(R Z1355 u89 89),(R u49 Z2686 49),Z3882,Z5842⟩⟩,⟨⟨⟨Z247,(R (R Z7095 u21 21) u85 85),Z247,Z247⟩,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z3121,Z4951⟩,⟨⟨Z632,(R Z7466 u77 77),Z632,Z632⟩,(R u48 Z2038 48),Z3430,Z5271⟩,⟨⟨Z1114,(R Z7709 u89 89),Z1114,Z1114⟩,(R u112 Z2389 112),Z3706,Z5679⟩,⟨(R u32 Z1419 32),(R (R Z2781 u114 114) u117 117),Z4405,Z5956⟩⟩,⟨⟨⟨Z310,(R Z7307 u75 75),Z310,Z310⟩,(R (R Z1865 u98 98) u116 116),Z3210,Z5029⟩,⟨⟨(R Z774 u77 77),(R (R (R Z7571 u21 21) u85 85) u105 105),(R Z774 u77 77),(R Z774 u77 77)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3493,Z5389⟩,⟨(R Z1169 u21 21),(R u48 Z2457 48),Z3773,Z5746⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R u115 Z2819 115),Z4741,(R (R Z6458 u21 21) u85 85)⟩⟩,⟨⟨⟨Z379,(R (R (R Z7335 u21 21) u75 75) u85 85),Z379,Z379⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),(R u48 (R u32 Z3284 32) 48),Z5078⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,(R Z2236 u105 105),Z3564,Z5417⟩,⟨(R u96 Z1241 96),(R u115 (R u113 Z2612 113) 115),Z3855,Z5808⟩,⟨(R u32 Z1575 32),(R (R Z2970 u50 50) u57 57),Z4842,Z6684⟩⟩⟩,⟨⟨⟨⟨Z186,Z6969,Z186,Z186⟩,(R u96 Z1645 96),Z3081,Z4921⟩,⟨⟨Z531,(R Z7419 u77 77),Z531,Z531⟩,Z1991,Z3337,Z5202⟩,⟨⟨Z1010,(R (R (R Z7669 u21 21) u85 85) u105 105),Z1010,Z1010⟩,Z2335,Z3649,Z5576⟩,⟨Z1375,(R u49 Z2698 49),Z4017,Z5856⟩⟩,⟨⟨⟨Z263,(R (R (R Z7111 u21 21) u85 85) u105 105),Z263,Z263⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3147,Z4973⟩,⟨⟨Z671,(R (R (R Z7501 u21 21) u85 85) u89 89),Z671,Z671⟩,(R u48 Z2050 48),Z3439,Z5301⟩,⟨Z1137,(R u48 Z2405 48),Z3741,Z5697⟩,⟨(R u32 Z1432 32),Z2787,Z4557,(R (R Z6124 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z323 u3 3),(R Z7316 u75 75),(R Z323 u3 3),(R Z323 u3 3)⟩,(R (R Z1870 u98 98) u116 116),Z3235,Z5035⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7576 u21 21) u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u34 Z2141 34),Z3500,Z5395⟩,⟨(R Z1197 u85 85),(R u112 Z2473 112),Z3799,Z5761⟩,⟨(R u32 Z1532 32),(R u52 Z2841 52),Z4749,(R (R (R Z6468 u21 21) u85 85) u105 105)⟩⟩,⟨⟨⟨Z404,(R (R (R Z7340 u21 21) u75 75) u85 85),Z404,Z404⟩,(R u34 Z1931 34),(R u112 (R u96 Z3310 96) 112),Z5086⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z7641 u21 21) u85 85) u89 89),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R u48 Z2243 48),Z3595,Z5497⟩,⟨(R (R Z1278 u9 9) u57 57),(R u115 (R u113 Z2616 113) 115),Z3866,Z5817⟩,⟨(R u32 Z1582 32),(R (R Z2996 u114 114) u121 121),Z4862,Z6797⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R (R Z6975 u21 21) u85 85) u105 105),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u96 Z1652 96),Z3107,Z4930⟩,⟨⟨Z565,(R (R (R Z7425 u21 21) u77 77) u85 85),Z565,Z565⟩,Z2007,Z3385,Z5234⟩,⟨⟨Z1023,(R (R Z7678 u21 21) u85 85),Z1023,Z1023⟩,(R u48 Z2359 48),Z3672,Z5585⟩,⟨Z1385,Z2744,Z4173,Z5862⟩⟩,⟨⟨⟨Z289,(R (R Z7117 u21 21) u85 85),Z289,Z289⟩,(R (R Z1813 u67 67) u97 97),(R (R Z3157 u117 117) u121 121),Z5000⟩,⟨⟨Z735,(R (R Z7507 u21 21) u85 85),Z735,Z735⟩,(R u112 Z2065 112),Z3455,Z5357⟩,⟨(R Z1142 u85 85),(R u48 Z2411 48),Z3760,Z5727⟩,⟨(R u96 Z1452 96),Z2797,Z4633,(R (R (R Z6304 u21 21) u77 77) u85 85)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z7324 u75 75),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1886,Z3250,Z5041⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7609,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u74 Z2181 74),Z3508,Z5402⟩,⟨(R u32 Z1206 32),(R u112 Z2478 112),Z3823,Z5772⟩,⟨(R u96 Z1546 96),(R Z2887 u116 116),Z4777,(R (R Z6485 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u74 (R u73 Z489 73) 74),(R (R (R Z7346 u75 75) u89 89) u105 105),(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,Z1953,Z3320,Z5151⟩,⟨⟨(R Z958 u51 51),(R (R Z7655 u21 21) u85 85),(R Z958 u51 51),(R Z958 u51 51)⟩,(R u48 Z2255 48),Z3616,Z5529⟩,⟨Z1312,(R u52 Z2646 52),Z3873,Z5827⟩,⟨(R u96 Z1602 96),Z3005,Z4876,(R (R Z6820 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R Z6828 u21 21) u85 85),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,(R u96 Z1608 96),(R (R Z3025 u51 51) u57 57),Z4900⟩,⟨⟨(R u74 Z498 74),(R Z7398 u77 77),(R u74 Z498 74),(R u74 Z498 74)⟩,Z1966,Z3325,Z5174⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R (R (R Z7660 u21 21) u85 85) u105 105),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,(R u112 Z2287 112),Z3637,Z5547⟩,⟨Z1348,(R u52 (R (R Z2651 u50 50) u51 51) 52),Z3879,Z5837⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z7057 u75 75) u89 89),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u34 Z1723 34),Z3115,Z4940⟩,⟨⟨(R Z616 u75 75),(R (R (R Z7432 u21 21) u77 77) u85 85),(R Z616 u75 75),(R Z616 u75 75)⟩,Z2024,Z3424,Z5257⟩,⟨⟨(R Z1039 u116 116),(R (R Z7684 u21 21) u85 85),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u112 Z2376 112),Z3701,Z5657⟩,⟨(R (R Z1412 u75 75) u89 89),(R Z2755 u50 50),Z4301,Z5870⟩⟩,⟨⟨⟨Z300,(R (R Z7299 u75 75) u77 77),Z300,Z300⟩,(R u52 (R u34 Z1830 34) 52),Z3182,Z5017⟩,⟨⟨Z749,(R (R (R Z7567 u21 21) u85 85) u89 89),Z749,Z749⟩,(R u112 Z2074 112),Z3467,Z5378⟩,⟨Z1158,(R u112 Z2435 112),Z3767,Z5741⟩,⟨Z1478,(R Z2810 u51 51),Z4733,(R (R (R Z6450 u21 21) u85 85) u89 89)⟩⟩,⟨⟨⟨Z354,(R Z7331 u75 75),Z354,Z354⟩,(R Z1897 u33 33),Z3264,Z5053⟩,⟨⟨Z883,Z7631,Z883,Z883⟩,Z2205,Z3559,Z5413⟩,⟨(R u96 Z1229 96),(R u112 Z2487 112),Z3848,Z5785⟩,⟨(R u96 Z1559 96),Z2959,Z4816,(R (R Z6492 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R (R Z6934 u21 21) u77 77) u85 85),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u32 Z1640 32),Z3052,Z4913⟩,⟨⟨Z518,(R Z7409 u77 77),Z518,Z518⟩,(R Z1976 u98 98),Z3331,Z5189⟩,⟨⟨(R u52 Z998 52),(R (R Z7665 u21 21) u85 85),(R u52 Z998 52),(R u52 Z998 52)⟩,Z2315,Z3644,Z5571⟩,⟨Z1360,(R u49 Z2687 49),Z3883,Z5848⟩⟩,⟨⟨⟨Z257,Z7105,Z257,Z257⟩,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z3125,Z4960⟩,⟨⟨Z633,(R Z7484 u77 77),Z633,Z633⟩,(R u48 Z2039 48),Z3432,Z5273⟩,⟨⟨(R Z1119 u21 21),(R Z7731 u89 89),(R Z1119 u21 21),(R Z1119 u21 21)⟩,(R u112 Z2390 112),Z3707,Z5681⟩,⟨(R u32 Z1426 32),(R (R Z2782 u114 114) u117 117),Z4417,Z5996⟩⟩,⟨⟨⟨Z314,(R (R (R Z7308 u21 21) u75 75) u85 85),Z314,Z314⟩,(R (R Z1867 u98 98) u116 116),Z3211,Z5030⟩,⟨⟨(R Z775 u75 75),(R (R Z7573 u21 21) u85 85),(R Z775 u75 75),(R Z775 u75 75)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3495,Z5390⟩,⟨Z1180,(R u48 Z2461 48),Z3774,Z5749⟩,⟨(R (R Z1515 u77 77) u89 89),(R u115 Z2820 115),Z4743,(R (R Z6460 u21 21) u85 85)⟩⟩,⟨⟨⟨Z380,(R (R (R (R Z7336 u21 21) u75 75) u85 85) u105 105),Z380,Z380⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),(R u112 (R u96 Z3300 96) 112),Z5080⟩,⟨⟨Z920,(R (R (R Z7638 u21 21) u85 85) u89 89),Z920,Z920⟩,(R (R Z2237 u75 75) u105 105),Z3566,Z5453⟩,⟨(R u96 Z1242 96),(R u115 (R u113 Z2613 113) 115),Z3856,Z5813⟩,⟨(R u32 Z1578 32),(R (R Z2971 u50 50) u57 57),Z4848,Z6696⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R Z6971 u21 21) u85 85) u89 89),Z187,Z187⟩,(R u96 Z1647 96),(R Z3103 u116 116),Z4923⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z7420 u77 77),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,Z1996,Z3339,Z5223⟩,⟨⟨Z1016,(R (R (R Z7670 u21 21) u85 85) u105 105),Z1016,Z1016⟩,(R (R Z2343 u77 77) u105 105),Z3651,Z5580⟩,⟨Z1376,Z2734,Z4033,Z5857⟩⟩,⟨⟨⟨Z267,(R (R Z7114 u21 21) u85 85),Z267,Z267⟩,Z1796,(R (R Z3152 u117 117) u121 121),Z4975⟩,⟨⟨(R Z694 u10 10),(R (R Z7503 u21 21) u85 85),(R Z694 u10 10),(R Z694 u10 10)⟩,(R u112 Z2058 112),Z3451,Z5309⟩,⟨Z1139,(R u48 Z2406 48),Z3756,Z5704⟩,⟨(R u96 Z1440 96),Z2790,Z4573,(R Z6242 u75 75)⟩⟩,⟨⟨⟨(R Z326 u3 3),(R Z7317 u75 75),(R Z326 u3 3),(R Z326 u3 3)⟩,Z1871,Z3236,Z5036⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7577 u21 21) u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u34 Z2144 34),Z3503,Z5396⟩,⟨(R Z1198 u85 85),(R u112 Z2474 112),Z3810,Z5764⟩,⟨(R u32 Z1533 32),(R u52 Z2847 52),Z4752,(R (R Z6476 u21 21) u85 85)⟩⟩,⟨⟨⟨Z405,(R (R (R Z7341 u21 21) u75 75) u85 85),Z405,Z405⟩,(R u34 Z1937 34),Z3317,Z5114⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z7642 u21 21) u85 85) u89 89),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R u48 Z2249 48),Z3613,Z5505⟩,⟨(R (R Z1279 u9 9) u57 57),(R u115 (R u113 Z2617 113) 115),Z3868,Z5819⟩,⟨(R u96 Z1599 96),(R (R Z2997 u114 114) u121 121),Z4864,Z6809⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z6978 u21 21) u85 85),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u96 Z1654 96),Z3108,Z4931⟩,⟨⟨(R Z588 u10 10),(R (R (R Z7426 u21 21) u77 77) u85 85),(R Z588 u10 10),(R Z588 u10 10)⟩,Z2014,Z3393,Z5248⟩,⟨⟨Z1027,(R (R Z7680 u21 21) u85 85),Z1027,Z1027⟩,(R u48 Z2360 48),Z3679,Z5586⟩,⟨(R (R Z1407 u75 75) u89 89),Z2748,Z4213,Z5863⟩⟩,⟨⟨⟨Z293,Z7172,Z293,Z293⟩,Z1818,Z3158,Z5001⟩,⟨⟨Z737,(R (R Z7508 u21 21) u85 85),Z737,Z737⟩,(R u112 Z2067 112),Z3456,Z5361⟩,⟨(R Z1143 u85 85),(R u112 Z2428 112),Z3761,Z5730⟩,⟨(R u96 Z1457 96),Z2802,Z4645,(R Z6340 u77 77)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z7325 u75 75) u105 105),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1887,Z3251,Z5043⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7610,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2189,Z3510,Z5404⟩,⟨(R u32 Z1215 32),(R u112 Z2479 112),Z3829,Z5775⟩,⟨(R u96 Z1547 96),(R Z2888 u116 116),Z4789,(R (R Z6487 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u74 (R u73 Z491 73) 74),(R (R Z7350 u75 75) u89 89),(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,Z1954,Z3321,Z5153⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R Z7656 u21 21) u85 85),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,(R u48 Z2261 48),Z3619,Z5541⟩,⟨Z1316,(R u52 Z2647 52),Z3874,Z5830⟩,⟨(R u96 Z1604 96),Z3006,Z4885,(R (R (R Z6822 u21 21) u85 85) u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,(R (R Z6889 u21 21) u85 85),Z141,Z141⟩,(R u32 Z1631 32),(R u115 Z3030 115),Z4904⟩,⟨⟨(R u74 Z501 74),(R (R (R Z7399 u21 21) u77 77) u85 85),(R u74 Z501 74),(R u74 Z501 74)⟩,Z1970,Z3326,Z5179⟩,⟨⟨Z989,(R (R Z7662 u21 21) u85 85),Z989,Z989⟩,Z2295,Z3639,Z5560⟩,⟨(R u74 Z1352 74),(R u52 (R (R Z2652 u50 50) u51 51) 52),Z3880,Z5839⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R (R Z7070 u21 21) u77 77) u85 85),(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R u34 (R Z1733 u33 33) 34) u50 50),Z3119,Z4946⟩,⟨⟨Z621,(R (R (R Z7433 u21 21) u77 77) u85 85),Z621,Z621⟩,Z2028,Z3427,Z5269⟩,⟨⟨(R Z1040 u116 116),(R (R Z7685 u21 21) u85 85),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u112 Z2378 112),Z3703,Z5666⟩,⟨Z1413,(R Z2756 u50 50),Z4381,Z5871⟩⟩,⟨⟨⟨Z308,(R (R Z7303 u75 75) u77 77),Z308,Z308⟩,(R u52 (R u34 Z1834 34) 52),Z3184,Z5019⟩,⟨⟨(R (R Z772 u75 75) u77 77),(R (R Z7569 u21 21) u85 85),(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,(R u112 Z2076 112),Z3488,Z5380⟩,⟨Z1167,(R u112 Z2436 112),Z3769,Z5742⟩,⟨Z1485,(R Z2813 u51 51),Z4734,(R (R (R Z6451 u21 21) u85 85) u89 89)⟩⟩,⟨⟨⟨Z377,(R (R (R (R Z7332 u21 21) u75 75) u85 85) u89 89),Z377,Z377⟩,Z1899,(R u48 (R u32 Z3274 32) 48),Z5056⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R (R (R Z7634 u21 21) u85 85) u89 89),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,Z2208,Z3560,Z5414⟩,⟨(R u96 Z1236 96),(R u49 Z2501 49),Z3852,Z5787⟩,⟨(R u96 Z1561 96),Z2962,Z4819,Z6596⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R Z6947 u21 21) u85 85),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u32 Z1642 32),(R u52 Z3054 52),Z4914⟩,⟨⟨Z519,(R Z7410 u77 77),Z519,Z519⟩,Z1977,Z3333,Z5196⟩,⟨⟨(R u52 Z999 52),(R (R Z7666 u21 21) u85 85),(R u52 Z999 52),(R u52 Z999 52)⟩,Z2319,Z3645,Z5573⟩,⟨Z1364,(R u49 Z2692 49),Z3886,Z5849⟩⟩,⟨⟨⟨Z261,(R (R (R Z7107 u21 21) u85 85) u89 89),Z261,Z261⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z3130 u57 57),Z4971⟩,⟨⟨Z634,Z7497,Z634,Z634⟩,(R u48 Z2044 48),Z3433,Z5284⟩,⟨⟨Z1133,Z7815,Z1133,Z1133⟩,Z2401,Z3713,Z5686⟩,⟨(R u32 Z1430 32),(R (R Z2785 u114 114) u117 117),Z4473,Z6084⟩⟩,⟨⟨⟨Z315,(R Z7312 u75 75),Z315,Z315⟩,(R (R Z1868 u98 98) u116 116),Z3222,Z5032⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7574 u21 21) u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2136,Z3496,Z5391⟩,⟨Z1191,(R u48 Z2465 48),Z3793,Z5752⟩,⟨(R (R Z1516 u77 77) u85 85),(R u115 Z2830 115),Z4744,(R (R Z6464 u21 21) u85 85)⟩⟩,⟨⟨⟨Z401,(R (R (R Z7338 u21 21) u75 75) u85 85),Z401,Z401⟩,Z1924,(R u112 (R u96 Z3306 96) 112),Z5081⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R (R Z7639 u21 21) u85 85) u89 89),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R (R Z2238 u75 75) u105 105),Z3572,Z5480⟩,⟨(R u96 Z1245 96),(R u115 (R u113 Z2614 113) 115),Z3859,Z5815⟩,⟨(R u32 Z1580 32),(R (R Z2993 u114 114) u121 121),Z4860,Z6712⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z6973 u21 21) u85 85),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u96 Z1649 96),(R Z3104 u116 116),Z4927⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z7421 u77 77),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z2001,Z3341,Z5225⟩,⟨⟨Z1017,(R (R (R Z7671 u21 21) u85 85) u105 105),Z1017,Z1017⟩,(R (R Z2344 u77 77) u105 105),Z3665,Z5582⟩,⟨Z1380,Z2742,Z4081,Z5858⟩⟩,⟨⟨⟨Z287,(R (R Z7115 u21 21) u85 85),Z287,Z287⟩,(R u115 Z1797 115),(R (R Z3153 u117 117) u121 121),Z4992⟩,⟨⟨(R Z697 u10 10),(R (R Z7504 u21 21) u85 85),(R Z697 u10 10),(R Z697 u10 10)⟩,(R u112 Z2061 112),Z3452,Z5333⟩,⟨Z1140,(R u48 Z2408 48),Z3758,Z5706⟩,⟨(R u96 Z1444 96),Z2795,Z4577,(R (R (R Z6248 u21 21) u75 75) u85 85)⟩⟩,⟨⟨⟨Z334,(R Z7319 u75 75),Z334,Z334⟩,Z1874,Z3248,Z5038⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7607,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R Z2159 u10 10),Z3505,Z5397⟩,⟨Z1199,(R u112 Z2475 112),Z3813,Z5768⟩,⟨(R u32 Z1534 32),Z2864,Z4758,(R (R Z6480 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u74 (R u73 Z486 73) 74),(R (R (R Z7342 u21 21) u75 75) u85 85),(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,(R u34 Z1943 34),Z3318,Z5149⟩,⟨⟨Z936,(R (R Z7652 u21 21) u85 85),Z936,Z936⟩,(R u48 Z2253 48),Z3614,Z5508⟩,⟨(R (R Z1280 u9 9) u57 57),(R (R u115 Z2626 115) u116 116),Z3869,Z5824⟩,⟨(R u96 Z1600 96),(R Z2998 u114 114),Z4866,Z6816⟩⟩⟩,⟨⟨⟨⟨(R Z192 u67 67),(R (R Z6980 u21 21) u85 85),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u96 Z1656 96),Z3109,Z4933⟩,⟨⟨Z590,(R (R (R (R Z7427 u21 21) u77 77) u85 85) u105 105),Z590,Z590⟩,Z2016,Z3394,Z5250⟩,⟨⟨Z1029,(R (R Z7681 u21 21) u85 85),Z1029,Z1029⟩,(R u48 Z2361 48),Z3680,Z5597⟩,⟨(R Z1408 u89 89),Z2749,Z4237,Z5865⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z7293 u75 75) u77 77),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u52 (R u34 Z1821 34) 52),Z3163,Z5013⟩,⟨⟨Z738,(R (R Z7510 u21 21) u85 85),Z738,Z738⟩,(R u112 Z2070 112),Z3460,Z5362⟩,⟨(R Z1145 u85 85),(R u112 Z2429 112),Z3763,Z5731⟩,⟨(R u96 Z1458 96),Z2803,Z4705,(R (R Z6402 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z7328 u75 75),(R Z351 u67 67),(R Z351 u67 67)⟩,Z1891,Z3252,Z5045⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7616 u105 105),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2202,Z3534,Z5405⟩,⟨(R u32 Z1216 32),(R u112 Z2481 112),Z3831,Z5776⟩,⟨(R u96 Z1549 96),(R Z2891 u116 116),Z4791,(R (R Z6488 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u74 (R u73 Z492 73) 74),(R Z7375 u75 75),(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,Z1958,Z3322,Z5155⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R Z7657 u21 21) u85 85),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,(R u112 Z2274 112),Z3620,Z5543⟩,⟨(R Z1330 u10 10),(R u52 Z2648 52),Z3875,Z5831⟩,⟨(R u96 Z1605 96),Z3009,Z4888,(R (R Z6825 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,(R Z6919 u75 75),Z158,Z158⟩,(R u32 Z1636 32),(R u115 Z3045 115),Z4907⟩,⟨⟨(R u74 Z504 74),(R (R Z7400 u77 77) u89 89),(R u74 Z504 74),(R u74 Z504 74)⟩,(R Z1972 u98 98),Z3327,Z5181⟩,⟨⟨(R u52 Z993 52),(R (R Z7663 u21 21) u85 85),(R u52 Z993 52),(R u52 Z993 52)⟩,Z2313,Z3641,Z5565⟩,⟨(R u74 Z1353 74),(R u49 Z2682 49),Z3881,Z5841⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z7083 u21 21) u85 85),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z3120,Z4950⟩,⟨⟨Z622,(R Z7464 u77 77),Z622,Z622⟩,(R u48 Z2035 48),Z3428,Z5270⟩,⟨⟨Z1095,(R (R Z7687 u21 21) u85 85),Z1095,Z1095⟩,(R u112 Z2388 112),Z3704,Z5671⟩,⟨(R u32 Z1418 32),(R Z2757 u50 50),Z4389,Z5942⟩⟩,⟨⟨⟨Z309,(R (R Z7304 u75 75) u77 77),Z309,Z309⟩,Z1853,Z3189,Z5028⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R (R Z7570 u21 21) u85 85),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3489,Z5381⟩,⟨Z1168,(R u112 Z2437 112),Z3771,Z5745⟩,⟨(R Z1490 u21 21),(R u115 Z2818 115),Z4737,(R (R (R Z6452 u21 21) u85 85) u89 89)⟩⟩,⟨⟨⟨Z378,(R (R (R Z7334 u21 21) u75 75) u85 85),Z378,Z378⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),(R u48 (R u32 Z3280 32) 48),Z5061⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R (R (R Z7635 u21 21) u85 85) u89 89),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,Z2209,Z3561,Z5416⟩,⟨(R u96 Z1238 96),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z3854,Z5801⟩,⟨Z1572,(R (R Z2968 u50 50) u57 57),Z4820,Z6680⟩⟩⟩,⟨⟨⟨⟨Z185,(R (R Z6959 u21 21) u85 85),Z185,Z185⟩,(R u96 Z1644 96),Z3075,Z4920⟩,⟨⟨Z522,(R (R (R Z7411 u21 21) u77 77) u85 85),Z522,Z522⟩,Z1989,Z3335,Z5201⟩,⟨⟨(R u52 Z1005 52),(R (R (R Z7668 u21 21) u85 85) u105 105),(R u52 Z1005 52),(R u52 Z1005 52)⟩,Z2329,Z3647,Z5574⟩,⟨Z1374,(R u49 Z2693 49),Z4009,Z5855⟩⟩,⟨⟨⟨Z262,(R (R Z7109 u21 21) u85 85),Z262,Z262⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z3131 u57 57),Z4972⟩,⟨⟨Z638,Z7498,Z638,Z638⟩,(R u48 Z2048 48),Z3434,Z5292⟩,⟨⟨Z1134,(R Z7827 u105 105),Z1134,Z1134⟩,(R u48 Z2403 48),Z3733,Z5687⟩,⟨(R u32 Z1431 32),(R Z2786 u114 114),Z4501,Z6092⟩⟩,⟨⟨⟨Z320,(R (R Z7313 u75 75) u105 105),Z320,Z320⟩,(R Z1869 u116 116),Z3234,Z5034⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7575 u21 21) u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u34 Z2138 34),Z3498,Z5393⟩,⟨(R Z1196 u85 85),(R u48 Z2471 48),Z3794,Z5760⟩,⟨(R u32 Z1530 32),(R Z2837 u117 117),Z4745,(R (R (R Z6466 u21 21) u85 85) u105 105)⟩⟩,⟨⟨⟨Z403,(R (R (R Z7339 u21 21) u75 75) u85 85),Z403,Z403⟩,(R u34 Z1930 34),(R u112 (R u96 Z3309 96) 112),Z5082⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z7640 u21 21) u85 85) u89 89),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,Z2242,Z3575,Z5488⟩,⟨(R u96 Z1247 96),(R u115 (R u113 Z2615 113) 115),Z3861,Z5816⟩,⟨(R u32 Z1581 32),(R (R Z2994 u114 114) u121 121),Z4861,(R Z6766 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z6974 u21 21) u85 85),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u96 Z1651 96),Z3105,Z4929⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z2004,Z3351,Z5229⟩,⟨⟨Z1018,(R (R (R Z7672 u21 21) u85 85) u105 105),Z1018,Z1018⟩,(R Z2345 u77 77),Z3668,Z5583⟩,⟨Z1381,Z2743,Z4109,Z5859⟩⟩,⟨⟨⟨Z288,(R (R Z7116 u21 21) u85 85),Z288,Z288⟩,(R u115 Z1808 115),(R (R Z3156 u117 117) u121 121),Z4994⟩,⟨⟨(R Z721 u77 77),(R (R (R Z7505 u21 21) u85 85) u105 105),(R Z721 u77 77),(R Z721 u77 77)⟩,(R u112 Z2064 112),Z3454,Z5334⟩,⟨Z1141,(R u48 Z2410 48),Z3759,Z5707⟩,⟨(R u96 Z1451 96),Z2796,Z4585,(R Z6284 u75 75)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R (R Z7320 u21 21) u75 75) u85 85),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1881,Z3249,Z5040⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7608,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u74 Z2178 74),Z3506,Z5401⟩,⟨(R Z1200 u85 85),(R u112 Z2477 112),Z3821,Z5770⟩,⟨(R u32 Z1535 32),Z2870,Z4774,(R (R Z6484 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u74 (R u73 Z488 73) 74),(R (R Z7345 u75 75) u89 89),(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,Z1948,Z3319,Z5150⟩,⟨⟨Z941,(R (R (R Z7653 u21 21) u85 85) u105 105),Z941,Z941⟩,(R u48 Z2254 48),Z3615,Z5526⟩,⟨Z1307,(R u52 Z2645 52),Z3870,Z5825⟩,⟨(R u96 Z1601 96),Z2999,Z4875,(R (R (R Z6818 u21 21) u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),(R (R Z6981 u21 21) u85 85),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u96 Z1657 96),Z3113,Z4935⟩,⟨⟨(R Z591 u10 10),(R (R (R Z7430 u21 21) u77 77) u85 85),(R Z591 u10 10),(R Z591 u10 10)⟩,Z2018,Z3395,Z5252⟩,⟨⟨(R Z1037 u116 116),(R (R Z7682 u21 21) u85 85),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u48 Z2362 48),Z3697,Z5624⟩,⟨(R (R Z1409 u75 75) u89 89),Z2750,Z4241,Z5866⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z7294 u75 75) u77 77),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u34 Z1822 34),Z3179,Z5014⟩,⟨⟨Z741,(R Z7514 u89 89),Z741,Z741⟩,(R u112 Z2071 112),Z3463,Z5374⟩,⟨Z1147,(R u112 Z2430 112),Z3764,Z5738⟩,⟨Z1466,Z2807,Z4709,(R (R Z6404 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z7329 u75 75),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R Z1893 u33 33),Z3260,Z5046⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7628,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2203,Z3539,Z5406⟩,⟨(R u32 Z1219 32),(R u112 Z2482 112),Z3842,Z5777⟩,⟨(R u96 Z1556 96),Z2946,Z4793,(R (R Z6489 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u74 (R u73 Z495 73) 74),(R (R Z7379 u75 75) u105 105),(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,Z1959,Z3323,Z5164⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R Z7658 u21 21) u85 85),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,(R u112 Z2280 112),Z3632,Z5544⟩,⟨(R Z1333 u10 10),(R u52 (R (R Z2649 u50 50) u51 51) 52),Z3877,Z5833⟩,⟨(R u96 Z1606 96),Z3018,Z4892,(R (R Z6826 u21 21) u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14201 ok14201)
